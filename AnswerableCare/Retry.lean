import AnswerableCare.CareUnderPressure

/-! A second screen for an already submitted instruction. A balance can be
out of date while a transfer is in flight. Each key identifies a single
economic effect across changes of office. The provider, its clock and the
completeness of the case file are external assumptions. -/
namespace AnswerableCare.Retry
open CareUnderPressure

structure Attempt where
  key : Nat
  instruction : Instruction
  submitted : Tick
  deriving DecidableEq, Repr

inductive Finding where
  | unknown
  | settled
  | conflict
  | terminalFailure  -- provider has fenced any delayed original
  | sameKeyOnly      -- provider atomically deduplicates this exact key and payload
  deriving DecidableEq, Repr

structure Check where
  attempt : Attempt
  seen : Tick
  through : Tick
  finding : Finding
  deriving DecidableEq, Repr

/-- The mandate's first tick is its effective date. Issuance in this tenure,
after the provider check, must also be evidenced. -/
structure Papers where
  attempt : Attempt
  tenure : Nat
  basis : Check
  issued : Tick
  grant : PaymentMandate
  deriving DecidableEq, Repr

def safeBasis (s : Duty.Case) (prior : Attempt) (c : Check) (now : Tick) : Bool :=
  c.attempt == prior && prior.submitted ≤ c.seen && c.seen ≤ now && now ≤ c.through &&
  s.transfers.all (·.acceptedAt ≤ c.seen) &&
  (c.finding == .terminalFailure || c.finding == .sameKeyOnly)

/-- For one outstanding attempt. The canonical prior and current check are
supplied by the register, separately from the papers offered by the caller. -/
def eligible (s : Duty.Case) (prior : Attempt) (current : Check) (p : Papers)
    (a : Appeal) (f : RouteFile) (w : Window) (g : PaymentGrounds) : Bool :=
  safeBasis s prior current w.now &&
  (p.attempt == prior && p.basis == current && p.tenure == s.transfers.length &&
    p.grant.instruction == prior.instruction && current.seen ≤ p.issued &&
    p.issued ≤ w.now && p.grant.mandate.first ≤ p.issued &&
    w.nextCompletion ≤ current.through &&
    w.now < w.lastUseful && w.now ≤ w.nextCompletion && w.nextCompletion < w.lastUseful) &&
  mayApprove s s.payer a f w none g (some p.grant)

theorem silence_never_clears (s : Duty.Case) (prior : Attempt) (c : Check) (p : Papers)
    (a : Appeal) (f : RouteFile) (w : Window) (g : PaymentGrounds) (h : c.finding = .unknown) :
    eligible s prior c p a f w g = false := by simp [eligible, safeBasis, h]

theorem safe_retry_still_needs_authority (s : Duty.Case) (prior : Attempt) (c : Check)
    (p : Papers) (a : Appeal) (f : RouteFile) (w : Window) (g : PaymentGrounds)
    (ok : eligible s prior c p a f w g = true) :
    Judgment.authorized ⟨s.payer,p.grant.mandate.approved,w.now⟩ p.grant.mandate = true := by
  exact (mayApprove_implies_authorized _ _ _ _ _ _ _ _ (Bool.and_eq_true_iff.mp ok).2).2

theorem old_tenure_blocked (s : Duty.Case) (prior : Attempt) (c : Check) (p : Papers)
    (a : Appeal) (f : RouteFile) (w : Window) (g : PaymentGrounds)
    (h : p.tenure ≠ s.transfers.length) :
    eligible s prior c p a f w g = false := by simp [eligible, h]

/-- Keep an office and both clocks on the screen even when authority is absent.
Use caseAt first so later receipts cannot clear work in an earlier snapshot. -/
def review (s : Duty.Case) (w : Window) : Option (Office × Tick × Tick × Schedule × List Duty.Job) :=
  (caseAt s w.now).map fun dated =>
    (dated.payer, dated.nextReview, w.lastUseful, schedule dated w, Duty.jobs dated w.now)

end AnswerableCare.Retry
