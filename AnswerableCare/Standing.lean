import AnswerableCare.Ledger

namespace AnswerableCare
structure Person where
  id : Nat
  deriving DecidableEq, Repr
structure Office where
  id : Nat
  deriving DecidableEq, Repr
instance (n : Nat) : OfNat Person n := ⟨⟨n⟩⟩
instance (n : Nat) : OfNat Office n := ⟨⟨n⟩⟩
abbrev Tick := Nat

namespace Standing
inductive Purpose where
  | conversation | publish | testify | receiveAward | reconcile | workShift (task : Nat)
  deriving DecidableEq, Repr

/-- A choice is specific to a person, audience and use. -/
structure Scope where
  person : Person
  audience : Office
  purpose : Purpose
  caseId : Nat
  deriving DecidableEq, Repr

inductive Answer where | declined | agreed deriving DecidableEq, Repr
structure Terms where
  helpAfterYes : Bool
  helpAfterNo : Bool
  deriving DecidableEq, Repr

/-- Narrow test for conditioning an owed benefit on participation. -/
def helpPreserved (t : Terms) : Bool := t.helpAfterYes && t.helpAfterNo

inductive BenefitTerms where
  | noLinkedBenefit | owed (terms : Terms) | unassessed
  deriving DecidableEq, Repr

def preservesOwedHelp : BenefitTerms → Bool
  | .noLinkedBenefit => true
  | .owed terms => helpPreserved terms
  | .unassessed => false

structure Choice where
  scope : Scope
  atTime : Tick
  through : Tick
  answer : Answer
  informed : Option Bool
  freeToDecline : Option Bool
  terms : BenefitTerms
  deriving DecidableEq, Repr

/-- Preserve dated choices even when a record arrives late. -/
def record (history : List Choice) (c : Choice) : Option (List Choice) :=
  if c.atTime ≤ c.through then some (Ledger.retain c history) else none

def eligible (s : Scope) (t : Tick) (c : Choice) : Bool :=
  c.scope == s && c.atTime ≤ t

def choiceAt (history : List Choice) (s : Scope) (t : Tick) : Option Choice :=
  match Ledger.mostRecent (history.filter (eligible s t)) Choice.atTime with
  | .agreed c => if t ≤ c.through then some c else none
  | _ => none

theorem choice_order_cannot_change_authority {a b : List Choice} (same : a.Perm b) (s : Scope) (t : Tick) :
    choiceAt a s t = choiceAt b s t := by
  simp only [choiceAt, Ledger.mostRecent_permutation (same.filter _) Choice.atTime]

def answerAt (history : List Choice) (s : Scope) (t : Tick) : Option Answer :=
  (choiceAt history s t).map Choice.answer

def freelyAgreed (c : Choice) : Bool :=
  c.answer == .agreed && c.informed == some true && c.freeToDecline == some true && preservesOwedHelp c.terms

def permits (history : List Choice) (s : Scope) (t : Tick) : Bool :=
  (choiceAt history s t).any freelyAgreed

theorem silence_grants_nothing (s : Scope) (t : Tick) : permits [] s t = false := rfl

theorem distinct_scope_unchanged (h : List Choice) (c : Choice) (s : Scope)
    (different : c.scope ≠ s) (t : Tick) :
    answerAt (c :: h) s t = answerAt h s t := by
  have mismatch : (c.scope == s) = false := beq_eq_false_iff_ne.mpr different
  simp [answerAt, choiceAt, eligible, mismatch]

theorem refusal_blocks_old_permission (h : List Choice) (c : Choice) (t : Tick)
    (no : c.answer = .declined) (afterChoice : c.atTime ≤ t)
    (old : ∀ r ∈ h, r.atTime ≤ c.atTime) : permits (c :: h) c.scope t = false := by
  have bound := Ledger.recent_member_agrees_or_conflicts c (h.filter (eligible c.scope t)) Choice.atTime
    (fun r hr => old r (List.mem_filter.mp hr).1)
  have ok : eligible c.scope t c = true := by simp [eligible, afterChoice]
  rcases bound with same | disputed
  · by_cases active : t ≤ c.through <;> simp [permits, choiceAt, ok, same, active, freelyAgreed, no]
  · simp [permits, choiceAt, ok, disputed]

/-- Content and attribution are retained even if an assessor revises the
causal finding. The private interpretation belongs to the speaker. -/
structure Account where
  speaker : Person
  words : String
  deriving DecidableEq, Repr
inductive Finding where | open | supported | rejected deriving DecidableEq, Repr
structure Testimony where
  impact : List Account
  cause : Finding
  deriving DecidableEq, Repr

def reviseCause (s : Testimony) (f : Finding) : Testimony := {s with cause := f}
def addAccount (s : Testimony) (a : Account) : Testimony := {s with impact := a :: s.impact}

theorem causal_error_preserves_impact (s : Testimony) :
    (reviseCause s .rejected).impact = s.impact := rfl

theorem later_account_keeps_original (s : Testimony) (old new : Account)
    (recorded : old ∈ s.impact) : old ∈ (addAccount s new).impact := List.mem_cons_of_mem _ recorded

/-- A small countermodel to the inference from observed conduct to inward
meaning. These possibilities are witnesses, never an exhaustive taxonomy. -/
inductive Meaning where | gratitude | grief | mixed deriving DecidableEq, Repr
structure Encounter where
  visible : List Account
  privateMeaning : Meaning

theorem inward_meaning_underdetermined :
    ¬ ∃ readMind : List Account → Meaning, ∀ e : Encounter, readMind e.visible = e.privateMeaning := by
  rintro ⟨f, h⟩
  have a := h ⟨[], .gratitude⟩
  have b := h ⟨[], .grief⟩
  exact Meaning.noConfusion (a.symm.trans b)

/-- Equal standing is a declared norm, including when personal trust is lost.
A grant to entrust a task can still be withdrawn. -/
structure Neighbor where
  canRepay : Bool
  trustedWithKeys : Bool
  sharesFaith : Bool
  requestsCare : Bool
  deriving DecidableEq, Repr

def hasStanding (_ : Neighbor) : Prop := True
theorem standing_survives_loss_of_trust (n : Neighbor) :
    hasStanding { n with trustedWithKeys := false, canRepay := false, sharesFaith := false } := True.intro

theorem a_signature_can_coexist_with_a_penalty :
    let terms : Terms := ⟨true,false⟩
    let scope : Scope := ⟨1,2,.testify,42⟩
    let h : List Choice := [⟨scope,0,5,.agreed,some true,some true,.owed terms⟩]
    answerAt h scope 1 = some .agreed ∧ permits h scope 1 = false := by decide

theorem unverified_consent_cannot_authorize_contact (s : Scope) :
    permits [⟨s,0,1,.agreed,some true,none,.noLinkedBenefit⟩] s 0 = false := by
  simp [permits, choiceAt, eligible, freelyAgreed]

theorem withholding_owed_help_blocks_assent (c : Choice) (yes : Bool) :
    freelyAgreed {c with terms := .owed ⟨yes, false⟩} = false := by
  simp [freelyAgreed, preservesOwedHelp, helpPreserved]

inductive Need where | established | needsReview | ineligible deriving DecidableEq, Repr
inductive Response where | offer | reviewWithOffice | giveReasonsAndAppeal | keepOfferOpen
  deriving DecidableEq, Repr

/-- Intake for basic assistance under an adopted equal-consideration rule.
Merit, religion, repayment capacity and personal trust play no part. -/
def basicCareResponse (person : Neighbor) (need : Need) : Response :=
  if !person.requestsCare then .keepOfferOpen else
    match need with
    | .established => .offer
    | .needsReview => .reviewWithOffice
    | .ineligible => .giveReasonsAndAppeal

theorem equal_request_and_need_receive_equal_consideration (a b : Neighbor) (need : Need)
    (sameRequest : a.requestsCare = b.requestsCare) :
    basicCareResponse a need = basicCareResponse b need := by
  simp [basicCareResponse, sameRequest]

theorem changing_faith_preserves_basic_care (n : Neighbor) (faith : Bool) (need : Need) :
    basicCareResponse {n with sharesFaith := faith} need = basicCareResponse n need :=
  equal_request_and_need_receive_equal_consideration _ _ need rfl

end Standing
end AnswerableCare
