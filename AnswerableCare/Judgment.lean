import AnswerableCare.Standing

namespace AnswerableCare.Judgment
inductive Stake where | present (p : Person) | future | livingBeing (id : Nat) | habitat deriving DecidableEq, Repr

structure Loss where
  bearer : Stake
  serious : Bool
  reviewed : Bool
  repairDue : Bool
  deriving DecidableEq, Repr
structure Plan where
  forbiddenMeans : Bool
  benefit : Nat
  losses : List Loss
  inventoryComplete : Bool
  deriving DecidableEq, Repr

/-- This is one necessary screen for a plan. It does not select a winner. -/
def passesScreen (p : Plan) : Bool :=
  !p.forbiddenMeans && p.inventoryComplete && p.losses.all (fun l => !l.serious || l.reviewed)
def residual (p : Plan) : List Stake := (p.losses.filter Loss.repairDue).map Loss.bearer

theorem recorded_repair_remains_due_to_its_bearer (p : Plan) (l : Loss)
    (listed : l ∈ p.losses) (due : l.repairDue = true) : l.bearer ∈ residual p :=
  List.mem_map.mpr ⟨l,List.mem_filter.mpr ⟨listed,due⟩,rfl⟩

theorem benefit_cannot_override_forbidden_means (n : Nat) (ls : List Loss) :
    passesScreen ⟨true,n,ls,true⟩ = false := rfl

theorem more_benefit_cannot_skip_a_serious_loss (n : Nat) (s : Stake) :
    passesScreen ⟨false,n,[⟨s,true,false,true⟩],true⟩ = false := rfl

theorem passing_screen_can_leave_a_debt (s : Stake) :
    let p : Plan := ⟨false,100,[⟨s,true,true,true⟩],true⟩
    passesScreen p = true ∧ residual p = [s] := by simp [passesScreen, residual]

inductive Action where | warn | attributeFault | authorize | revisit | routineCare
  deriving DecidableEq, Repr

/-- A versioned proposal includes the exact plan to which the records refer. -/
structure Proposal where
  forCase : Nat
  revision : Nat
  act : Action
  plan : Plan
  deriving DecidableEq, Repr

structure Evidence where
  proposal : Proposal
  hazard : Option Nat := none
  attribution : Option Nat := none
  interventionFit : Option Nat := none
  routineBasis : Option Nat := none
  reviewGrounds : Option Nat := none
  deriving DecidableEq, Repr

def supports (e : Evidence) (p : Proposal) : Bool :=
  e.proposal == p && match p.act with
  | .warn => e.hazard.isSome
  | .attributeFault => e.hazard.isSome && e.attribution.isSome
  | .authorize => e.hazard.isSome && e.interventionFit.isSome
  | .routineCare => e.routineBasis.isSome
  | .revisit => e.reviewGrounds.isSome

structure Mandate where
  holder : Office
  approved : Proposal
  first : Tick
  last : Tick
  revokedAt : Option Tick := none
  deriving DecidableEq, Repr

structure Proposed where
  byOffice : Office
  proposal : Proposal
  now : Tick
  deriving DecidableEq, Repr

def authorized (p : Proposed) (m : Mandate) : Bool :=
  p.byOffice == m.holder && p.proposal == m.approved &&
    m.first ≤ p.now && p.now ≤ m.last && m.revokedAt.all (p.now < ·)

structure Reasons where
  proposal : Proposal
  dutyGrounded : Bool
  rightsRespected : Bool
  deriving DecidableEq, Repr

def mayProceed (p : Proposed) (e : Evidence) (r : Reasons) (m : Option Mandate) : Bool :=
  passesScreen p.proposal.plan && supports e p.proposal && r.proposal == p.proposal &&
    r.dutyGrounded && r.rightsRespected && m.any (authorized p)

theorem facts_cannot_supply_missing_mandate (p : Proposed) (e : Evidence) (r : Reasons) :
    mayProceed p e r none = false := by simp [mayProceed]

theorem facts_and_power_cannot_supply_duty (p : Proposed) (e : Evidence) (rights : Bool)
    (m : Option Mandate) : mayProceed p e ⟨p.proposal,false,rights⟩ m = false := by simp [mayProceed]

theorem failed_screen_blocks_action (p : Proposed) (e : Evidence) (r : Reasons)
    (m : Option Mandate) (failed : passesScreen p.proposal.plan = false) :
    mayProceed p e r m = false := by simp [mayProceed, failed]

theorem hazard_alone_cannot_authorize_intervention (p : Proposed) (e : Evidence) (r : Reasons)
    (m : Option Mandate) (act : p.proposal.act = .authorize) (missing : e.interventionFit = none) :
    mayProceed p e r m = false := by simp [mayProceed, supports, act, missing]

private def simple (act : Action) : Proposal := ⟨3,1,act,⟨false,0,[],true⟩⟩
private def officeRequest (act : Action) : Proposed := ⟨2,simple act,1⟩
private def grant (act : Action) : Mandate := ⟨2,simple act,0,2,none⟩

theorem enough_to_warn_before_accusing :
    supports {proposal := simple .warn, hazard := some 7} (simple .warn) = true ∧
    supports {proposal := simple .attributeFault, hazard := some 7} (simple .attributeFault) = false := by decide

theorem same_facts_allow_different_normative_conclusions :
    ∃ (p : Proposed) (e : Evidence) (m : Mandate) (r s : Reasons),
      mayProceed p e r (some m) = true ∧ mayProceed p e s (some m) = false := by
  exact ⟨officeRequest .warn, {proposal := simple .warn, hazard := some 7}, grant .warn,
    ⟨simple .warn,true,true⟩, ⟨simple .warn,false,true⟩, by decide⟩

theorem routine_help_can_proceed_without_a_hazard :
    mayProceed (officeRequest .routineCare) {proposal := simple .routineCare, routineBasis := some 9}
      ⟨simple .routineCare,true,true⟩ (some (grant .routineCare)) = true := by decide

theorem revocation_blocks_execution (p : Proposed) (e : Evidence) (r : Reasons) (m : Mandate) :
    mayProceed p e r (some {m with revokedAt := some p.now}) = false := by simp [mayProceed, authorized]

/-- A timely, material objection addressed by the empowered office. Input
attestations identify the objection and its answer in the same proceeding. -/
structure Hearing where
  objection : Nat
  sentTo : Office
  decidingOffice : Office
  arrivedAt : Option Tick
  answeredAt : Option Tick
  answeredObjection : Option Nat
  reasonsRecord : Option Nat
  decisionAt : Tick
  couldChange : Bool
  granted : Bool
  deriving DecidableEq, Repr

def heard (h : Hearing) : Bool := Id.run do
  let some arrival := h.arrivedAt | return false
  let some answer := h.answeredAt | return false
  return h.sentTo == h.decidingOffice && arrival ≤ answer && answer < h.decisionAt &&
    h.answeredObjection == some h.objection && h.reasonsRecord.isSome && h.couldChange

theorem a_hearing_can_end_in_refusal :
    heard ⟨5,2,2,some 1,some 2,some 5,some 8,3,true,false⟩ = true := by decide

theorem sending_to_another_desk_is_insufficient (h : Hearing) (d : h.sentTo ≠ h.decidingOffice) :
    heard h = false := by
  have mismatch : (h.sentTo == h.decidingOffice) = false := beq_eq_false_iff_ne.mpr d
  cases ha : h.arrivedAt <;> cases hb : h.answeredAt <;> simp [heard, Id.run, ha, hb, mismatch]

structure ReviewPower where
  controlsBudget : Bool
  controlsStaff : Bool
  canBlockRecords : Bool
  canOrderRemedy : Bool
  availableAt : Tick
  finalOpportunity : Tick
  deriving DecidableEq, Repr

/-- A lower-bound test for these three capture routes and practical authority. -/
def effectiveReview (r : ReviewPower) : Bool :=
  !(r.controlsBudget || r.controlsStaff || r.canBlockRecords) &&
    r.canOrderRemedy && r.availableAt < r.finalOpportunity

theorem effective_review_requires_power_and_time (r : ReviewPower) (effective : effectiveReview r = true) :
    r.canOrderRemedy = true ∧ r.availableAt < r.finalOpportunity := by
  simp only [effectiveReview, Bool.and_eq_true, decide_eq_true_eq] at effective
  exact ⟨effective.1.2,effective.2⟩

theorem control_of_records_defeats_this_review (r : ReviewPower) :
    effectiveReview {r with canBlockRecords := true} = false := by simp [effectiveReview]

/-- Original sources are provenance identities, externally established. -/
def independentRoots (reports : List Nat) : List Nat := reports.eraseDups

theorem repeated_report_still_has_one_root (root : Nat) :
    independentRoots [root,root,root] = [root] := by simp [independentRoots, List.eraseDups, List.eraseDups.loop]

inductive Reach (depends : Nat → Nat → Prop) : Nat → Nat → Prop where
  | direct {x y} : depends x y → Reach depends x y
  | next {x y z} : Reach depends x y → depends y z → Reach depends x z

structure Correction where
  told : Nat → Prop
  reopened : Nat → Prop
  audienceInventoried : Prop
  dependenciesInventoried : Prop

def corrected (c : Correction) (root : Nat) (audience : Nat → Prop) (dep : Nat → Nat → Prop) : Prop :=
  c.audienceInventoried ∧ c.dependenciesInventoried ∧ (∀ p, audience p → c.told p) ∧ (∀ d, Reach dep root d → c.reopened d)

theorem correction_reaches_indirect_decisions (c : Correction) (root mid downstream : Nat)
    (audience : Nat → Prop) (dep : Nat → Nat → Prop) (done_ : corrected c root audience dep)
    (first : dep root mid) (second : dep mid downstream) : c.reopened downstream :=
  done_.2.2.2 _ (.next (.direct first) second)

/-- Two dimensions to compare among permissible options, each oriented so
larger means better. Priority choices need independent moral justification. -/
structure Goods where
  access : Nat
  privacy : Nat
  deriving DecidableEq, Repr
def atLeast (x y : Goods) : Prop := y.access ≤ x.access ∧ y.privacy ≤ x.privacy
theorem permissible_goods_can_be_incomparable :
    ¬atLeast ⟨2,1⟩ ⟨1,2⟩ ∧ ¬atLeast ⟨1,2⟩ ⟨2,1⟩ := by simp [atLeast]
end AnswerableCare.Judgment
