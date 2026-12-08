import AnswerableCare.Judgment

namespace AnswerableCare.Practice
open Judgment

structure CareShift where
  capacity : Nat
  ownWork : Nat
  helperWork : Nat
  need : Nat
  protectedRest : Nat
  deriving DecidableEq, Repr

/-- A shift with a declared minimum of protected rest. Helper work counts
only after it is actually supplied. Units are illustrative. -/
def sustainable (s : CareShift) : Prop :=
  s.need ≤ s.ownWork + s.helperWork ∧ s.ownWork + s.protectedRest ≤ s.capacity
theorem sharing_work_can_preserve_care_and_rest :
    sustainable ⟨8,6,2,8,2⟩ ∧ ¬ sustainable ⟨8,8,0,8,2⟩ := by simp [sustainable]

structure Contribution where
  carer : Person
  capacity : Nat
  work : Nat
  restDue : Nat
  deriving DecidableEq, Repr

/-- The roster includes each contributor once. Hours supplied to the team
are charged to the person doing them. -/
def teamSustainable (need : Nat) (roster : List Contribution) : Bool :=
  decide (roster.map Contribution.carer).Nodup &&
    need ≤ (roster.map Contribution.work).sum && roster.all (fun c => c.work + c.restDue ≤ c.capacity)

theorem team_care_protects_the_helpers_rest :
    teamSustainable 8 [⟨7,8,6,2⟩,⟨8,2,2,1⟩] = false ∧
    teamSustainable 8 [⟨7,8,6,2⟩,⟨8,3,2,1⟩] = true := by decide

structure Inquiry where
  originalAvailable : Bool
  weakStepNamed : Bool
  methodRecorded : Bool
  deriving DecidableEq, Repr
def inspectable (r : Inquiry) : Bool := r.originalAvailable && r.weakStepNamed && r.methodRecorded

structure Habit where
  omissions : Nat
  disclosures : Nat
  deriving DecidableEq, Repr
inductive Act where | omit | disclose deriving DecidableEq, Repr
def practice (s : Habit) : Act → Habit
  | .omit => {s with omissions := s.omissions + 1}
  | .disclose => {s with disclosures := s.disclosures + 1}
theorem success_does_not_erase_a_practiced_omission (s : Habit) :
    (practice (practice s .omit) .disclose).omissions = s.omissions + 1 := rfl

structure Trial where
  goodFaith : Bool
  hadGrounds : Bool
  alarmConfirmed : Bool
  deriving DecidableEq, Repr
def protectedWarning (r : Trial) : Bool := r.goodFaith && r.hadGrounds
theorem protection_uses_grounds_at_the_time (r : Trial) (outcome : Bool) :
    protectedWarning {r with alarmConfirmed := outcome} = protectedWarning r := rfl

structure SearchProtocol where
  methods : List Nat
  selections : Nat
  deriving DecidableEq, Repr
/-- Identity of the methods and number of choices must match this declared
search design. This does not test exchangeability or statistical validity. -/
def sameSearch (observed shuffled : SearchProtocol) : Bool := observed == shuffled
theorem unequal_search_is_detected :
    sameSearch ⟨[1,2,3],3⟩ ⟨[3],1⟩ = false := by decide

structure Deed where
  risk : Nat
  protectsWitness : Bool
  deriving DecidableEq, Repr
theorem courage_alone_cannot_determine_purpose :
    ¬ ∃ infer : Nat → Bool, ∀ d : Deed, infer d.risk = d.protectsWitness := by
  rintro ⟨_, h⟩
  have a := h ⟨5,true⟩
  have b := h ⟨5,false⟩
  exact Bool.noConfusion (a.symm.trans b)

structure Ballot where
  onAgenda : List Nat
  unanimousFor : Nat
  deriving DecidableEq, Repr
theorem same_vote_can_hide_different_choices :
    ∃ a b : Ballot, a.unanimousFor = b.unanimousFor ∧
      a.unanimousFor ∈ a.onAgenda ∧ b.unanimousFor ∈ b.onAgenda ∧
      (2 ∈ a.onAgenda ∧ 2 ∉ b.onAgenda) :=
  ⟨⟨[1,2],1⟩, ⟨[1],1⟩, by decide⟩

structure EntryWindow where
  onlineOpens : Tick
  paperOpens : Tick
  fullAt : Tick
  deriving DecidableEq, Repr
def hasChance (opens fullAt : Tick) : Prop := opens < fullAt
theorem a_queue_can_fill_before_one_group_may_enter :
    let w : EntryWindow := ⟨0,3,2⟩
    hasChance w.onlineOpens w.fullAt ∧ ¬hasChance w.paperOpens w.fullAt := by simp [hasChance]

/-- Time is represented in ordered slots. Extending the deadline beyond the
decision is one example of retaining an effective opportunity to respond. -/
def opportunity (decisionAt deadline : Tick) : Bool := decide (decisionAt < deadline)
theorem waiting_can_exhaust_an_appeal :
    opportunity 2 3 = true ∧ opportunity 3 3 = false ∧ opportunity 3 4 = true := by decide

structure Promise where
  updateDue : Tick
  updatedAt : Option Tick
  delivered : Bool
  deriving DecidableEq, Repr
def keptUpdate (p : Promise) : Bool := p.updatedAt.any (· ≤ p.updateDue)
theorem an_update_can_be_kept_when_delivery_fails :
    keptUpdate ⟨5,some 5,false⟩ = true ∧ keptUpdate ⟨5,none,true⟩ = false := by decide

def divergeOn (first second : Nat → Nat) (occasion : Nat) : Prop := first occasion ≠ second occasion
theorem one_observation_can_fit_two_predictors :
    let fixed := fun _ : Nat => 10
    let drifting := fun t : Nat => 10 + t
    fixed 0 = drifting 0 ∧ divergeOn fixed drifting 1 := by simp [divergeOn]

structure RefusalRule where
  mustGiveReasons : Bool
  independentAppeal : Bool
  deriving DecidableEq, Repr
def opaqueDenialPossible (p : RefusalRule) : Bool := !p.mustGiveReasons && !p.independentAppeal
theorem removing_a_rule_can_enlarge_discretion :
    opaqueDenialPossible ⟨true,false⟩ = false ∧ opaqueDenialPossible ⟨false,false⟩ = true := by decide

structure Legacy where
  benefitAcknowledged : Bool
  harmAcknowledged : Bool
  repeatsHarm : Bool
  deriving DecidableEq, Repr
theorem gratitude_can_preserve_the_harm_on_record :
    ∃ l : Legacy, l.benefitAcknowledged ∧ l.harmAcknowledged ∧ ¬l.repeatsHarm :=
  ⟨⟨true,true,false⟩, by decide⟩

structure FutureUse where
  irreversible : Bool
  affectedLater : Bool
  successorConsidered : Bool
  deriving DecidableEq, Repr
def futureReviewed (u : FutureUse) : Bool :=
  !(u.irreversible && u.affectedLater) || u.successorConsidered
theorem absent_people_can_still_have_a_claim_on_review :
    futureReviewed ⟨true,true,false⟩ = false := by decide

structure TownDay where
  freeTime : Nat
  choirTime : Nat
  hallOpen : Bool
  deriving DecidableEq, Repr

def canAttend (d : TownDay) : Bool :=
  d.hallOpen && d.choirTime ≤ d.freeTime

theorem an_open_hall_can_be_out_of_reach :
    canAttend ⟨0,2,true⟩ = false ∧ canAttend ⟨2,2,true⟩ = true := by decide

theorem filing_a_conclusion_alone_is_insufficient :
    inspectable ⟨false,false,true⟩ = false ∧ inspectable ⟨true,true,true⟩ = true := by decide

structure DecisionRecord where
  knownBefore : Evidence
  reason : Reasons
  grant : Option Mandate
  favorableOutcome : Bool
  deriving DecidableEq, Repr

def justifiedBefore (p : Proposed) (d : DecisionRecord) : Bool :=
  mayProceed p d.knownBefore d.reason d.grant

theorem later_luck_cannot_change_prior_justification (p : Proposed) (d : DecisionRecord) (luck : Bool) :
    justifiedBefore p {d with favorableOutcome := luck} = justifiedBefore p d := rfl

/-- A teacher can make another action available while leaving the learner's
choice open. Competence and willingness to learn are external. -/
structure Learner where
  options : List Nat
  chosen : Option Nat
  deriving DecidableEq, Repr
def teach (s : Learner) (skill : Nat) : Learner :=
  {s with options := skill :: s.options}
theorem teaching_can_expand_choice_without_choosing (s : Learner) (skill : Nat) :
    skill ∈ (teach s skill).options ∧ (∀ a ∈ s.options, a ∈ (teach s skill).options) ∧
    (teach s skill).chosen = s.chosen :=
  ⟨List.Mem.head _, fun _ h => List.mem_cons_of_mem _ h, rfl⟩

end AnswerableCare.Practice
