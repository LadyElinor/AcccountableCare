import AnswerableCare.Standing

namespace AnswerableCare.PublicRecord
structure Publication where
  eventId : Nat
  claimId : Nat
  audience : Person
  prominence : Nat
  published : Tick
  assertion : String
  deriving DecidableEq, Repr

inductive Change where
  | retract
  | replace (newText : String) (meaningReview : Option Nat)
  deriving DecidableEq, Repr
structure Acknowledgment where
  eventId : Nat
  recipient : Person
  atTime : Tick
  deriving DecidableEq, Repr

structure CorrectionNotice where
  eventId : Nat
  targetEvent : Nat
  targetClaim : Nat
  priorText : String
  change : Change
  reason : String
  issued : Tick
  prominence : Nat
  exposesPrivateDetails : Bool
  receipts : List Acknowledgment
  deriving DecidableEq, Repr

private def wordsOf (text : String) : List (List Char) :=
  (text.toList.splitBy (fun a b => a.isWhitespace == b.isWhitespace)).filter
    (fun group => group.any (fun c => !c.isWhitespace))

def repairs (c : CorrectionNotice) (p : Publication) : Bool :=
  let substantive := match c.change with
    | .retract => true
    | .replace text review =>
      review.isSome && !(wordsOf text).isEmpty && wordsOf text != wordsOf p.assertion
  c.eventId != p.eventId && c.targetEvent == p.eventId && c.targetClaim == p.claimId &&
    !(wordsOf p.assertion).isEmpty && c.priorText == p.assertion && substantive && !(wordsOf c.reason).isEmpty &&
    p.published < c.issued && p.prominence ≤ c.prominence && !c.exposesPrivateDetails &&
    c.receipts.any (fun r => r.eventId == c.eventId && r.recipient == p.audience && c.issued ≤ r.atTime)

/-- Only a completed audience inventory can certify coverage. A completed
empty inventory and an unavailable one produce different results. -/
def reachesEveryone (inventory : Option (List Publication)) (notices : List CorrectionNotice) : Option Bool :=
  inventory.map fun publications => publications.all fun p => notices.any fun c => repairs c p

theorem original_cannot_serve_as_its_own_correction (p : Publication) (c : CorrectionNotice)
    (same : c.eventId = p.eventId) : repairs c p = false := by simp [repairs, same]

theorem unknown_audience_cannot_certify_coverage (notices : List CorrectionNotice) :
    reachesEveryone none notices = none ∧ reachesEveryone (some []) notices = some true := ⟨rfl,rfl⟩

private def original : Publication := ⟨1,6,1,2,1,"The payment arrived."⟩
private def correction : CorrectionNotice :=
  ⟨2,1,6,original.assertion,.retract,"The receiving register was missing.",2,2,false,[⟨2,1,3⟩]⟩

theorem quiet_correction_can_miss_the_original_audience :
    reachesEveryone (some [original]) [{correction with prominence := 1}] = some false ∧
    reachesEveryone (some [original]) [{correction with receipts := []}] = some false := by decide

theorem public_repair_can_protect_a_confidence :
    reachesEveryone (some [original]) [correction] = some true ∧
    reachesEveryone (some [original]) [{correction with exposesPrivateDetails := true}] = some false := by decide

/-- An accessibility/booth assessment can test the provision of privacy
without collecting the choice on a person's ballot. -/
structure BoothCheck where
  evidence : Option Nat
  guideUsable : Option Bool
  disclosureRequired : Option Bool
  privateBoothAvailable : Option Bool
  deriving DecidableEq, Repr

def independentBallotAvailable (b : BoothCheck) : Option Bool := do
  let _ ← b.evidence
  let usable ← b.guideUsable
  let mustDisclose ← b.disclosureRequired
  let privateBooth ← b.privateBoothAvailable
  return usable && !mustDisclose && privateBooth

theorem republication_without_a_change_cannot_correct :
    repairs {correction with change := .replace original.assertion (some 12)} original = false ∧
    repairs {correction with issued := original.published} original = false ∧
    repairs {correction with receipts := [⟨2,2,3⟩]} original = false := by decide

theorem replacements_require_changed_words_and_a_review :
    repairs {correction with change := .replace "The   payment arrived." (some 12)} original = false ∧
    repairs {correction with change := .replace "The payment was returned." none} original = false ∧
    repairs {correction with change := .replace "The payment was returned." (some 12)} original = true := by decide

def samePeople (a b : List Person) : Prop := ∀ p, p ∈ a ↔ p ∈ b
theorem equal_counts_can_hide_different_people :
    ([1,2] : List Person).length = ([1,3] : List Person).length ∧
    ¬samePeople [1,2] [1,3] := by
  refine ⟨rfl, ?_⟩
  intro same
  have h := (same 2).mp (by decide)
  exact (by decide : (2 : Person) ∉ [1,3]) h

structure Exit where
  released : Bool
  canReachShelter : Bool
  firstNightCovered : Bool
  deriving DecidableEq, Repr

def usableExit (e : Exit) : Bool := e.released && e.canReachShelter && e.firstNightCovered
theorem formal_release_can_leave_a_person_stranded :
    usableExit ⟨true,true,false⟩ = false ∧ usableExit ⟨true,true,true⟩ = true := by decide

structure ShiftOffer where
  office : Office
  worker : Person
  caseId : Nat
  task : Nat
  terms : Standing.BenefitTerms
  deriving DecidableEq, Repr

def shiftScope (s : ShiftOffer) : Standing.Scope :=
  ⟨s.worker,s.office,.workShift s.task,s.caseId⟩

def voluntarilyAssigned (s : ShiftOffer) (choices : List Standing.Choice) (now : Tick) : Bool :=
  (Standing.choiceAt choices (shiftScope s) now).any fun c =>
    c.terms == s.terms && Standing.freelyAgreed c

theorem a_proposer_cannot_volunteer_another (s : ShiftOffer) (c : Standing.Choice)
    (different : c.scope.person ≠ s.worker) (now : Tick) : voluntarilyAssigned s [c] now = false := by
  have n : c.scope ≠ shiftScope s := fun h => different (congrArg Standing.Scope.person h)
  simp [voluntarilyAssigned, Standing.permits, Standing.choiceAt, Standing.eligible, Ledger.mostRecent, Ledger.consensus, beq_eq_false_iff_ne.mpr n]

/-- Shared contact and a disputed causal claim are separate inputs. -/
structure Relationship where
  met : Bool
  sharesPosition : Bool
  deriving DecidableEq, Repr
theorem acquaintance_does_not_determine_agreement :
    ¬ ∃ infer : Bool → Bool, ∀ r : Relationship, infer r.met = r.sharesPosition := by
  rintro ⟨_, h⟩
  exact Bool.noConfusion ((h ⟨true,true⟩).symm.trans (h ⟨true,false⟩))

structure Comparison where
  baselineIncluded : Bool
  heldOut : List Nat
  development : List Nat
  deriving DecidableEq, Repr
def freshComparison (c : Comparison) : Bool :=
  c.baselineIncluded && !c.heldOut.isEmpty && c.heldOut.all (fun n => !c.development.contains n)
theorem reusing_development_cases_fails_the_fresh_test :
    freshComparison ⟨true,[5],[1,5]⟩ = false ∧ freshComparison ⟨true,[5],[1,2]⟩ = true := by decide

end AnswerableCare.PublicRecord
