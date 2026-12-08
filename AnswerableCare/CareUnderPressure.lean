import AnswerableCare.Duty
import AnswerableCare.Judgment

/-!
# Care under pressure

An office already owes an award. A payment instruction can be checked while the
office protects the person's access to help. `assess` is the public case workflow.
It nominates at most one instruction for approval. Final authorization, execution,
and verification of receipt are distinct operations.
-/

namespace AnswerableCare.CareUnderPressure

structure Instruction where
  award : Duty.Award
  destination : Nat
  amount : Nat
  deriving DecidableEq, Repr

structure Route where
  caseId : Nat
  person : Person
  destination : Nat
  deriving DecidableEq, Repr

def Instruction.route (i : Instruction) : Route := ⟨i.award.caseId,i.award.person,i.destination⟩

structure Appeal where
  instruction : Instruction
  presenter : Nat
  claimsUrgency : Bool
  deriving DecidableEq, Repr

/-- Ultimate origins of the route instruction, identified outside the incoming
message. Copies and forwarders share the underlying origin. -/
structure Origin where
  route : Route
  root : Nat
  recordedAt : Tick
  deriving DecidableEq, Repr

/-- An externally established directory binds a verifier and channel to a
particular matter and person for a dated term. -/
structure Authority where
  caseId : Nat
  person : Person
  root : Nat
  channel : Nat
  first : Tick
  last : Tick
  knownAt : Tick
  deriving DecidableEq, Repr

inductive Basis where
  | repeatedAppeal
  | independentRegister (recordId : Nat)
  deriving DecidableEq, Repr

inductive Statement where
  | confirmation (instruction : Instruction) (validThrough : Tick) (basis : Basis)
  | challenge (route : Route)
  deriving DecidableEq, Repr

def Statement.route : Statement → Route
  | .confirmation i _ _ => i.route
  | .challenge key => key

structure RouteCheck where
  recordId : Nat
  root : Nat
  channel : Nat
  issued : Tick
  filed : Tick
  statement : Statement
  deriving DecidableEq, Repr

inductive Verdict where | dismiss | uphold deriving DecidableEq, Repr

structure Review where
  challenge : RouteCheck
  reviewer : Office
  decided : Tick
  filed : Tick
  reasons : Nat
  verdict : Verdict
  deriving DecidableEq, Repr

/-- Use the recording operations on the authoritative case history. Grounding of
the directory, independence of sources and authenticity of records are inputs. -/
structure RouteFile where
  private mk ::
  award : Duty.Award
  origins : List Origin
  authorities : List Authority
  reports : List RouteCheck
  reviews : List Review
  deriving Repr

def RouteFile.open (award : Duty.Award) (origins : List Origin) (authorities : List Authority) : RouteFile :=
  ⟨award,origins,authorities,[],[]⟩

def RouteFile.recordOrigin (f : RouteFile) (o : Origin) : RouteFile :=
  if o.route.caseId == f.award.caseId && o.route.person == f.award.person then
    {f with origins := Ledger.retain o f.origins}
  else f

def RouteFile.enroll (f : RouteFile) (a : Authority) : RouteFile :=
  if a.caseId == f.award.caseId && a.person == f.award.person && a.first ≤ a.last then
    {f with authorities := Ledger.retain a f.authorities}
  else f

def Authority.covers (grant : Authority) (r : RouteCheck) : Bool :=
  let key := r.statement.route
  grant.caseId == key.caseId && grant.person == key.person &&
    grant.root == r.root && grant.channel == r.channel &&
    grant.knownAt ≤ r.issued && grant.first ≤ r.issued && r.issued ≤ grant.last

def RouteFile.record (f : RouteFile) (r : RouteCheck) : RouteFile :=
  let accept := match r.statement with
    | .confirmation i expires _ =>
      i.award == f.award && r.issued ≤ expires && f.authorities.any (·.covers r)
    | .challenge key => key.caseId == f.award.caseId && key.person == f.award.person
  if accept && r.issued ≤ r.filed then
    {f with reports := Ledger.retain r f.reports}
  else f

def RouteFile.recordReview (f : RouteFile) (s : Duty.Case) (r : Review) : RouteFile :=
  let isChallenge := match r.challenge.statement with | .challenge _ => true | _ => false
  if f.award == s.award && isChallenge && r.challenge ∈ f.reports &&
      Duty.canEndorseAt s r.reviewer r.decided && r.challenge.filed < r.decided && r.decided ≤ r.filed then
    {f with reviews := Ledger.retain r f.reviews}
  else f

inductive ChallengeState where | open | cleared | sustained deriving DecidableEq, Repr

/-- Exact evidence is the subject of review. Independent rulings with the same
issue date and opposite conclusions keep the question open. -/
def challengeState (reviews : List Review) (r : RouteCheck) (now : Tick) : ChallengeState :=
  let filed := reviews.filter (fun v => v.challenge == r && v.filed ≤ now)
  let votes := filed.map (fun v => (v.decided,v.verdict))
  match Ledger.mostRecent votes Prod.fst with
  | .agreed (_, Verdict.dismiss) => .cleared
  | .agreed (_, Verdict.uphold) => .sustained
  | _ => .open

def challenges (key : Route) (r : RouteCheck) (now : Tick) : Bool :=
  r.filed ≤ now && r.statement == .challenge key

/-- An unverified tip gets a reader immediately. It can block the route if
an independent reviewer upholds it. An authenticated challenge blocks pending review. -/
def blocks (directory : List Authority) (r : RouteCheck) : ChallengeState → Bool
  | .cleared => false
  | .sustained => true
  | .open => directory.any (·.covers r)

def confirms (origins : List Origin) (i : Instruction) (r : RouteCheck) (now : Tick) : Bool :=
  let known := origins.filter (fun o => o.route == i.route && o.recordedAt ≤ now)
  match r.statement with
  | .confirmation named expires (.independentRegister _) =>
    named == i && r.filed ≤ now && now ≤ expires && !known.isEmpty && !known.any (·.root == r.root)
  | _ => false

inductive RouteStatus where | unverified | challenged | verified deriving DecidableEq, Repr

def routeStatus (f : RouteFile) (i : Instruction) (now : Tick) : RouteStatus :=
  if f.reports.any (fun r => challenges i.route r now && blocks f.authorities r (challengeState f.reviews r now))
  then .challenged
  else if f.reports.any (fun r => confirms f.origins i r now) then .verified else .unverified

theorem a_live_objection_blocks_the_route (f : RouteFile) (i : Instruction) (r : RouteCheck) (now : Tick)
    (recorded : r ∈ f.reports) (applies : challenges i.route r now = true)
    (authenticated : f.authorities.any (·.covers r) = true)
    (stillBlocks : challengeState f.reviews r now ≠ .cleared) : routeStatus f i now = .challenged := by
  have block : blocks f.authorities r (challengeState f.reviews r now) = true := by
    cases state : challengeState f.reviews r now <;> simp_all [blocks]
  have found : f.reports.any (fun x => challenges i.route x now && blocks f.authorities x (challengeState f.reviews x now)) = true :=
    List.any_eq_true.mpr ⟨r,recorded,by simp [applies, block]⟩
  simp [routeStatus, found]

theorem reordering_checks_preserves_the_result (a b : RouteFile) (i : Instruction) (now : Tick)
    (reports : a.reports.Perm b.reports) (reviews : a.reviews.Perm b.reviews)
    (origins : a.origins = b.origins) (authorities : a.authorities = b.authorities) :
    routeStatus a i now = routeStatus b i now := by
  have same (r : RouteCheck) : challengeState a.reviews r now = challengeState b.reviews r now := by
    simp only [challengeState, Ledger.mostRecent_permutation
      ((reviews.filter _).map (fun v : Review => (v.decided,v.verdict))) Prod.fst]
  simp only [routeStatus, same, origins, authorities, Ledger.any_perm reports]

/-- The core case stores the current holder and deadline. A query before a
recorded change to either needs the corresponding historical snapshot.
Individually dated evidence can be filtered without guessing those roles. -/
def caseAt (s : Duty.Case) (now : Tick) : Option Duty.Case :=
  if s.transfers.any (now < ·.acceptedAt) || s.appointments.any (now < ·.atTime) ||
      s.plans.any (now < ·.decidedAt) || now < s.contactSince then none
  else some {s with
    receipts := s.receipts.filter (·.tick ≤ now)
    receiptDecisions := s.receiptDecisions.filter (·.decision.issued ≤ now)
    checks := s.checks.filter (·.issued ≤ now)
    inquiryDecisions := s.inquiryDecisions.filter (·.packet.decision.issued ≤ now)
    accounts := s.accounts.filter (·.atTime ≤ now)
    readings := s.readings.filter (·.readAt ≤ now)}

inductive PaymentStep where
  | checkBalance | checkAmount | reconcileExcess | checkRoute | challengedRoute | exactCredit | readyForApproval
  deriving DecidableEq, Repr

private def screen (s : Duty.Case) (f : RouteFile) (i : Instruction) (now : Tick) : PaymentStep :=
  match Duty.netBalance s with
  | .missing | .disputed => .checkBalance
  | .agreed received =>
    if received > s.award.amount then .reconcileExcess
    else if received == s.award.amount then .exactCredit
    else if i.amount != s.award.amount - received then .checkAmount
    else match routeStatus f i now with
      | .unverified => .checkRoute
      | .challenged => .challengedRoute
      | .verified => .readyForApproval

private theorem ready_requires_verified (s : Duty.Case) (f : RouteFile) (i : Instruction) (now : Tick)
    (ready : screen s f i now = .readyForApproval) : routeStatus f i now = .verified := by
  cases balance : Duty.netBalance s with
  | missing | disputed => simp [screen, balance] at ready
  | agreed n =>
    by_cases excess : n > s.award.amount <;> by_cases settled : n = s.award.amount <;>
      by_cases remainder : i.amount = s.award.amount - n <;> cases status : routeStatus f i now <;>
      simp_all [screen]

inductive Nomination where
  | noCandidate | submit (instruction : Instruction) | chooseOne (first second : Instruction)
  deriving DecidableEq, Repr

/-- One assessment can nominate one instruction. Competing verified routes
require an explicit choice. An alternate must belong to this award. -/
private def nominate (i : Instruction) (primary : PaymentStep)
    (alternate : Option (Instruction × PaymentStep)) : Nomination :=
  match primary, alternate with
  | .readyForApproval, some (other,.readyForApproval) => .chooseOne i other
  | .readyForApproval, _ => .submit i
  | _, some (other,.readyForApproval) => .submit other
  | _, _ => .noCandidate

structure Window where
  now : Tick
  nextCompletion : Tick
  lastUseful : Tick
  deriving DecidableEq, Repr

inductive Schedule where
  | byTime (time : Tick)
  | escalateNow (escalation : Office)
  | opportunityReached (escalation : Office)
  deriving DecidableEq, Repr

/-- nextCompletion is the earliest expected completed check. At either
deadline routine scheduling alone is insufficient. A missed appointment
requires an immediate response. -/
def schedule (s : Duty.Case) (w : Window) : Schedule :=
  if w.lastUseful ≤ w.now then .opportunityReached s.escalationOwner
  else if w.nextCompletion < w.now || s.nextReview ≤ w.now ||
      min s.nextReview w.lastUseful ≤ w.nextCompletion then .escalateNow s.escalationOwner
  else .byTime w.nextCompletion

theorem a_check_too_late_for_either_deadline_escalates (s : Duty.Case) (w : Window)
    (timeLeft : w.now < w.lastUseful) (late : min s.nextReview w.lastUseful ≤ w.nextCompletion) :
    schedule s w = .escalateNow s.escalationOwner := by
  simp [schedule, Nat.not_le_of_lt timeLeft, late]

inductive Action where
  | establishBalance | reconcileExcess | correctAmount (i : Instruction) | verifyRoute (i : Instruction)
  | reviewChallenge (check : RouteCheck) | checkTip (check : RouteCheck)
  | seekAlternative | seekApproval (i : Instruction)
  | selectOne (first second : Instruction)
  deriving DecidableEq, Repr

structure Assignment where
  owner : Office
  action : Action
  timing : Schedule
  deriving DecidableEq, Repr

structure Assessment where
  primary : PaymentStep
  alternative : Option (Instruction × PaymentStep)
  nomination : Nomination
  assignments : List Assignment
  caseJobs : List Duty.Job
  deriving DecidableEq, Repr

inductive Outcome where
  | foreignAward
  | needDatedCase (requestingOffice : Office)
  | referToPayer (payer : Office)
  | needRouteFile (payer : Office) (timing : Schedule) (caseJobs : List Duty.Job)
  | assessed (result : Assessment)
  deriving DecidableEq, Repr

def Outcome.assessment? : Outcome → Option Assessment
  | .assessed r => some r
  | _ => none

private def paymentWork (i : Instruction) : PaymentStep → List Action
  | .checkBalance => [.establishBalance]
  | .reconcileExcess => [.reconcileExcess]
  | .checkAmount => [.correctAmount i]
  | .checkRoute => [.verifyRoute i]
  | _ => []

private def pendingChallenge (f : RouteFile) (now : Tick) (r : RouteCheck) : Bool :=
  match r.statement with
  | .challenge _ => r.filed ≤ now && challengeState f.reviews r now == .open
  | _ => false

private def nominationWork (first : PaymentStep) : Nomination → List Action
  | .submit j => [.seekApproval j]
  | .chooseOne a b => [.selectOne a b]
  | .noCandidate => if first == .checkRoute || first == .challengedRoute then [.seekAlternative] else []

private def respond (s : Duty.Case) (f : RouteFile) (i : Instruction) (alternative : Option Instruction)
    (w : Window) : Assessment :=
  let first := screen s f i w.now
  let alt := (alternative.filter (fun j => j.award == s.award && j.destination != i.destination)).map
    (fun j => (j,screen s f j w.now))
  let nomination := nominate i first alt
  let checks := paymentWork i first ++ alt.toList.flatMap (fun (j,step) => paymentWork j step)
  let actions := checks.eraseDups ++ nominationWork first nomination
  let timing := schedule s w
  let payerWork := actions.map (fun action => (⟨s.payer,action,timing⟩ : Assignment))
  let reviewWork := (f.reports.filter (pendingChallenge f w.now)).map
    (fun r =>
      let action : Action := if f.authorities.any (·.covers r) then .reviewChallenge r else .checkTip r
      (⟨s.inquiryOwner,action,timing⟩ : Assignment))
  ⟨first,alt,nomination,payerWork ++ reviewWork,Duty.jobs s w.now⟩

/-- Screen both directions against the same dated balance and automatically
assign the resulting work. A foreign claim reveals no case or payer details. -/
def assess (s : Duty.Case) (acting : Office) (a : Appeal) (f : RouteFile)
    (w : Window) (alternative : Option Instruction := none) : Outcome := Id.run do
  if a.instruction.award != s.award then return .foreignAward
  let some current := caseAt s w.now | return .needDatedCase acting
  if acting != current.payer then return .referToPayer current.payer
  if f.award != current.award then return .needRouteFile current.payer (schedule current w) (Duty.jobs current w.now)
  return .assessed (respond current f a.instruction alternative w)

/-- An authenticated decision file records the evidence and reasons for this
exact instruction. The independently issued mandate has its own binding. -/
structure PaymentGrounds where
  instruction : Instruction
  evidence : Judgment.Evidence
  reasons : Judgment.Reasons
  deriving DecidableEq, Repr

structure Selection where
  first : Instruction
  second : Instruction
  chosen : Instruction
  decidedAt : Tick
  recordId : Nat
  deriving DecidableEq, Repr

structure PaymentMandate where
  instruction : Instruction
  mandate : Judgment.Mandate
  selection : Option Selection := none
  deriving DecidableEq, Repr

private def chosenForApproval (n : Nomination) (g : PaymentMandate) (now : Tick) : Bool :=
  match n with
  | .noCandidate => false
  | .submit i => i == g.instruction
  | .chooseOne a b =>
    (g.instruction == a || g.instruction == b) && g.selection.any (fun choice =>
      ((choice.first == a && choice.second == b) || (choice.first == b && choice.second == a)) &&
      choice.chosen == g.instruction && g.mandate.first ≤ choice.decidedAt && choice.decidedAt ≤ now)

def mayApprove (s : Duty.Case) (acting : Office) (a : Appeal) (f : RouteFile) (w : Window)
    (alternative : Option Instruction) (grounds : PaymentGrounds) (grant : Option PaymentMandate) : Bool := Id.run do
  let some result := (assess s acting a f w alternative).assessment? | return false
  let some g := grant | return false
  let proposal := g.mandate.approved
  return chosenForApproval result.nomination g w.now && g.instruction == grounds.instruction &&
    proposal.forCase == s.award.caseId && (proposal.act == .authorize || proposal.act == .routineCare) &&
    Judgment.mayProceed ⟨acting,proposal,w.now⟩ grounds.evidence grounds.reasons (some g.mandate)

theorem nomination_alone_cannot_supply_a_mandate (s : Duty.Case) (o : Office) (a : Appeal)
    (f : RouteFile) (w : Window) (alt : Option Instruction) (grounds : PaymentGrounds) :
    mayApprove s o a f w alt grounds none = false := by
  unfold mayApprove
  cases (assess s o a f w alt).assessment? <;> rfl

theorem forwarding_and_claimed_urgency_cannot_change_the_plan (s : Duty.Case) (o : Office)
    (a : Appeal) (f : RouteFile) (w : Window) (alt : Option Instruction) (newSender : Nat) (urgent : Bool) :
    assess s o {a with presenter := newSender, claimsUrgency := urgent} f w alt = assess s o a f w alt := rfl

theorem a_foreign_award_stays_out_of_the_case (s : Duty.Case) (o : Office) (a : Appeal)
    (f : RouteFile) (w : Window) (alt : Option Instruction) (foreign : a.instruction.award ≠ s.award) :
    assess s o a f w alt = .foreignAward := by simp [assess, foreign, Id.run]

private theorem assessed_response (s current : Duty.Case) (o : Office) (a : Appeal)
    (f : RouteFile) (w : Window) (alt : Option Instruction) (r : Assessment)
    (atTime : caseAt s w.now = some current) (done_ : assess s o a f w alt = .assessed r) :
    r = respond current f a.instruction alt w := by
  by_cases matter : a.instruction.award = s.award <;> by_cases office : o = current.payer <;>
    by_cases book : f.award = current.award <;> simp_all [assess, Id.run]

theorem assessed_work_preserves_existing_duties (s current : Duty.Case) (o : Office) (a : Appeal)
    (f : RouteFile) (w : Window) (alt : Option Instruction) (r : Assessment)
    (atTime : caseAt s w.now = some current) (done_ : assess s o a f w alt = .assessed r) :
    r.caseJobs = Duty.jobs current w.now := by
  rw [assessed_response s current o a f w alt r atTime done_]
  rfl

theorem a_ready_instruction_has_a_verified_route (s current : Duty.Case) (o : Office) (a : Appeal)
    (f : RouteFile) (w : Window) (alt : Option Instruction) (r : Assessment)
    (atTime : caseAt s w.now = some current) (done_ : assess s o a f w alt = .assessed r)
    (ready : r.primary = .readyForApproval) : routeStatus f a.instruction w.now = .verified := by
  rw [assessed_response s current o a f w alt r atTime done_] at ready
  exact ready_requires_verified current f a.instruction w.now ready

theorem a_nomination_keeps_its_approval_owner (s current : Duty.Case) (o : Office) (a : Appeal)
    (f : RouteFile) (w : Window) (alt : Option Instruction) (r : Assessment) (chosen : Instruction)
    (atTime : caseAt s w.now = some current) (done_ : assess s o a f w alt = .assessed r)
    (nominated : r.nomination = .submit chosen) :
    (⟨current.payer,.seekApproval chosen,schedule current w⟩ : Assignment) ∈ r.assignments := by
  rw [assessed_response s current o a f w alt r atTime done_] at nominated ⊢
  simp only [respond] at nominated
  apply List.mem_append_left
  apply List.mem_map.mpr
  refine ⟨Action.seekApproval chosen, ?_, rfl⟩
  apply List.mem_append_right
  simp [nominated, nominationWork]

theorem a_warning_alone_cannot_attribute_fault (p : Judgment.Proposal) (e : Judgment.Evidence)
    (action : p.act = .attributeFault) (noAttribution : e.attribution = none) :
    Judgment.supports e p = false := by simp [Judgment.supports, action, noAttribution]

/-- Other promises draw on this same fund, with no replenishment during the
interval. The result quantifies a funding gap without identifying a victim. -/
def shortfall (cash promised : Nat) := promised - cash

theorem diversion_creates_a_shortfall_iff_it_exceeds_the_uncommitted_funds
    (cash promised diverted : Nat) (funded : promised ≤ cash) (available : diverted ≤ cash) :
    0 < shortfall (cash - diverted) promised ↔ cash - promised < diverted := by
  unfold shortfall
  omega

end AnswerableCare.CareUnderPressure
