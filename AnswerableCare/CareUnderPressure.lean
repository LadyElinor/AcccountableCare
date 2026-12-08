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

private def insertCandidate (i : Instruction) : List Instruction → List Instruction
  | [] => [i]
  | j :: rest =>
    if i == j then j :: rest
    else if i.destination < j.destination then i :: j :: rest
    else j :: insertCandidate i rest

/-- Enumerate confirmations retained in this file. Historical eligibility is
recomputed from the dated balance, challenges, origins and verification term.
All ready instructions for one award have the same unpaid amount, so destination
orders the distinct instructions canonically. -/
def eligibleInstructions (s : Duty.Case) (f : RouteFile) (now : Tick) : List Instruction :=
  let recorded := f.reports.filterMap fun r =>
    match r.statement with
    | .confirmation i _ _ => some i
    | .challenge _ => none
  let ready := recorded.filter fun i => i.award == s.award && screen s f i now == .readyForApproval
  ready.foldr insertCandidate []

private theorem mem_insertCandidate (x i : Instruction) (xs : List Instruction) :
    x ∈ insertCandidate i xs ↔ x = i ∨ x ∈ xs := by
  induction xs with
  | nil => simp [insertCandidate]
  | cons j rest ih =>
    by_cases same : i = j
    · subst j; simp [insertCandidate]
    · by_cases earlier : i.destination < j.destination <;>
        simp [insertCandidate, same, earlier, ih, or_left_comm]

private theorem mem_candidatesFold (x : Instruction) (xs : List Instruction) :
    x ∈ xs.foldr insertCandidate [] ↔ x ∈ xs := by
  induction xs with
  | nil => simp
  | cons j rest ih => simp [mem_insertCandidate, ih]

/-- Every verified instruction for this award that covers its positive
outstanding balance appears in the list used for approval. This quantifies
over the authoritative file, independently of any caller's candidate list. -/
theorem verified_remainder_is_considered (s : Duty.Case) (f : RouteFile) (i : Instruction) (now received : Nat)
    (scope : i.award = s.award) (balance : Duty.netBalance s = .agreed received)
    (owing : received < s.award.amount) (amount : i.amount = s.award.amount - received)
    (verified : routeStatus f i now = .verified) : i ∈ eligibleInstructions s f now := by
  have confirmsOne : f.reports.any (fun r => confirms f.origins i r now) = true := by
    unfold routeStatus at verified
    split at verified
    · contradiction
    · split at verified <;> simp_all
  obtain ⟨r, present, evidence⟩ := List.any_eq_true.mp confirmsOne
  unfold eligibleInstructions
  rw [mem_candidatesFold, List.mem_filter]
  refine ⟨List.mem_filterMap.mpr ⟨r, present, ?_⟩, ?_⟩
  · cases statement : r.statement with
    | challenge _ => simp [confirms, statement] at evidence
    | confirmation named expires basis =>
      cases basis <;> simp_all [confirms]
  · simp [screen, scope, balance, amount, verified, Nat.ne_of_lt owing, Nat.not_lt_of_ge (Nat.le_of_lt owing)]

inductive Nomination where
  | noCandidate | submit (instruction : Instruction) | chooseOne (candidates : List Instruction)
  deriving DecidableEq, Repr

private def nominate : List Instruction → Nomination
  | [] => .noCandidate
  | [i] => .submit i
  | a :: b :: more => .chooseOne (a :: b :: more)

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
  | selectOne (candidates : List Instruction)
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
  | .chooseOne candidates => [.selectOne candidates]
  | .noCandidate => if first == .checkRoute || first == .challengedRoute then [.seekAlternative] else []

private def respond (s : Duty.Case) (f : RouteFile) (i : Instruction) (alternative : Option Instruction)
    (w : Window) : Assessment :=
  let first := screen s f i w.now
  let alt := (alternative.filter (fun j => j.award == s.award && j.destination != i.destination)).map
    (fun j => (j,screen s f j w.now))
  let nomination := nominate (eligibleInstructions s f w.now)
  let checks := paymentWork i first ++ alt.toList.flatMap (fun (j,step) => paymentWork j step)
  let actions := checks.eraseDups ++ nominationWork first nomination
  let timing := schedule s w
  let payerWork := actions.map (fun action => (⟨s.payer,action,timing⟩ : Assignment))
  let reviewWork := (f.reports.filter (pendingChallenge f w.now)).map
    (fun r =>
      let action : Action := if f.authorities.any (·.covers r) then .reviewChallenge r else .checkTip r
      (⟨s.inquiryOwner,action,timing⟩ : Assignment))
  ⟨first,alt,nomination,payerWork ++ reviewWork,Duty.jobs s w.now⟩

/-- Screen proposed directions and assign work. Nominations use all eligible
instructions in the file, including any absent from the appeal. -/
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

/-- The decision cites the exact confirmation for each considered instruction.
The external case file supplies the authoritative records and their dates. -/
structure Selection where
  considered : List (Instruction × RouteCheck)
  chosen : Instruction
  decidedAt : Tick
  recordId : Nat
  deriving DecidableEq, Repr

structure PaymentMandate where
  instruction : Instruction
  mandate : Judgment.Mandate
  selection : Option Selection := none
  deriving DecidableEq, Repr

/-- A dated selection has one independently filed confirmation per candidate.
Recheck the complete set against the case as of the decision. An absent
historical snapshot requires a new decision or the actual snapshot. -/
def Selection.supportedAtDecision (choice : Selection) (s : Duty.Case) (f : RouteFile) : Bool :=
  (caseAt s choice.decidedAt).any fun historical =>
    (choice.considered.map Prod.fst).Perm (eligibleInstructions historical f choice.decidedAt) &&
    choice.considered.all (fun (i, r) =>
      f.reports.contains r && confirms f.origins i r choice.decidedAt)

theorem supported_selection_has_dated_evidence (choice : Selection) (s : Duty.Case) (f : RouteFile)
    (supported : choice.supportedAtDecision s f = true) :
    ∃ historical, caseAt s choice.decidedAt = some historical ∧
      (choice.considered.map Prod.fst).Perm (eligibleInstructions historical f choice.decidedAt) ∧
      ∀ pair ∈ choice.considered, pair.2 ∈ f.reports ∧ confirms f.origins pair.1 pair.2 choice.decidedAt = true := by
  cases h : caseAt s choice.decidedAt with
  | none => simp [Selection.supportedAtDecision, h] at supported
  | some historical =>
    simpa [Selection.supportedAtDecision, h, Bool.and_eq_true_iff, List.all_eq_true] using supported

def selectionAllows (s : Duty.Case) (f : RouteFile) (candidates : List Instruction)
    (g : PaymentMandate) (now : Tick) (choice : Selection) : Bool :=
  candidates.contains g.instruction && choice.chosen == g.instruction &&
    (choice.considered.map Prod.fst).Perm candidates &&
    g.mandate.first ≤ choice.decidedAt && choice.decidedAt ≤ now &&
    choice.supportedAtDecision s f

private def chosenForApproval (s : Duty.Case) (f : RouteFile) (n : Nomination)
    (g : PaymentMandate) (now : Tick) : Bool :=
  match n with
  | .noCandidate => false
  | .submit i => i == g.instruction
  | .chooseOne candidates => g.selection.any (selectionAllows s f candidates g now)

def mayApprove (s : Duty.Case) (acting : Office) (a : Appeal) (f : RouteFile) (w : Window)
    (alternative : Option Instruction) (grounds : PaymentGrounds) (grant : Option PaymentMandate) : Bool := Id.run do
  let some result := (assess s acting a f w alternative).assessment? | return false
  let some g := grant | return false
  let proposal := g.mandate.approved
  return chosenForApproval s f result.nomination g w.now && g.instruction == grounds.instruction &&
    proposal.forCase == s.award.caseId && (proposal.act == .authorize || proposal.act == .routineCare) &&
    Judgment.mayProceed ⟨acting,proposal,w.now⟩ grounds.evidence grounds.reasons (some g.mandate)

theorem nomination_alone_cannot_supply_a_mandate (s : Duty.Case) (o : Office) (a : Appeal)
    (f : RouteFile) (w : Window) (alt : Option Instruction) (grounds : PaymentGrounds) :
    mayApprove s o a f w alt grounds none = false := by
  unfold mayApprove
  cases (assess s o a f w alt).assessment? <;> rfl

theorem mayApprove_implies_authorized (s : Duty.Case) (o : Office) (a : Appeal)
    (f : RouteFile) (w : Window) (alt : Option Instruction) (grounds : PaymentGrounds)
    (g : PaymentMandate) (approved : mayApprove s o a f w alt grounds (some g) = true) :
    g.mandate.approved.forCase = s.award.caseId ∧
    Judgment.authorized ⟨o, g.mandate.approved, w.now⟩ g.mandate = true := by
  unfold mayApprove at approved
  cases h : (assess s o a f w alt).assessment? with
  | none => simp [h, Id.run] at approved
  | some result =>
    simp [h, Id.run, Judgment.mayProceed, Bool.and_eq_true_iff] at approved
    exact ⟨approved.1.1.2, approved.2.2⟩

/-- Changing the optional hint can change assigned follow-up, but cannot
remove an approval candidate or change payment eligibility. -/
theorem approval_independent_of_alternate_hint (s : Duty.Case) (o : Office) (a : Appeal)
    (f : RouteFile) (w : Window) (alt : Option Instruction) (grounds : PaymentGrounds)
    (grant : Option PaymentMandate) :
    mayApprove s o a f w alt grounds grant = mayApprove s o a f w none grounds grant := by
  unfold mayApprove assess
  by_cases scope : a.instruction.award = s.award
  · cases dated : caseAt s w.now with
    | none => simp [scope, dated, Id.run]
    | some current =>
      by_cases payer : o = current.payer <;> by_cases file : f.award = current.award <;>
        simp [scope, dated, payer, file, Id.run, Outcome.assessment?, respond]
  · simp [scope, Id.run]

theorem competing_approval_requires_supported_choice (s : Duty.Case) (o : Office) (a : Appeal)
    (f : RouteFile) (w : Window) (alt : Option Instruction) (grounds : PaymentGrounds)
    (g : PaymentMandate) (result : Assessment) (candidates : List Instruction)
    (assessed : (assess s o a f w alt).assessment? = some result)
    (competing : result.nomination = .chooseOne candidates)
    (approved : mayApprove s o a f w alt grounds (some g) = true) :
    ∃ choice, g.selection = some choice ∧ choice.chosen = g.instruction ∧
      (choice.considered.map Prod.fst).Perm candidates ∧ choice.decidedAt ≤ w.now ∧
      choice.supportedAtDecision s f = true := by
  cases picked : g.selection with
  | none => simp [mayApprove, assessed, Id.run, competing, chosenForApproval, picked] at approved
  | some choice =>
    simp [mayApprove, assessed, Id.run, competing, chosenForApproval, picked, selectionAllows,
      Bool.and_eq_true_iff] at approved
    obtain ⟨⟨⟨⟨policy, _⟩, _⟩, _⟩, _⟩ := approved
    obtain ⟨⟨⟨⟨⟨_, chosen⟩, considered⟩, _⟩, timely⟩, basis⟩ := policy
    exact ⟨choice, rfl, chosen, considered, timely, basis⟩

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
