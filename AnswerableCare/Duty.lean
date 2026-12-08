import AnswerableCare.Standing

namespace AnswerableCare.Duty
open Standing

structure Award where
  caseId : Nat
  person : Person
  amount : Nat
  deriving DecidableEq, Repr

structure Receipt where
  award : Award
  entry : Ledger.Entry Nat
  deriving DecidableEq, Repr

inductive Access where | usable | difficulty | other deriving DecidableEq, Repr
structure AccessAccount where
  fromPerson : Person
  caseId : Nat
  recordId : Nat
  atTime : Tick
  description : String
  assessment : Access
  deriving DecidableEq, Repr

structure Transfer where
  caseId : Nat
  sender : Office
  recipient : Office
  acceptedBy : Option Office
  capable : Bool
  acceptedAt : Tick
  due : Tick
  deriving DecidableEq, Repr

structure Appointment where
  caseId : Nat
  appointedBy : Office
  fromOffice : Office
  acceptedBy : Office
  independent : Bool
  capable : Bool
  atTime : Tick
  evidence : Nat
  deriving DecidableEq, Repr

inductive Subject where | search | correction (findingId : Nat) deriving DecidableEq, Repr
inductive InquiryResult where
  | inconclusive | noFurtherCases | correctionOutstanding | correctionsVerified | overturned
  deriving DecidableEq, Repr

def admissible : Subject → InquiryResult → Bool
  | .search, .noFurtherCases | _, .inconclusive => true
  | .correction _, .correctionOutstanding | .correction _, .correctionsVerified
  | .correction _, .overturned => true
  | _, _ => false

structure InquiryCheck where
  caseId : Nat
  office : Office
  independent : Bool
  subject : Subject
  finding : Ledger.Entry InquiryResult
  issued : Tick
  deriving DecidableEq, Repr

structure DecisionPacket (α : Type) where
  award : Award
  office : Office
  independent : Bool
  decision : Ledger.Resolution α
  deriving DecidableEq, Repr

structure InquiryResolution where
  subject : Subject
  packet : DecisionPacket InquiryResult
  deriving DecidableEq, Repr

inductive ReadingResult where | referAccess | reviewedWithoutReferral deriving DecidableEq, Repr
structure Reading where
  account : AccessAccount
  reader : Office
  readAt : Tick
  reasons : Nat
  result : ReadingResult
  deriving DecidableEq, Repr

structure ReviewPlan where
  caseId : Nat
  authorizedBy : Office
  previousDue : Tick
  decidedAt : Tick
  newDue : Tick
  reasons : Nat
  interimAction : Nat
  deriving DecidableEq, Repr

structure Case where
  award : Award
  payer : Office
  nextReview : Tick
  inquiryOwner : Office
  escalationOwner : Office
  plans : List ReviewPlan := []
  transfers : List Transfer := []
  appointments : List Appointment := []
  receipts : List (Ledger.Entry Nat) := []
  receiptDecisions : List (DecisionPacket Nat) := []
  checks : List InquiryCheck := []
  inquiryDecisions : List InquiryResolution := []
  accounts : List AccessAccount := []
  readings : List Reading := []
  takingPart : Bool := true
  contactSince : Tick := 0
  deriving DecidableEq, Repr

def openCase (award : Award) (payer reviewer escalation : Office) (due : Tick) : Option Case :=
  if payer != reviewer && payer != escalation && reviewer != escalation then
    some {award, payer, inquiryOwner := reviewer, escalationOwner := escalation, nextReview := due}
  else none

/-- Accept the deadline actually named by the receiving office. A handoff
cannot appoint the independent reviewer or escalation office as payer. -/
def transfer (s : Case) (t : Transfer) : Case :=
  if t.caseId == s.award.caseId && t.sender == s.payer &&
      t.acceptedBy == some t.recipient && t.capable && t.recipient != t.sender &&
      t.recipient != s.inquiryOwner && t.recipient != s.escalationOwner &&
      t.due ≤ s.nextReview && t.acceptedAt ≤ t.due &&
      s.transfers.all (·.acceptedAt < t.acceptedAt) then
    {s with payer := t.recipient, nextReview := t.due, transfers := t :: s.transfers}
  else s

def hasPaid (s : Case) (o : Office) : Bool :=
  o == s.payer || s.transfers.any (fun t => o == t.sender || o == t.recipient)

def eligibleReviewer (s : Case) (o : Office) : Bool := o == s.inquiryOwner && !hasPaid s o

/-- A current reviewer may endorse older evidence under the date of their
actual review. A new appointment cannot authorize a backdated endorsement. -/
def canEndorseAt (s : Case) (o : Office) (issued : Tick) : Bool :=
  eligibleReviewer s o && s.appointments.all (·.atTime ≤ issued)

def appointReviewer (s : Case) (a : Appointment) : Case :=
  if a.caseId == s.award.caseId && a.appointedBy == s.escalationOwner &&
      a.fromOffice == s.inquiryOwner && a.acceptedBy != s.escalationOwner &&
      !hasPaid s a.acceptedBy && a.independent && a.capable &&
      s.appointments.all (·.atTime < a.atTime) then
    {s with inquiryOwner := a.acceptedBy, appointments := a :: s.appointments}
  else s

theorem unaccepted_handoff_keeps_owner (s : Case) (t : Transfer) (h : t.acceptedBy = none) :
    transfer s t = s := by simp [transfer, h]

theorem accepted_handoff_cannot_delay_review (s : Case) (t : Transfer) :
    (transfer s t).nextReview ≤ s.nextReview := by
  unfold transfer
  split
  · simp_all
  · exact Nat.le_refl _

theorem handoff_to_reviewer_is_refused (s : Case) (t : Transfer)
    (collision : t.recipient = s.inquiryOwner) : transfer s t = s := by simp [transfer, collision]

/-- A valid review route survives any payment handoff, including one whose
nominal receiver accepts but would create a conflict. -/
theorem transfer_preserves_eligible_review (s : Case) (t : Transfer)
    (eligible : eligibleReviewer s s.inquiryOwner = true) :
    eligibleReviewer (transfer s t) (transfer s t).inquiryOwner = true := by
  unfold transfer
  split
  · rename_i accepted
    simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne, decide_eq_true_eq] at accepted
    have sender : t.sender = s.payer := by simp_all
    have separate : t.recipient ≠ s.inquiryOwner := by simp_all
    have previous : s.inquiryOwner ≠ s.payer := by
      intro equal
      simp [eligibleReviewer, hasPaid, equal] at eligible
    have disjoint : (s.inquiryOwner == t.recipient) = false := beq_eq_false_iff_ne.mpr (Ne.symm separate)
    simp [eligibleReviewer, hasPaid, List.any_cons, disjoint, sender, beq_eq_false_iff_ne.mpr previous] at *
    exact eligible
  · exact eligible

def verifyBalance (s : Case) (r : Receipt) : Case :=
  if r.award == s.award then {s with receipts := Ledger.retain r.entry s.receipts} else s

/-- Authoritative reconciliation must identify a genuine, dated conflict.
Coverage of the complete basis is checked against the live register on read. -/
def qualifiedDecision [DecidableEq α] (s : Case) (p : DecisionPacket α) : Bool :=
  let d := p.decision
  p.award == s.award && canEndorseAt s p.office d.issued && p.independent &&
    d.effective < d.issued && d.basis.all (·.tick == d.effective) &&
    Ledger.consensus (d.basis.map Ledger.Entry.value) == .disputed

def reconcileBalance (s : Case) (p : DecisionPacket Nat) : Case :=
  if qualifiedDecision s p then {s with receiptDecisions := Ledger.retain p s.receiptDecisions} else s

def netBalance (s : Case) : Ledger.Status Nat :=
  Ledger.assess s.receipts (s.receiptDecisions.map DecisionPacket.decision)

inductive Delivery where | unknown | outstanding | exactCredit | excess | disputed deriving DecidableEq, Repr

def classifyBalance (award : Nat) : Ledger.Status Nat → Delivery
  | .missing => .unknown
  | .disputed => .disputed
  | .agreed n => if n < award then .outstanding else if n = award then .exactCredit else .excess

def delivery (s : Case) : Delivery := classifyBalance s.award.amount (netBalance s)

def reviewRule (s : Case) (c : InquiryCheck) : Case :=
  if c.caseId == s.award.caseId && canEndorseAt s c.office c.issued && c.independent &&
      c.finding.tick ≤ c.issued &&
      admissible c.subject c.finding.value then
    {s with checks := Ledger.retain c s.checks}
  else s

def reconcileInquiry (s : Case) (r : InquiryResolution) : Case :=
  if qualifiedDecision s r.packet && admissible r.subject r.packet.decision.value &&
      r.packet.decision.basis.all (fun e => admissible r.subject e.value) then
    {s with inquiryDecisions := Ledger.retain r s.inquiryDecisions}
  else s

def findingStatus (s : Case) (subject : Subject) : Ledger.Status InquiryResult :=
  let rows := (s.checks.filter (·.subject == subject)).map InquiryCheck.finding
  let decisions := (s.inquiryDecisions.filter (·.subject == subject)).map (fun r => r.packet.decision)
  Ledger.assess rows decisions

theorem search_cannot_discharge_an_individual_finding (s : Case) (c : InquiryCheck)
    (id : Nat) (search : c.subject = .search) :
    findingStatus (reviewRule s c) (.correction id) = findingStatus s (.correction id) := by
  unfold reviewRule
  split
  · by_cases known : c ∈ s.checks <;> simp [findingStatus, Ledger.retain, known, search]
  · rfl

def hear (s : Case) (a : AccessAccount) : Case :=
  if a.caseId == s.award.caseId && a.fromPerson == s.award.person then
    {s with accounts := Ledger.retain a s.accounts}
  else s

/-- A reader signs a disposition of this exact volunteered account. Reading
a record never authorizes another interview. Reasons reference an external file. -/
def recordReading (s : Case) (r : Reading) : Case :=
  if canEndorseAt s r.reader r.readAt && r.account ∈ s.accounts && r.account.assessment == .other &&
      r.account.atTime ≤ r.readAt then
    {s with readings := Ledger.retain r s.readings}
  else s

def needsAccessReview (s : Case) : Bool :=
  s.accounts.any (·.assessment == .difficulty) || s.readings.any (·.result == .referAccess)

inductive Admin where
  | leave (atTime : Tick) | announcePayment | handoff (t : Transfer) | volunteer (a : AccessAccount)
  deriving DecidableEq, Repr

def depart (s : Case) (t : Tick) : Case :=
  if s.contactSince ≤ t then {s with takingPart := false, contactSince := t} else s

def step (s : Case) : Admin → Case
  | .leave t => depart s t
  | .announcePayment => s
  | .handoff t => transfer s t
  | .volunteer a => hear s a

def run (s : Case) (events : List Admin) : Case := events.foldl step s

def mayInitiateContact (s : Case) (choices : List Choice) (office : Office) (now : Tick) : Bool :=
  let scope : Scope := ⟨s.award.person,office,.conversation,s.award.caseId⟩
  s.takingPart && (choiceAt choices scope now).any
    (fun c => s.contactSince ≤ c.atTime && freelyAgreed c)

theorem departure_blocks_solicitation (s : Case) (t : Tick) (current : s.contactSince ≤ t)
    (cs : List Choice) (o : Office) (now : Tick) :
    mayInitiateContact (step s (.leave t)) cs o now = false := by simp [step, depart, current, mayInitiateContact]

structure ReturnRequest where
  caseId : Nat
  byPerson : Person
  atTime : Tick
  deriving DecidableEq, Repr

/-- An explicit personal return starts a fresh consent epoch, even if the
earlier exit has yet to arrive. An exit takes precedence at the same tick. -/
def resumeParticipation (s : Case) (request : ReturnRequest) : Case :=
  if s.contactSince < request.atTime &&
      request.caseId == s.award.caseId && request.byPerson == s.award.person
  then {s with takingPart := true, contactSince := request.atTime} else s

theorem exit_and_return_commute (s : Case) (left : Tick) (r : ReturnRequest) :
    resumeParticipation (depart s left) r = depart (resumeParticipation s r) left := by
  by_cases c : r.caseId = s.award.caseId <;> by_cases p : r.byPerson = s.award.person <;>
    by_cases a : s.contactSince ≤ left <;> by_cases b : left < r.atTime <;>
    by_cases e : s.contactSince < r.atTime <;>
    simp [depart, resumeParticipation, a, b, c, p, e] <;>
    (try split) <;> (try rfl) <;> exfalso <;> first
    | exact (Nat.not_le_of_lt b) ‹r.atTime ≤ left›
    | exact e (Nat.lt_of_le_of_lt a b)
    | exact ‹¬r.atTime ≤ left› (Nat.le_of_not_gt b)
    | exact a (Nat.le_trans (Nat.le_of_lt e) ‹r.atTime ≤ left›)

theorem resuming_participation_cannot_supply_a_missing_grant (s : Case)
    (request : ReturnRequest) (o : Office) (t : Tick) :
    mayInitiateContact (resumeParticipation s request) [] o t = false := by
  simp [mayInitiateContact, choiceAt, Ledger.mostRecent, Ledger.consensus]

theorem foreign_conversation_grant_is_inert (s : Case) (c : Choice) (o : Office) (now : Tick)
    (other : c.scope.caseId ≠ s.award.caseId) :
    mayInitiateContact s [c] o now = false := by
  have mismatch : c.scope ≠ (⟨s.award.person,o,.conversation,s.award.caseId⟩ : Scope) :=
    fun h => other (congrArg Scope.caseId h)
  simp [mayInitiateContact, choiceAt, Standing.eligible, beq_eq_false_iff_ne.mpr mismatch, Ledger.mostRecent, Ledger.consensus]

theorem recording_money_preserves_contact (s : Case) (r : Receipt) (cs : List Choice)
    (o : Office) (t : Tick) : mayInitiateContact (verifyBalance s r) cs o t = mayInitiateContact s cs o t := by
  unfold verifyBalance
  split <;> rfl

theorem filing_words_preserves_contact (s : Case) (a : AccessAccount) (cs : List Choice)
    (o : Office) (t : Tick) : mayInitiateContact (hear s a) cs o t = mayInitiateContact s cs o t := by
  unfold hear
  split <;> rfl

structure Burden where
  bearer : Person
  required : Bool
  units : Option Nat
  deriving DecidableEq, Repr

def burdens (p : Person) (entries : List Burden) : Nat × Nat × Nat :=
  let own := entries.filter (fun e => e.bearer == p)
  ((own.filterMap Burden.units).sum,
    (own.filter (fun e => e.units.isNone)).length, (own.filter Burden.required).length)

theorem free_of_charge_can_still_be_imposed (p : Person) :
    burdens p [⟨p, true, some 0⟩] = (0, 0, 1) ∧ burdens p [⟨p, false, none⟩] = (0, 1, 0) := by simp [burdens]

inductive TaskKind where
  | verifyPayment | reconcilePayment | reviewAccess | readAccount (recordId : Nat)
  | investigateRule | followCorrection (findingId : Nat) | reconcileFinding (subject : Subject)
  | escalateReview
  deriving DecidableEq, Repr

structure Job where
  owner : Office
  kind : TaskKind
  deriving DecidableEq, Repr

private def inquiryJob (s : Case) (subject : Subject) : Option Job :=
  match subject, findingStatus s subject with
  | _, .disputed => some ⟨s.inquiryOwner,.reconcileFinding subject⟩
  | .search, .agreed .noFurtherCases => none
  | .correction _, .agreed .correctionsVerified | .correction _, .agreed .overturned => none
  | .search, _ => some ⟨s.inquiryOwner,.investigateRule⟩
  | .correction id, _ => some ⟨s.inquiryOwner,.followCorrection id⟩

private def insertId (id : Nat) : List Nat → List Nat
  | [] => [id]
  | x :: xs => if id < x then id :: x :: xs else if id = x then x :: xs else x :: insertId id xs

private def sortedIds (ids : List Nat) := ids.foldr insertId []

private theorem mem_insertId (k id : Nat) (xs : List Nat) :
    k ∈ insertId id xs ↔ k = id ∨ k ∈ xs := by
  induction xs with
  | nil => simp [insertId]
  | cons x xs ih =>
    by_cases lt : id < x <;> by_cases eqv : id = x <;>
      simp [insertId, lt, eqv, ih, or_left_comm, or_comm]

private theorem mem_sortedIds (k : Nat) (xs : List Nat) : k ∈ sortedIds xs ↔ k ∈ xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    change k ∈ insertId x (sortedIds xs) ↔ _
    simp [mem_insertId, ih]

def openJobs (s : Case) : List Job :=
  let payment := match delivery s with
    | .exactCredit => []
    | .disputed => [⟨s.payer,.verifyPayment⟩, ⟨s.inquiryOwner,.reconcilePayment⟩]
    | _ => [⟨s.payer,.verifyPayment⟩]
  let access := if needsAccessReview s then [⟨s.payer,.reviewAccess⟩] else []
  let unread := s.accounts.filter fun a =>
    a.assessment == .other && !s.readings.any (·.account == a)
  let readers := (sortedIds (unread.map AccessAccount.recordId)).map (fun id => ⟨s.inquiryOwner,.readAccount id⟩)
  let ids := sortedIds (s.checks.filterMap fun c =>
    match c.subject with | .search => none | .correction id => some id)
  let subjects := Subject.search :: ids.map Subject.correction
  payment ++ access ++ readers ++ subjects.filterMap (inquiryJob s)

theorem unread_account_has_a_reader (s : Case) (a : AccessAccount) (filed : a ∈ s.accounts)
    (other : a.assessment = .other) (unread : ∀ r ∈ s.readings, r.account ≠ a) :
    (⟨s.inquiryOwner,.readAccount a.recordId⟩ : Job) ∈ openJobs s := by
  have noReading : (s.readings.any (fun r => r.account == a)) = false := by
    simpa [List.any_eq_false] using unread
  have retained : a ∈ s.accounts.filter (fun x => x.assessment == .other && !s.readings.any (·.account == x)) :=
    List.mem_filter.mpr ⟨filed, by simp [other, noReading]⟩
  apply List.mem_append_left
  apply List.mem_append_right
  apply List.mem_map.mpr
  exact ⟨a.recordId, (mem_sortedIds _ _).mpr (List.mem_map.mpr ⟨a,retained,rfl⟩), rfl⟩

/-- Query the current snapshot at its evaluation time. At the review deadline
an unresolved job also goes to the escalation office. -/
def jobs (s : Case) (now : Tick) : List Job :=
  let pending := openJobs s
  if s.nextReview ≤ now && !pending.isEmpty then pending ++ [⟨s.escalationOwner,.escalateReview⟩] else pending

/-- An overdue handoff cannot silently extend its deadline. The escalation
office can issue a new plan, preserving the old deadline and the interim action. -/
def setReviewPlan (s : Case) (p : ReviewPlan) : Case :=
  if p.caseId == s.award.caseId && p.authorizedBy == s.escalationOwner &&
      p.previousDue == s.nextReview && s.nextReview ≤ p.decidedAt && p.decidedAt < p.newDue &&
      !(openJobs s).isEmpty then
    {s with nextReview := p.newDue, plans := p :: s.plans}
  else s

theorem person_leaving_cannot_cancel_office_jobs (s : Case) (whenLeft now : Tick) :
    jobs (step s (.leave whenLeft)) now = jobs s now := by
  change jobs (depart s whenLeft) now = jobs s now
  unfold depart
  split <;> rfl

private theorem step_keeps_evidence (s : Case) (e : Admin) :
    (step s e).award = s.award ∧ (step s e).receipts = s.receipts ∧
      (step s e).receiptDecisions = s.receiptDecisions ∧ (step s e).inquiryOwner = s.inquiryOwner := by
  cases e <;> simp [step, depart, transfer, hear] <;> split <;> simp

theorem administrative_history_preserves_evidence (s : Case) (events : List Admin) :
    (run s events).award = s.award ∧ (run s events).receipts = s.receipts ∧
      (run s events).receiptDecisions = s.receiptDecisions ∧ (run s events).inquiryOwner = s.inquiryOwner := by
  induction events generalizing s with
  | nil => exact ⟨rfl,rfl,rfl,rfl⟩
  | cons e es ih =>
    have h := step_keeps_evidence s e
    have tail := ih (step s e)
    exact ⟨tail.1.trans h.1, tail.2.1.trans h.2.1, tail.2.2.1.trans h.2.2.1, tail.2.2.2.trans h.2.2.2⟩

theorem paperwork_cannot_establish_delivery (s : Case) (events : List Admin)
    (missing : s.receipts = []) : delivery (run s events) = .unknown := by
  have h := administrative_history_preserves_evidence s events
  simp [delivery, netBalance, h.2.1, missing, Ledger.assess, Ledger.atTick,
    Ledger.consensus, classifyBalance, Id.run]

end AnswerableCare.Duty
