import Std

namespace AnswerableCare.Ledger

inductive Status (α : Type) where
  | missing | agreed (value : α) | disputed
  deriving DecidableEq, Repr

structure Entry (α : Type) where
  tick : Nat
  source : Nat
  value : α
  deriving DecidableEq, Repr

/-- One adjudication of a specific effective time. The basis identifies
the complete observed records, including their contents and source IDs. -/
structure Resolution (α : Type) where
  effective : Nat
  issued : Nat
  evidence : Nat
  basis : List (Entry α)
  value : α
  deriving DecidableEq, Repr

def retain [DecidableEq α] (a : α) (xs : List α) : List α :=
  if a ∈ xs then xs else a :: xs

private def add [DecidableEq α] (a : α) : Status α → Status α
  | .missing => .agreed a
  | .agreed b => if a = b then .agreed a else .disputed
  | .disputed => .disputed

def consensus [DecidableEq α] (xs : List α) : Status α := xs.foldr add .missing

theorem consensus_permutation [DecidableEq α] {xs ys : List α} (h : xs.Perm ys) :
    consensus xs = consensus ys := by
  apply h.foldr_eq'
  intro x _ y _ z
  cases z with
  | missing => by_cases eqv : x = y <;> simp [add, eqv, Ne.symm]
  | agreed v =>
    by_cases xv : x = v <;> by_cases yv : y = v <;> simp_all [add]
  | disputed => rfl

private def latest (xs : List Nat) : Nat := xs.foldr max 0

private theorem latest_perm {xs ys : List Nat} (h : xs.Perm ys) : latest xs = latest ys :=
  h.foldr_eq' (fun x _ y _ z => by omega) 0

def latestTime (rows : List α) (stamp : α → Nat) := latest (rows.map stamp)

/-- A tie between unequal records fails closed. Identical duplicate records
agree. A strictly later explicit record supersedes the tie. -/
def mostRecent [DecidableEq α] (rows : List α) (stamp : α → Nat) : Status α :=
  consensus (rows.filter (fun r => stamp r == latestTime rows stamp))

@[simp] theorem mostRecent_single [DecidableEq α] (a : α) (stamp : α → Nat) :
    mostRecent [a] stamp = .agreed a := by
  simp [mostRecent, latestTime, latest, consensus, add]

@[simp] theorem mostRecent_nil [DecidableEq α] (stamp : α → Nat) :
    mostRecent [] stamp = .missing := rfl

theorem mostRecent_permutation [DecidableEq α] {xs ys : List α} (h : xs.Perm ys) (stamp : α → Nat) :
    mostRecent xs stamp = mostRecent ys stamp := by
  unfold mostRecent latestTime
  rw [latest_perm (h.map stamp)]
  exact consensus_permutation (h.filter _)

theorem latestTime_le {rows : List α} (stamp : α → Nat) (bound : Nat)
    (h : ∀ r ∈ rows, stamp r ≤ bound) : latestTime rows stamp ≤ bound := by
  induction rows with
  | nil => exact Nat.zero_le _
  | cons r rs ih =>
    change max (stamp r) (latestTime rs stamp) ≤ bound
    have hr := h r (by simp)
    have ht := ih (fun x hx => h x (List.mem_cons_of_mem _ hx))
    omega

theorem recent_member_agrees_or_conflicts [DecidableEq α] (a : α) (rows : List α) (stamp : α → Nat)
    (bound : ∀ r ∈ rows, stamp r ≤ stamp a) :
    mostRecent (a :: rows) stamp = .agreed a ∨ mostRecent (a :: rows) stamp = .disputed := by
  have h := latestTime_le stamp (stamp a) bound
  have tick : latestTime (a :: rows) stamp = stamp a := Nat.max_eq_left h
  simp only [mostRecent, tick, List.filter_cons, beq_self_eq_true, if_true, consensus, List.foldr_cons]
  cases (List.filter (fun r => stamp r == stamp a) rows).foldr add .missing with
  | missing => exact Or.inl rfl
  | disputed => exact Or.inr rfl
  | agreed b =>
    by_cases eqv : a = b <;> simp [add, eqv]

private theorem all_perm {xs ys : List α} (h : xs.Perm ys) (p : α → Bool) :
    xs.all p = ys.all p := by
  apply Bool.eq_iff_iff.mpr
  simp only [List.all_eq_true]
  exact ⟨fun f x hx => f x (h.mem_iff.mpr hx), fun f x hx => f x (h.mem_iff.mp hx)⟩

theorem any_perm {xs ys : List α} (h : xs.Perm ys) (p : α → Bool) :
    xs.any p = ys.any p := by
  apply Bool.eq_iff_iff.mpr
  simp only [List.any_eq_true]
  exact ⟨fun ⟨x,hx,hp⟩ => ⟨x,h.mem_iff.mp hx,hp⟩, fun ⟨x,hx,hp⟩ => ⟨x,h.mem_iff.mpr hx,hp⟩⟩

private def sameBasis [DecidableEq α] (xs ys : List α) : Bool :=
  xs.all (fun x => decide (x ∈ ys)) && ys.all (fun y => decide (y ∈ xs))

private theorem basis_perm [DecidableEq α] {xs ys : List α} (h : xs.Perm ys) (basis : List α) :
    sameBasis xs basis = sameBasis ys basis := by
  unfold sameBasis
  rw [all_perm h]
  simp only [h.mem_iff]

/-- Conflict is determined by substantive value. Independent sources can
support the same value. A new conflicting source reopens a previously
adjudicated group when the adjudication no longer covers the full basis. -/
def atTick [DecidableEq α] (rows : List (Entry α)) (decisions : List (Resolution α))
    (t : Nat) : Status α := Id.run do
  let group := rows.filter (·.tick == t)
  let raw := consensus (group.map Entry.value)
  if raw != .disputed then return raw
  let covered := decisions.filter fun d =>
    d.effective == t && t < d.issued && sameBasis group d.basis
  let last := latest (covered.map Resolution.issued)
  let votes := (covered.filter (·.issued == last)).map Resolution.value
  match consensus votes with
  | .agreed value => return .agreed value
  | _ => return .disputed

theorem atTick_permutation [DecidableEq α] {xs ys : List (Entry α)}
    {as_ bs : List (Resolution α)} (rows : xs.Perm ys) (decisions : as_.Perm bs) (t : Nat) :
    atTick xs as_ t = atTick ys bs t := by
  have group := rows.filter (·.tick == t)
  have raw := consensus_permutation (group.map Entry.value)
  have covered := decisions.filter (fun d => d.effective == t && t < d.issued &&
    sameBasis (ys.filter (·.tick == t)) d.basis)
  have last := latest_perm (covered.map Resolution.issued)
  unfold atTick
  simp only [raw, basis_perm group, last]
  rw [consensus_permutation ((covered.filter _).map Resolution.value)]

/-- An unresolved conflict at any observed time keeps reconciliation open.
With all conflicts settled, the latest observed time determines the balance
or finding. The complete input log is retained for later challenge. -/
def assess [DecidableEq α] (rows : List (Entry α)) (decisions : List (Resolution α)) : Status α :=
  let atTime := atTick rows decisions
  let times := rows.map Entry.tick
  if times.any (fun t => atTime t == .disputed) then .disputed else atTime (latest times)

theorem assess_permutation [DecidableEq α] {xs ys : List (Entry α)}
    {as_ bs : List (Resolution α)} (rows : xs.Perm ys) (decisions : as_.Perm bs) :
    assess xs as_ = assess ys bs := by
  have same := atTick_permutation rows decisions
  have times := rows.map Entry.tick
  simp only [assess, same, any_perm times, latest_perm times]

end AnswerableCare.Ledger
