import AnswerableCare.Ledger

open AnswerableCare.Ledger

-- One proposition, at one effective tick. The disposition covers exactly a and b.
def a : Entry Bool := ⟨8, 1, true⟩
def b : Entry Bool := ⟨8, 2, false⟩
def c : Entry Bool := ⟨8, 3, false⟩
def resolution : Resolution Bool := ⟨8, 9, 42, [a,b], true⟩

def label (rows : List (Entry Bool)) (rs : List (Resolution Bool)) : String :=
  match atTick rows rs 8 with
  | .missing => "missing"
  | .disputed => "disputed"
  | .agreed true => "positive"
  | .agreed false => "negative"

def main : IO Unit := do
  for (name, rows, decisions) in [
      ("empty", [], []), ("one", [a], []), ("opposed", [a,b], []),
      ("reverse", [b,a], []), ("settled", [b,a], [resolution]),
      ("duplicate", [a,b,a], [resolution]), ("reopened", [a,b,c], [resolution]),
      ("negative", [b], [])] do
    IO.println (name ++ " " ++ label rows decisions)
