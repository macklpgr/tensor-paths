import Mathlib.Data.Bool.Basic

/-! Finite checks of the local costs in the cubic reduction. A true bit
is 1. Crossings in encoded bits count the lost internal edges of a ring. -/
namespace TensorPaths.Pieces

def wt (a : Bool) : Nat := if a then 1 else 0

def diff (a b : Bool) : Nat := wt (a != b)

def four (a b c d : Bool) : Nat := wt a + wt b + wt c + wt d

def six (a b c d e f : Bool) : Nat := four a b c d + wt e + wt f

def cross4 (a b c d : Bool) : Nat :=
  diff a b + diff b c + diff c d + diff d a

def cross6 (a b c d e f : Bool) : Nat :=
  diff a b + diff b c + diff c d + diff d e + diff e f + diff f a

/-- A column with arbitrary external requests. The two possible constants
lose the number of true or false requests respectively. -/
theorem column : ∀ a b c d i j k l : Bool,
    min (four i j k l) (4 - four i j k l) ≤
      cross4 a b c d + diff a i + diff b j + diff c k + diff d l := by
  decide

/-- A row with identical requests on positions zero and three. -/
theorem row : ∀ a b c d e f x i j k l : Bool,
    min (six x i j x k l) (6 - six x i j x k l) ≤
      cross6 a b c d e f + diff a x + diff b i + diff c j + diff d x + diff e k + diff f l := by
  decide

/-- Given constant rows, a column receives four requests, one for each
row. The diagonal asks for equality. Either column bit can be chosen. -/
def majority (a b c d : Bool) : Nat :=
  max (four a b c d) (4-four a b c d)

def optimized (a b c d : Bool) : Nat :=
  majority a (!b) (!c) (!d) + majority (!a) b (!c) (!d) +
  majority (!a) (!b) c (!d) + majority (!a) (!b) (!c) d

theorem parity : ∀ a b c d : Bool,
    optimized a b c d = 12 - 2 * (four a b c d % 2) := by
  decide

def sevenEdges (a b c d e f g h : Bool) : Nat :=
  diff a b + diff b c + diff c d + diff d e + diff e f + diff f g + diff g h

def terminals (b d f g i k m n : Bool) : Nat := four b d f g + four i k m n

set_option maxHeartbeats 1200000 in
/-- The eight terminals are vertices 1,3,5,6,8,10,12,13. The chords
join 0 to 7, 2 to 9 and 4 to 11. -/
theorem block : ∀ a b c d e f g h i j k l m n : Bool,
    min (terminals b d f g i k m n) (8-terminals b d f g i k m n) ≤
      sevenEdges a b c d e f g h + sevenEdges h i j k l m n a +
      diff a h + diff c j + diff e l := by
  decide

end TensorPaths.Pieces
#print axioms TensorPaths.Pieces.column
#print axioms TensorPaths.Pieces.row
#print axioms TensorPaths.Pieces.parity
#print axioms TensorPaths.Pieces.block
