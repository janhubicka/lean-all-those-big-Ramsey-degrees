import PosetDiariesFatTrees.WordOrder

/-! Word is an abbreviation for a list. List's existing LE and LT
instances are NOT the coded poset order. Activate all three
projections together, locally in files about the coded poset.
The prefix order on RootedWord is independent of this scope. -/
namespace PosetDiariesFatTrees.CodedOrder

scoped instance (priority := 2000) : LE Word :=
  codedWordOrder.toPreorder.toLE

scoped instance (priority := 2000) : LT Word :=
  codedWordOrder.toPreorder.toLT

scoped instance (priority := 2000) : PartialOrder Word :=
  codedWordOrder

open scoped CodedOrder

theorem le_def (u v : Word) : u ≤ v ↔ wordLE u v := Iff.rfl
theorem lt_def (u v : Word) : u < v ↔ wordLE u v ∧ ¬ wordLE v u := Iff.rfl

end PosetDiariesFatTrees.CodedOrder
