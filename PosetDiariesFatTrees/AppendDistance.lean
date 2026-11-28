import PosetDiariesFatTrees.WordDistance
import Mathlib.Data.Fin.Tuple.Basic

namespace PosetDiariesFatTrees

/-- Appending a letter adds exactly one coordinate to the directed maximum. -/
theorem delta_snoc {n : Nat} (u v : LevelWord n) (a b : Letter) :
    delta (Fin.snoc (α := fun _ => Letter) u a) (Fin.snoc (α := fun _ => Letter) v b) = max (delta u v) (b.val - a.val) := by
  apply Nat.le_antisymm
  · change Finset.univ.sup
      (fun i : Fin (n + 1) => (Fin.snoc (α := fun _ => Letter) v b i).val - (Fin.snoc (α := fun _ => Letter) u a i).val) ≤
        max (delta u v) (b.val - a.val)
    apply Finset.sup_le_iff.mpr
    intro i _
    refine Fin.lastCases (motive := fun i =>
      (Fin.snoc (α := fun _ => Letter) v b i).val - (Fin.snoc (α := fun _ => Letter) u a i).val ≤
        max (delta u v) (b.val - a.val)) ?_ (fun j => ?_) i
    · simpa using le_max_right (delta u v) (b.val - a.val)
    · simpa using (coordinate_le_delta u v j).trans
        (le_max_left (delta u v) (b.val - a.val))
  · apply max_le
    · change Finset.univ.sup (fun i : Fin n => (v i).val - (u i).val) ≤
        delta (Fin.snoc (α := fun _ => Letter) u a) (Fin.snoc (α := fun _ => Letter) v b)
      apply Finset.sup_le_iff.mpr
      intro i _
      simpa using coordinate_le_delta (Fin.snoc (α := fun _ => Letter) u a) (Fin.snoc (α := fun _ => Letter) v b) i.castSucc
    · simpa using coordinate_le_delta (Fin.snoc (α := fun _ => Letter) u a) (Fin.snoc (α := fun _ => Letter) v b) (Fin.last n)

theorem delta_snoc_eq_iff {n : Nat} (u v : LevelWord n) (a b : Letter) :
    delta (Fin.snoc (α := fun _ => Letter) u a) (Fin.snoc (α := fun _ => Letter) v b) = delta u v ↔
      b.val ≤ a.val + delta u v := by
  rw [delta_snoc]
  constructor
  · intro h
    have hm := le_max_right (delta u v) (b.val - a.val)
    omega
  · intro h
    have hd : b.val - a.val ≤ delta u v := by omega
    exact max_eq_left hd

theorem delta_snoc_nonexpansive {n : Nat} {B : Set (LevelWord n)}
    (e : B → Letter) (he : Nonexpansive delta e) (u v : B) :
    delta (Fin.snoc (α := fun _ => Letter) u.val (e u)) (Fin.snoc (α := fun _ => Letter) v.val (e v)) =
      delta u.val v.val :=
  (delta_snoc_eq_iff u.val v.val (e u) (e v)).2 (he u v)

end PosetDiariesFatTrees
