import PosetDiariesFatTrees.WordMetric

/-! A shape-preserving map of rooted words copies the successor letter
at the image level of its parent. The root is unchanged. These statements
require no M1--M3 axioms. -/
namespace PosetDiariesFatTrees

def letterAt (u : Word) (i : Nat) : Letter := (u[i]?).getD 1

theorem coord_append_left (u v : Word) {i : Nat} (hi : i < u.length) :
    coord (u ++ v) i = coord u i := by
  unfold coord
  rw [List.getElem?_append_left hi]

theorem coord_append_right (u v : Word) {i : Nat} (hi : u.length ≤ i) :
    coord (u ++ v) i = coord v (i-u.length) := by
  unfold coord
  rw [List.getElem?_append_right hi]

theorem letterAt_append_left (u v : Word) {i : Nat} (hi : i < u.length) :
    letterAt (u ++ v) i = letterAt u i := by
  unfold letterAt
  rw [List.getElem?_append_left hi]

theorem letterAt_append_right (u v : Word) {i : Nat} (hi : u.length ≤ i) :
    letterAt (u ++ v) i = letterAt v (i-u.length) := by
  unfold letterAt
  rw [List.getElem?_append_right hi]

theorem letterAt_prefix {u v : Word} (h : u <+: v) {i : Nat} (hi : i < u.length) :
    letterAt u i = letterAt v i := by
  obtain ⟨w,rfl⟩ := h
  exact (letterAt_append_left u w hi).symm

theorem coord_prefix {u v : Word} (h : u <+: v) {i : Nat} (hi : i < u.length) :
    coord u i = coord v i :=
  congrArg Fin.val (letterAt_prefix h hi)

theorem letterAt_get (u : Word) (i : Nat) (hi : i < u.length) :
    letterAt u i = u[i] := by
  simp [letterAt, hi]

theorem letterAt_append_singleton (u : Word) (c : Letter) :
    letterAt (u ++ [c]) u.length = c := by
  rw [letterAt_append_right u [c] le_rfl]
  simp [letterAt]

namespace RootedWord

variable {A : Set Word} [Finite A]

theorem shape_root (F : AmbientShape (A := A)) (x : RootedWord A) :
    (F x).root = x.root := by
  let z := cut x 0
  have hz : SuccessorTree.LevelTree.lev z = 0 := by
    change (x.tail.take 0).length = 0
    simp
  have hzx : z ≤ F x := (F.root_le' hz).trans (F.map_le_of_le (cut_le x 0))
  exact (le_iff.mp hzx).1.symm

theorem child_prefix (x : RootedWord A) {i : Nat} (hi : i < x.tail.length) :
    child (cut x i) (letterAt x.tail i) ≤ x := by
  apply le_iff.mpr
  refine ⟨rfl, ?_⟩
  change x.tail.take i ++ [letterAt x.tail i] <+: x.tail
  rw [letterAt_get x.tail i hi, List.take_append_getElem hi]
  exact List.take_prefix _ _

theorem shape_child (F : AmbientShape (A := A)) (x : RootedWord A) (c : Letter) :
    child (F x) c ≤ F (child x c) := by
  have h : (sTree (R := A)).succ x [] c = some (child x c) := rfl
  obtain ⟨z,hz,hp⟩ := F.weak_succ' h
  change some (child (F x) c) = some z at hz
  rw [← Option.some.inj hz] at hp
  exact hp

/-- Relative coordinates are copied at exactly the image of the parent
level, even when the map skips levels. -/
theorem shape_copied (F : AmbientShape (A := A)) (x : RootedWord A)
    {i : Nat} (hi : i < x.tail.length) :
    (F (cut x i)).tail.length < (F x).tail.length ∧
      letterAt (F x).tail (F (cut x i)).tail.length = letterAt x.tail i := by
  let z := F (cut x i)
  let c := letterAt x.tail i
  have hp : child z c ≤ F x :=
    (shape_child F (cut x i) c).trans (F.map_le_of_le (child_prefix x hi))
  have hpre := (le_iff.mp hp).2
  have hlen := hpre.length_le
  change (z.tail ++ [c]).length ≤ (F x).tail.length at hlen
  simp only [List.length_append, List.length_singleton] at hlen
  refine ⟨by change z.tail.length < (F x).tail.length; omega, ?_⟩
  change letterAt (F x).tail z.tail.length = c
  rw [← letterAt_prefix hpre (by change z.tail.length < (z.tail ++ [c]).length; simp),
    show (child z c).tail = z.tail ++ [c] from rfl, letterAt_append_singleton]

theorem shape_copy_coord (F : AmbientShape (A := A)) (x : RootedWord A)
    {i : Nat} (hi : i < x.tail.length) :
    coord (F x).tail (F (cut x i)).tail.length = coord x.tail i :=
  congrArg Fin.val (shape_copied F x hi).2

/-- A fixed projection of the suffix letters is non-expansive at its level. -/
theorem suffix_projection_nonexpansive {l : Nat} (hl : ∀ a ∈ A, a.length = l)
    {n m : Nat} (hnm : n < m) (x y : RootedWord A)
    (hx : x.tail.length = m) (hy : y.tail.length = m) :
    (letterAt y.tail n).val ≤ (letterAt x.tail n).val +
      wordDelta x.absolute y.absolute := by
  have hxl := absolute_length hl x
  have hyl := absolute_length hl y
  have h := wordDelta_coordinate (u := x.absolute) (v := y.absolute) (i := l+n)
    (by omega) (by omega)
  change coord (y.root.val ++ y.tail) (l+n) -
    coord (x.root.val ++ x.tail) (l+n) ≤ wordDelta x.absolute y.absolute at h
  rw [coord_append_right _ _ (by rw [hl y.root.val y.root.property]; omega),
    coord_append_right _ _ (by rw [hl x.root.val x.root.property]; omega)] at h
  rw [hl y.root.val y.root.property, hl x.root.val x.root.property] at h
  have he : l+n-l = n := by omega
  rw [he] at h
  change coord y.tail n ≤ coord x.tail n + wordDelta x.absolute y.absolute
  omega

end RootedWord
end PosetDiariesFatTrees
