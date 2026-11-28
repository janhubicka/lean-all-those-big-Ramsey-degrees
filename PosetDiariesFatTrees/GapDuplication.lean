import PosetDiariesFatTrees.GapInsertion
import PosetDiariesFatTrees.ShapeCoordinates

/-! M3 for the concrete isometric family of rooted word maps. -/
namespace PosetDiariesFatTrees.RootedWord

open SuccessorTree

variable {A : Set Word} [Finite A] [Nonempty A]

def duplicate (n m : Nat) : AmbientShape (A := A) :=
  gapMap m (fun x => letterAt x.tail n)

theorem duplicate_mem {l : Nat} (hl : ∀ a ∈ A, a.length = l)
    {n m : Nat} (hnm : n < m) :
    duplicate (A := A) n m ∈ isometricMaps (A := A) :=
  gap_isometric hl m _ (suffix_projection_nonexpansive hl hnm)

theorem duplicate_skipsOnly (n m : Nat) :
    (duplicate (A := A) n m).SkipsOnly m :=
  gap_skipsOnly m _

theorem duplicate_child {n m : Nat} (hnm : n < m)
    (a b : RootedWord A) (p : List (RootedWord A)) (c : Letter) (s : RootedWord A)
    (ha : LevelTree.lev a = n) (hb : LevelTree.lev b = m)
    (hs : (sTree (R := A)).succ a p c = some s) (hsub : s ≤ b) :
    (sTree (R := A)).succ b p c = some (duplicate n m b) := by
  change successor a p c = some s at hs
  cases p with
  | cons x p => simp [successor] at hs
  | nil =>
    have he : child a c = s := Option.some.inj hs
    subst s
    change a.tail.length = n at ha
    change b.tail.length = m at hb
    have hp := (le_iff.mp hsub).2
    have hc : letterAt b.tail n = c := by
      have h := letterAt_prefix hp (i := n) (by change n < (a.tail ++ [c]).length; simp [ha])
      rw [← h]
      change letterAt (a.tail ++ [c]) n = c
      rw [← ha, letterAt_append_singleton]
    have hcut : cut b m = b := by
      apply RootedWord.ext
      · rfl
      · change b.tail.take m = b.tail
        exact List.take_of_length_le hb.le
    change some (child b c) = some (gapFun m (fun x => letterAt x.tail n) b)
    congr 1
    apply RootedWord.ext
    · rfl
    · change b.tail ++ [c] = b.tail.insertIdx m (letterAt (cut b m).tail n)
      rw [hcut,hc,← hb,List.insertIdx_length_self]

/-- The literal M3 field of the upstream successor-tree structure. -/
theorem isometric_m3 {l : Nat} (hl : ∀ a ∈ A, a.length = l) (n m : Nat)
    (hnm : n < m) :
    ∃ D : AmbientShape (A := A),
      D ∈ isometricMaps (A := A) ∧ D.SkipsOnly m ∧
      ∀ (a b : RootedWord A) (p : List (RootedWord A)) (c : Letter) (s : RootedWord A),
        LevelTree.lev a = n → LevelTree.lev b = m →
        (sTree (R := A)).succ a p c = some s → s ≤ b →
        (sTree (R := A)).succ b p c = some (D b) :=
  ⟨duplicate n m, duplicate_mem hl hnm, duplicate_skipsOnly n m,
    fun a b p c s ha hb hs hsub => duplicate_child hnm a b p c s ha hb hs hsub⟩

end PosetDiariesFatTrees.RootedWord
