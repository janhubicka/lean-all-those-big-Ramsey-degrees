import PosetDiariesFatTrees.LevelBridge
import PosetDiariesFatTrees.RootedWords
import SuccessorTree.Monoid

/-! Directed distance in the list representation and the isometric
shape-map family. The latter is closed under identity, composition and
fusion. Its equality with the manuscript's insertion-defined monoid and
M2/M3 are separate obligations. -/
namespace PosetDiariesFatTrees

def wordDelta (u v : Word) : Nat :=
  (Finset.range (min u.length v.length)).sup (fun i => coord v i - coord u i)

theorem wordDelta_coordinate {u v : Word} {i : Nat}
    (hu : i < u.length) (hv : i < v.length) :
    coord v i - coord u i ≤ wordDelta u v := by
  unfold wordDelta
  exact Finset.le_sup (s := Finset.range (min u.length v.length))
    (f := fun j => coord v j - coord u j)
    (Finset.mem_range.mpr (lt_min hu hv))

theorem wordDelta_ofFn {n : Nat} (u v : LevelWord n) :
    wordDelta (List.ofFn u) (List.ofFn v) = delta u v := by
  apply Nat.le_antisymm
  · unfold wordDelta
    apply Finset.sup_le_iff.mpr
    intro i hi
    have hin : i < n := by simpa using Finset.mem_range.mp hi
    rw [coord_ofFn u i hin, coord_ofFn v i hin]
    exact coordinate_le_delta u v ⟨i,hin⟩
  · unfold delta
    apply Finset.sup_le_iff.mpr
    intro i _
    have h := wordDelta_coordinate
      (u := List.ofFn u) (v := List.ofFn v) (i := i.val)
      (by simpa using i.isLt) (by simpa using i.isLt)
    simpa only [coord_ofFn u i.val i.isLt, coord_ofFn v i.val i.isLt] using h

/-- Selecting coordinates, including repeated coordinates, cannot increase
the directed distance. Used for both the deletion factor and duplication. -/
theorem delta_project {m n : Nat} (p : Fin m → Fin n) (u v : LevelWord n) :
    delta (u ∘ p) (v ∘ p) ≤ delta u v := by
  unfold delta
  apply Finset.sup_le_iff.mpr
  intro i _
  exact coordinate_le_delta u v (p i)

theorem projection_nonexpansive {n : Nat} (i : Fin n) (u v : LevelWord n) :
    (v i).val ≤ (u i).val + delta u v := by
  have h := coordinate_le_delta u v i
  omega

theorem wordDelta_take_le (u v : Word) (k : Nat) :
    wordDelta (u.take k) (v.take k) ≤ wordDelta u v := by
  unfold wordDelta at *
  apply Finset.sup_le_iff.mpr
  intro i hi
  have hm := Finset.mem_range.mp hi
  have hu : i < (u.take k).length := lt_of_lt_of_le hm (min_le_left _ _)
  have hv : i < (v.take k).length := lt_of_lt_of_le hm (min_le_right _ _)
  simp only [List.length_take] at hu hv
  have hik : i < k := lt_of_lt_of_le hu (min_le_left _ _)
  have hiu : i < u.length := lt_of_lt_of_le hu (min_le_right _ _)
  have hiv : i < v.length := lt_of_lt_of_le hv (min_le_right _ _)
  rw [coord_take u hik, coord_take v hik]
  exact Finset.le_sup (s := Finset.range (min u.length v.length))
    (f := fun j => coord v j - coord u j)
    (Finset.mem_range.mpr (lt_min hiu hiv))

theorem lexLT_asymm {u v : Word} (h : lexLT u v) : ¬ lexLT v u :=
  List.lex_asymm (fun {_ _} hlt => Nat.not_lt_of_ge hlt.le) h

theorem lexLT_ne {u v : Word} (h : lexLT u v) : u ≠ v := by
  intro e
  subst v
  exact lexLT_asymm h h

/-- The three cases of the distance pair on a distinct, lex-ordered,
compatible level pair, in the same orientation as the manuscript. -/
theorem compatible_lex_pair_cases {n : Nat} {u v : LevelWord n}
    (hc : compatible (List.ofFn u) (List.ofFn v))
    (hl : lexLT (List.ofFn u) (List.ofFn v)) :
    (delta u v = 2 ∧ delta v u = 0) ∨
    (delta u v = 1 ∧ delta v u = 0) ∨
    (delta u v = 1 ∧ delta v u = 1) := by
  apply compatible_pair_cases ((compatible_ofFn_iff u v).mp hc)
  intro hr
  have h := coordLE_lex_or_eq ((coordLE_ofFn_iff v u).mpr hr)
  rcases h with he | he
  · exact lexLT_ne hl he.symm
  · exact lexLT_asymm hl he

namespace RootedWord

variable {A : Set Word} [Finite A]

abbrev AmbientShape := SuccessorTree.ShapeMap (sTree (R := A))

def IsIsometry (F : AmbientShape (A := A)) : Prop :=
  ∀ x y : RootedWord A, x.tail.length = y.tail.length →
    wordDelta (F x).absolute (F y).absolute =
      wordDelta x.absolute y.absolute

def isometricMaps : Set (AmbientShape (A := A)) := {F | IsIsometry F}

theorem isometric_id :
    SuccessorTree.ShapeMap.id (sTree (R := A)) ∈ isometricMaps (A := A) := by
  intro x y h
  rfl

theorem isometric_comp {F G : AmbientShape (A := A)}
    (hF : F ∈ isometricMaps (A := A)) (hG : G ∈ isometricMaps (A := A)) :
    F.comp G ∈ isometricMaps (A := A) := by
  intro x y h
  have hxy : (G x).tail.length = (G y).tail.length :=
    G.level_eq_of_level_eq h
  change wordDelta (F (G x)).absolute (F (G y)).absolute =
    wordDelta x.absolute y.absolute
  exact (hF (G x) (G y) hxy).trans (hG x y h)

theorem isometric_fusion (F : Nat → AmbientShape (A := A))
    (hF : ∀ n, F n ∈ isometricMaps (A := A))
    (hs : SuccessorTree.ShapeMap.FusionStable F) :
    SuccessorTree.ShapeMap.fusionLimit F hs ∈ isometricMaps (A := A) := by
  intro x y h
  change wordDelta (F x.tail.length x).absolute (F y.tail.length y).absolute =
    wordDelta x.absolute y.absolute
  rw [← h]
  exact hF x.tail.length x y h

end RootedWord
end PosetDiariesFatTrees
