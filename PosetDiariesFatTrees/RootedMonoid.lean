import PosetDiariesFatTrees.GapDeletion
import PosetDiariesFatTrees.BoringExtension

/-! M2 for the concrete isometric family. The reinserted letter is
prescribed on the image of the deleted map at one level, then extended
by the directed-distance extension lemma. This avoids a separate
coordinate-projection formula. -/
namespace PosetDiariesFatTrees

theorem wordDelta_self (u : Word) : wordDelta u u = 0 := by
  apply Nat.le_antisymm
  · change (Finset.range (min u.length u.length)).sup
      (fun i => coord u i - coord u i) ≤ 0
    apply Finset.sup_le_iff.mpr
    intro i _
    omega
  · exact Nat.zero_le _

theorem wordDelta_triangle {u v w : Word} (huv : u.length = v.length)
    (hvw : v.length = w.length) :
    wordDelta u w ≤ wordDelta u v + wordDelta v w := by
  change (Finset.range (min u.length w.length)).sup
    (fun i => coord w i - coord u i) ≤ wordDelta u v + wordDelta v w
  apply Finset.sup_le_iff.mpr
  intro i hi
  have h := Finset.mem_range.mp hi
  have hiu : i < u.length := lt_of_lt_of_le h (min_le_left _ _)
  have hiv : i < v.length := by omega
  have hiw : i < w.length := by omega
  have h₁ := wordDelta_coordinate (u := u) (v := v) hiu hiv
  have h₂ := wordDelta_coordinate (u := v) (v := w) hiv hiw
  omega

namespace RootedWord

open SuccessorTree

variable {A : Set Word} [Finite A]

abbrev AtLevel (A : Set Word) (m : Nat) :=
  {x : RootedWord A // x.tail.length = m}

def levelDist {m : Nat} (x y : AtLevel A m) : Nat :=
  wordDelta x.val.absolute y.val.absolute

theorem levelDist_self {m : Nat} (x : AtLevel A m) :
    levelDist x x = 0 :=
  wordDelta_self _

theorem levelDist_triangle {l m : Nat} (hl : ∀ a ∈ A, a.length = l)
    (x y z : AtLevel A m) :
    levelDist x z ≤ levelDist x y + levelDist y z := by
  have hx := absolute_length hl x.val
  have hy := absolute_length hl y.val
  have hz := absolute_length hl z.val
  have hxy : x.val.tail.length = y.val.tail.length := x.property.trans y.property.symm
  have hyz : y.val.tail.length = z.val.tail.length := y.property.trans z.property.symm
  exact wordDelta_triangle (by omega) (by omega)

theorem suffix_coord_le_dist {l : Nat} (hl : ∀ a ∈ A, a.length = l)
    (x y : RootedWord A) {i : Nat} (hx : i < x.tail.length) (hy : i < y.tail.length) :
    (letterAt y.tail i).val ≤ (letterAt x.tail i).val +
      wordDelta x.absolute y.absolute := by
  have hxl := absolute_length hl x
  have hyl := absolute_length hl y
  have hd := wordDelta_coordinate (u := x.absolute) (v := y.absolute) (i := l+i)
    (by omega) (by omega)
  change coord (y.root.val ++ y.tail) (l+i) -
    coord (x.root.val ++ x.tail) (l+i) ≤ _ at hd
  rw [coord_append_right _ _ (by rw [hl y.root.val y.root.property]; omega),
    coord_append_right _ _ (by rw [hl x.root.val x.root.property]; omega),
    hl y.root.val y.root.property, hl x.root.val x.root.property,
    show l+i-l = i from by omega] at hd
  change coord y.tail i ≤ coord x.tail i + wordDelta x.absolute y.absolute
  omega

/-- The exact image-level assumption is lambda_F(n)=m+1; m is skipped. -/
theorem factor_last_gap [Nonempty A] {l n m : Nat}
    (hl : ∀ a ∈ A, a.length = l)
    (F : AmbientShape (A := A)) (hF : F ∈ isometricMaps (A := A))
    (hs : F.Skips m) (a : RootedWord A)
    (ha : a.tail.length = n) (hFa : (F a).tail.length = m+1) :
    ∃ F1 F2 : AmbientShape (A := A),
      F1 ∈ isometricMaps (A := A) ∧ F2 ∈ isometricMaps (A := A) ∧
      F2.SkipsOnly m ∧ ∀ x : RootedWord A, x.tail.length ≤ n →
        F2 (F1 x) = F x := by
  classical
  let D := deletionMap F hs
  have hD : D ∈ isometricMaps (A := A) := deletion_isometric hl F hs hF
  have hFm (x : RootedWord A) (hx : x.tail.length = n) :
      (F x).tail.length = m+1 :=
    (shape_level_eq F (hx.trans ha.symm)).trans hFa
  have hDm (x : RootedWord A) (hx : x.tail.length = n) :
      (D x).tail.length = m := by
    change (deletion F m x).tail.length = m
    rw [deletion_length, hFm x hx]
    simp
  let B : Set (AtLevel A m) :=
    {z | ∃ x : RootedWord A, x.tail.length = n ∧ D x = z.val}
  let pick (z : B) : RootedWord A := Classical.choose z.property
  have hpick (z : B) : (pick z).tail.length = n ∧ D (pick z) = z.val.val :=
    Classical.choose_spec z.property
  let e : B → Letter := fun z => letterAt (F (pick z)).tail m
  have he : Nonexpansive (levelDist (A := A) (m := m)) e := by
    intro x y
    have hx := (hpick x).1
    have hy := (hpick y).1
    have hxy := hx.trans hy.symm
    have h := suffix_coord_le_dist hl (F (pick x)) (F (pick y))
      (i := m) (by rw [hFm _ hx]; omega) (by rw [hFm _ hy]; omega)
    change (e y).val ≤ (e x).val + _
    change (e y).val ≤ (e x).val + wordDelta (F (pick x)).absolute (F (pick y)).absolute at h
    rw [hF _ _ hxy, ← hD _ _ hxy, (hpick x).2, (hpick y).2] at h
    exact h
  let E : AtLevel A m → Letter := extend levelDist e
  have hE (z : B) : E z.val = e z := by
    apply Fin.ext
    exact extensionNat_agrees levelDist e levelDist_self he z
  have hEn (x y : AtLevel A m) :
      (E y).val ≤ (E x).val + levelDist x y :=
    extensionNat_nonexpansive levelDist e (levelDist_triangle hl) x y
  let e' : RootedWord A → Letter :=
    fun x => if hx : x.tail.length = m then E ⟨x,hx⟩ else 1
  have hne (x y : RootedWord A) (hx : x.tail.length = m) (hy : y.tail.length = m) :
      (e' y).val ≤ (e' x).val + wordDelta x.absolute y.absolute := by
    simpa only [e', dif_pos hx, dif_pos hy, levelDist] using hEn ⟨x,hx⟩ ⟨y,hy⟩
  refine ⟨D, gapMap m e', hD, gap_isometric hl m e' hne, gap_skipsOnly m e', ?_⟩
  intro x hx
  by_cases hxn : x.tail.length = n
  · let z : AtLevel A m := ⟨D x, hDm x hxn⟩
    let zB : B := ⟨z, ⟨x,hxn,rfl⟩⟩
    have hp : pick zB = x := D.injective (hpick zB).2
    have hlabel : e' (D x) = letterAt (F x).tail m := by
      have h := hE zB
      change E z = e zB at h
      change (if hx : (D x).tail.length = m then E ⟨D x,hx⟩ else 1) = _
      rw [dif_pos (hDm x hxn)]
      exact h.trans (by change letterAt (F (pick zB)).tail m = _; rw [hp])
    have hcut : cut (D x) m = D x := by
      apply RootedWord.ext
      · rfl
      · change (D x).tail.take m = (D x).tail
        exact List.take_of_length_le (hDm x hxn).le
    change gapFun m e' (D x) = F x
    apply RootedWord.ext
    · rfl
    · change (D x).tail.insertIdx m (e' (cut (D x) m)) = (F x).tail
      rw [hcut,hlabel]
      exact insert_erase_restore _ (by rw [hFm x hxn]; omega)
  · have hlt : x.tail.length < a.tail.length := by omega
    have hFlt := shape_level_strict F hlt
    have hsk := skipped_ne F hs x
    have hbelow : (F x).tail.length < m := by omega
    have hD_eq : D x = F x := deletion_eq_below F m x hbelow.le
    change gapFun m e' (D x) = F x
    rw [hD_eq]
    exact gap_eq_below m e' (F x) hbelow

/-- M2 exactly in the upstream SMTree interface. -/
theorem isometric_m2 [Nonempty A] {l : Nat} (hl : ∀ a ∈ A, a.length = l)
    (n : Nat) (F : AmbientShape (A := A)) (hF : F ∈ isometricMaps (A := A))
    (a : RootedWord A) (ha : LevelTree.lev a = n)
    (hpos : 0 < LevelTree.lev (F a)) (hs : F.Skips (LevelTree.lev (F a)-1)) :
    ∃ F1 F2 : AmbientShape (A := A),
      F1 ∈ isometricMaps (A := A) ∧ F2 ∈ isometricMaps (A := A) ∧
      F2.SkipsOnly (LevelTree.lev (F a)-1) ∧
      ∀ x : RootedWord A, LevelTree.lev x ≤ n → F2 (F1 x) = F x := by
  change a.tail.length = n at ha
  change 0 < (F a).tail.length at hpos
  change F.Skips ((F a).tail.length-1) at hs
  change ∃ F1 F2 : AmbientShape (A := A),
    F1 ∈ isometricMaps (A := A) ∧ F2 ∈ isometricMaps (A := A) ∧
    F2.SkipsOnly ((F a).tail.length-1) ∧
    ∀ x : RootedWord A, x.tail.length ≤ n → F2 (F1 x) = F x
  exact factor_last_gap hl F hF hs a ha (by omega)

/-- The concrete successor-tree monoid for any nonempty finite level of
roots. Compatibility is not needed for the monoid axioms themselves. -/
noncomputable def isometricSMTree [Nonempty A] {l : Nat}
    (hl : ∀ a ∈ A, a.length = l) : SMTree (sTree (R := A)) where
  M := isometricMaps
  id_mem := isometric_id
  comp_mem := isometric_comp
  fusion_mem := isometric_fusion
  m2 := isometric_m2 hl
  m3 := isometric_m3 hl

end RootedWord
end PosetDiariesFatTrees
