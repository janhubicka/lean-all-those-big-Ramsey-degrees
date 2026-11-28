import PosetDiariesFatTrees.LevelTransport

/-! Interesting levels of compatible leaf sets are transported exactly
by the level map. At every skipped level the two adjacent level
structures are isomorphic, and no leaf occurs there. At a copied level
the two level structures are conjugate to the consecutive source
levels. Compatibility excludes the second interesting-level condition.
This argument is independent of the four diary transition axioms. -/
namespace PosetDiariesFatTrees

theorem interesting_iff_of_compatible {S : Set Word}
    (hc : PairwiseCompatible S) (n : Nat) :
    Interesting S n ↔
      ¬ Nonempty (LevelIso (level S n) (level S (n+1))) ∨
        ∃ u ∈ S, u.length = n := by
  constructor
  · rintro (h | h | h)
    · exact Or.inl h
    · obtain ⟨u,hu,v,hv,hn,_⟩ := h
      exact False.elim (hn ⟨compatible_level hc _ u hu v hv,
        compatible_level hc _ v hv u hu⟩)
    · exact Or.inr h
  · rintro (h | h)
    · exact Or.inl h
    · exact Or.inr (Or.inr h)

theorem levelIso_nonempty_congr {A B C D : Set Word}
    (e : LevelIso A C) (f : LevelIso B D) :
    Nonempty (LevelIso A B) ↔ Nonempty (LevelIso C D) := by
  constructor
  · rintro ⟨g⟩
    exact ⟨(e.symm.trans g).trans f⟩
  · rintro ⟨g⟩
    exact ⟨(e.trans g).trans f.symm⟩

namespace RootedWord

variable {A : Set Word} [Finite A] [Nonempty A]

theorem imageHeight_ge (F : AmbientShape (A := A)) (n : Nat) :
    n ≤ imageHeight F n := by
  induction n with
  | zero => exact Nat.zero_le _
  | succ n ih =>
    have h : imageHeight F n < imageHeight F (n+1) :=
      imageHeight_mono F (Nat.lt_succ_self n)
    omega

theorem leaf_at_copied_iff {l : Nat} (hl : ∀ a ∈ A, a.length = l)
    (F : AmbientShape (A := A)) (S : Set (RootedWord A)) (r : Nat) :
    (∃ u ∈ absolute '' (F '' S), u.length = l+imageHeight F r) ↔
      ∃ u ∈ absolute '' S, u.length = l+r := by
  constructor
  · rintro ⟨u,⟨x,⟨y,hy,rfl⟩,rfl⟩,hu⟩
    have he : imageHeight F y.tail.length = imageHeight F r := by
      rw [imageHeight_eq F y]
      rw [absolute_length hl] at hu
      omega
    have hylen : y.tail.length = r := (imageHeight_mono F).injective he
    exact ⟨y.absolute,⟨y,hy,rfl⟩,by rw [absolute_length hl,hylen]⟩
  · rintro ⟨u,⟨y,hy,rfl⟩,hu⟩
    rw [absolute_length hl] at hu
    have hylen : y.tail.length = r := by omega
    exact ⟨(F y).absolute,⟨F y,⟨y,hy,rfl⟩,rfl⟩,by
      rw [absolute_length hl,← imageHeight_eq F y,hylen]⟩

theorem skipped_not_interesting {l : Nat} (hl : ∀ a ∈ A, a.length = l)
    (F : AmbientShape (A := A)) (hF : F ∈ isometricMaps (A := A))
    (S : Set (RootedWord A)) (hc : PairwiseCompatible (absolute '' S))
    (j : Nat) (hskip : ∀ i, imageHeight F i ≠ j) :
    ¬ Interesting (absolute '' (F '' S)) (l+j) := by
  classical
  let hex : ∃ r, j ≤ imageHeight F r := ⟨j,imageHeight_ge F j⟩
  let r := Nat.find hex
  have hr : j ≤ imageHeight F r := Nat.find_spec hex
  have hlt : j < imageHeight F r := lt_of_le_of_ne hr (Ne.symm (hskip r))
  have hprior : ∀ i < r, imageHeight F i < j := by
    intro i hi
    exact Nat.lt_of_not_ge (Nat.find_min hex hi)
  let e := cutLevelIso hl F hF S hc r j hr hprior
  let f := cutLevelIso hl F hF S hc r (j+1) (by omega)
    (fun i hi => by have h := hprior i hi; omega)
  have hi : Nonempty (LevelIso (level (absolute '' (F '' S)) (l+j))
      (level (absolute '' (F '' S)) (l+j+1))) := by
    simpa only [Nat.add_assoc] using
      (show Nonempty (LevelIso (level (absolute '' (F '' S)) (l+j))
        (level (absolute '' (F '' S)) (l+(j+1)))) from ⟨e.symm.trans f⟩)
  intro h
  rcases (interesting_iff_of_compatible (image_compatible hl F hF hc) _).mp h with hn | hleaf
  · exact hn hi
  · obtain ⟨u,⟨x,⟨y,hy,rfl⟩,rfl⟩,hu⟩ := hleaf
    rw [absolute_length hl,← imageHeight_eq F y] at hu
    exact hskip y.tail.length (by omega)

/-- A copied level is interesting precisely when the corresponding
source level is interesting. The two adjacent level structures may
have arbitrarily large, distinct gaps between their ambient levels. -/
theorem copied_interesting_iff {l : Nat} (hl : ∀ a ∈ A, a.length = l)
    (F : AmbientShape (A := A)) (hF : F ∈ isometricMaps (A := A))
    (S : Set (RootedWord A)) (hc : PairwiseCompatible (absolute '' S)) (r : Nat) :
    Interesting (absolute '' (F '' S)) (l+imageHeight F r) ↔
      Interesting (absolute '' S) (l+r) := by
  let e := cutLevelIso hl F hF S hc r (imageHeight F r) le_rfl
    (fun i hi => imageHeight_mono F hi)
  have hnext : imageHeight F r + 1 ≤ imageHeight F (r+1) :=
    imageHeight_mono F (Nat.lt_succ_self r)
  let f := cutLevelIso hl F hF S hc (r+1) (imageHeight F r+1) hnext
    (fun i hi => by
      have h := (imageHeight_mono F).monotone (show i ≤ r by omega)
      omega)
  have hiso : Nonempty (LevelIso (level (absolute '' S) (l+r))
      (level (absolute '' S) (l+r+1))) ↔
      Nonempty (LevelIso (level (absolute '' (F '' S)) (l+imageHeight F r))
        (level (absolute '' (F '' S)) (l+imageHeight F r+1))) := by
    simpa only [Nat.add_assoc] using levelIso_nonempty_congr e f
  rw [interesting_iff_of_compatible (image_compatible hl F hF hc),
    interesting_iff_of_compatible hc,leaf_at_copied_iff hl F S r,← hiso]

/-- Exact correspondence of interesting relative levels, including
empty levels beyond all leaves of a finite set. -/
theorem interesting_image_iff {l : Nat} (hl : ∀ a ∈ A, a.length = l)
    (F : AmbientShape (A := A)) (hF : F ∈ isometricMaps (A := A))
    (S : Set (RootedWord A)) (hc : PairwiseCompatible (absolute '' S)) (j : Nat) :
    Interesting (absolute '' (F '' S)) (l+j) ↔
      ∃ r, imageHeight F r = j ∧ Interesting (absolute '' S) (l+r) := by
  classical
  constructor
  · intro hi
    by_cases he : ∃ r, imageHeight F r = j
    · obtain ⟨r,hr⟩ := he
      refine ⟨r,hr,(copied_interesting_iff hl F hF S hc r).mp ?_⟩
      rw [hr]
      exact hi
    · exact False.elim (skipped_not_interesting hl F hF S hc j
        (fun i hi' => he ⟨i,hi'⟩) hi)
  · rintro ⟨r,hr,hi⟩
    rw [← hr]
    exact (copied_interesting_iff hl F hF S hc r).mpr hi

end RootedWord
end PosetDiariesFatTrees
