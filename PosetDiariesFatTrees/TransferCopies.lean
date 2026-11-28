import PosetDiariesFatTrees.NormalizedAction

/-! Splicing is used with a particular compatible tail. The
normalization map need not act correctly on all other tails. -/
namespace PosetDiariesFatTrees.CopySpace

open CodedPoset RootedWord RamseySpace

theorem splice_copy_from_relative {s : Nat → Word}
    (hs : StrictMono (fun i => (s i).length))
    (X Y : Copy s) (l : Nat) (f : Word → Word)
    (hstem : belowCut (Set.range X.val) l ⊆ Set.range Y.val)
    (hmap : ∀ w ∈ aboveCut (Set.range X.val) l,
      f w ∈ Set.range Y.val ∧ l < (f w).length ∧ (f w).take l = w.take l)
    (hcomp : ∀ w ∈ aboveCut (Set.range X.val) l,
      relativeShape (aboveCut (Set.range X.val) l) l w =
        relativeShape (f '' aboveCut (Set.range X.val) l) l (f w)) :
    ∃ Z : Copy s, reduction Z Y ∧
      (∀ i, Z.val i = spliceMap l f (X.val i)) ∧
      ∀ k ≤ l, level (Set.range Z.val) k = level (Set.range X.val) k := by
  let S := Set.range X.val
  let W := belowCut S l
  let T := aboveCut S l
  let U := f '' T
  let z (i : Nat) := spliceMap l f (X.val i)
  have hS : W ∪ T = S := cut_partition S l
  have hz : Set.range z = W ∪ U := range_splice X.val l f
  have hW : ∀ w ∈ W, w.length < l := fun _ hw => hw.2
  have hT : ∀ w ∈ T, l ≤ w.length := fun _ hw => hw.2
  have hU : ∀ w ∈ U, l ≤ w.length := by
    rintro w ⟨v,hv,rfl⟩
    exact (hmap v hv).2.1.le
  have hroot : level T l = level U l :=
    (image_roots_eq f hT (fun w hw => (hmap w hw).2.1.le)
      (fun w hw => (hmap w hw).2.2)).symm
  have hshape := splice_shape hW hT hU hroot
  have hshape' (i : Nat) : shape (Set.range z) (z i) = s i := by
    have hx : X.val i ∈ S := ⟨i,rfl⟩
    have he := X.property.2.2 i
    change shape S (X.val i) = s i at he
    rw [← hS] at he
    rw [hz]
    by_cases hi : (X.val i).length < l
    · have hw : X.val i ∈ W := ⟨hx,hi⟩
      have hh := hshape.1 _ hw
      change shape (W ∪ U) (spliceMap l f (X.val i)) = s i
      rw [spliceMap,if_pos hi,← hh]
      exact he
    · have ht : X.val i ∈ T := ⟨hx,by omega⟩
      have hu : f (X.val i) ∈ U := ⟨X.val i,ht,rfl⟩
      have hh := hshape.2 _ ht _ hu (hmap _ ht).2.2.symm (hcomp _ ht)
      change shape (W ∪ U) (spliceMap l f (X.val i)) = s i
      rw [spliceMap,if_neg hi,← hh]
      exact he
  have hsubY : Set.range z ⊆ Set.range Y.val := by
    rw [hz]
    rintro w (hw | ⟨u,hu,rfl⟩)
    · exact hstem hw
    · exact (hmap u hu).1
  have hmono : StrictMono (fun i => (z i).length) := by
    intro i j hij
    apply (shape_length_lt_iff (show z i ∈ Set.range z from ⟨i,rfl⟩)
      (show z j ∈ Set.range z from ⟨j,rfl⟩)).mp
    rw [hshape' i,hshape' j]
    exact hs hij
  let Z : Copy s := ⟨z,hmono,hsubY.trans Y.property.2.1,hshape'⟩
  refine ⟨Z,hsubY,fun _ => rfl,?_⟩
  intro k hk
  change level (Set.range z) k = level S k
  rw [hz,← hS]
  exact (splice_level_below hT hU hroot hk).symm

open SuccessorTree SuccessorTree.SMTree

variable {A : Set Word} {l : Nat} [Finite A] [Nonempty A]

/-- The map on an individual reference word is explicit and uses
a single evaluation of the ambient monoid map. -/
noncomputable def transferWord (hl : ∀ a ∈ A, a.length = l)
    {Y : Set Word} (R : RootedReplacement A l Y)
    (T : Set Word) (F : AmbientShape (A := A)) (w : Word) : Word :=
  spliceMap l (fun u => R.map (normalizedAction hl T F u)) w

theorem exists_transferCopy {s : Nat → Word} (P : DiaryBase s)
    (hsub : LiteralSubdiary) (hl : ∀ a ∈ A, a.length = l)
    (X Y : Copy s) (R : RootedReplacement A l (Set.range Y.val))
    (hstem : belowCut (Set.range X.val) l ⊆ Set.range Y.val)
    (hcones : aboveCut (Set.range X.val) l ⊆ coneWords A)
    (F : AmbientShape (A := A)) (hF : F ∈ isometricMaps (A := A)) :
    ∃ Z : Copy s, reduction Z Y ∧
      (∀ i, Z.val i = transferWord hl R (aboveCut (Set.range X.val) l) F (X.val i)) ∧
      ∀ k ≤ l, level (Set.range Z.val) k = level (Set.range X.val) k := by
  let T := aboveCut (Set.range X.val) l
  have hc : PairwiseCompatible T :=
    fun u hu v hv h => copy_compatible P.compatible X u hu.1 v hv.1 h
  have ha : PrefixAntichain T :=
    fun u hu v hv h => P.diary.1 u (X.property.2.1 hu.1) v (X.property.2.1 hv.1) h
  have hD : IsDiary (shapeType (Set.range X.val)) := by
    rw [copy_shapeType X]
    exact P.diary
  have hd : IsDiary (shapeType T) :=
    subdiary_of_diary_type hsub (copy_compatible P.compatible X) hD (fun _ h => h.1)
  obtain ⟨hmap,hcomp⟩ := normalized_then_replace hl hcones hc ha hd R F hF
  exact splice_copy_from_relative P.strictLength X Y l _ hstem hmap hcomp

noncomputable def transferCopy {s : Nat → Word} (P : DiaryBase s)
    (hsub : LiteralSubdiary) (hl : ∀ a ∈ A, a.length = l)
    (X Y : Copy s) (R : RootedReplacement A l (Set.range Y.val))
    (hstem : belowCut (Set.range X.val) l ⊆ Set.range Y.val)
    (hcones : aboveCut (Set.range X.val) l ⊆ coneWords A)
    (F : AmbientShape (A := A)) (hF : F ∈ isometricMaps (A := A)) : Copy s :=
  Classical.choose (exists_transferCopy P hsub hl X Y R hstem hcones F hF)

theorem transferCopy_spec {s : Nat → Word} (P : DiaryBase s)
    (hsub : LiteralSubdiary) (hl : ∀ a ∈ A, a.length = l)
    (X Y : Copy s) (R : RootedReplacement A l (Set.range Y.val))
    (hstem : belowCut (Set.range X.val) l ⊆ Set.range Y.val)
    (hcones : aboveCut (Set.range X.val) l ⊆ coneWords A)
    (F : AmbientShape (A := A)) (hF : F ∈ isometricMaps (A := A)) :
    let Z := transferCopy P hsub hl X Y R hstem hcones F hF
    reduction Z Y ∧
      (∀ i, Z.val i = transferWord hl R (aboveCut (Set.range X.val) l) F (X.val i)) ∧
      ∀ k ≤ l, level (Set.range Z.val) k = level (Set.range X.val) k :=
  Classical.choose_spec (exists_transferCopy P hsub hl X Y R hstem hcones F hF)

end PosetDiariesFatTrees.CopySpace
