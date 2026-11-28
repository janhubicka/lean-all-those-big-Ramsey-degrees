import PosetDiariesFatTrees.InterestingTransport

/-! Compressing at the interesting levels commutes with a rooted
isometric shape map. We use the ordered lists of retained coordinates
rather than an induction on diary events. -/
namespace PosetDiariesFatTrees

theorem zipIdx_eq_rangeMap (w : Word) :
    w.zipIdx = (List.range w.length).map (fun i => (letterAt w i,i)) := by
  apply List.ext_getElem (by simp)
  intro i hi hj
  have hi' : i < w.length := by simpa using hi
  rw [List.getElem_zipIdx,List.getElem_map,List.getElem_range]
  simp [letterAt_get w i hi']

noncomputable def retained (S : Set Word) (l n : Nat) : List Nat := by
  classical
  exact (List.range n).filter (fun i => decide (i < l ∨ Interesting S i))

theorem mem_retained {S : Set Word} {l n i : Nat} :
    i ∈ retained S l n ↔ i < n ∧ (i < l ∨ Interesting S i) := by
  classical
  simp [retained,List.mem_range]

theorem retained_pairwise (S : Set Word) (l n : Nat) :
    (retained S l n).Pairwise (· < ·) := by
  classical
  unfold retained
  apply List.pairwise_filter.mpr
  exact List.pairwise_lt_range.imp (fun h _ _ => h)

theorem relativeShape_retained (S : Set Word) (l : Nat) (w : Word) :
    relativeShape S l w = (retained S l w.length).map (letterAt w) := by
  classical
  unfold relativeShape retained
  rw [zipIdx_eq_rangeMap,List.filter_map,List.map_map]
  rfl

theorem sorted_eq_of_members {u v : List Nat}
    (hu : u.Pairwise (· < ·)) (hv : v.Pairwise (· < ·))
    (hm : ∀ i, i ∈ u ↔ i ∈ v) : u = v := by
  have hnu : u.Nodup := hu.imp (fun h => Nat.ne_of_lt h)
  have hnv : v.Nodup := hv.imp (fun h => Nat.ne_of_lt h)
  exact List.Perm.eq_of_pairwise
    (fun a b _ _ hab hba => by omega) hu hv
    ((List.perm_ext_iff_of_nodup hnu hnv).mpr hm)

namespace RootedWord

variable {A : Set Word} [Finite A] [Nonempty A]

noncomputable def copiedIndex (F : AmbientShape (A := A)) (l i : Nat) : Nat :=
  if i < l then i else l+imageHeight F (i-l)

theorem copiedIndex_strict (F : AmbientShape (A := A)) (l : Nat) :
    StrictMono (copiedIndex F l) := by
  intro i j hij
  by_cases hj : j < l
  · have hi : i < l := by omega
    simp [copiedIndex,hi,hj,hij]
  · by_cases hi : i < l
    · simp only [copiedIndex,if_pos hi,if_neg hj]
      omega
    · simp only [copiedIndex,if_neg hi,if_neg hj]
      have h := imageHeight_mono F (show i-l < j-l by omega)
      omega

theorem copiedIndex_lt_length {l : Nat} (hl : ∀ a ∈ A, a.length = l)
    (F : AmbientShape (A := A)) (x : RootedWord A) {i : Nat}
    (hi : i < x.absolute.length) :
    copiedIndex F l i < (F x).absolute.length := by
  have hx := absolute_length hl x
  have hFx := absolute_length hl (F x)
  by_cases hil : i < l
  · simp only [copiedIndex,if_pos hil]
    omega
  · have hr : i-l < x.tail.length := by omega
    have hj := imageHeight_mono F hr
    rw [imageHeight_eq F x] at hj
    simp only [copiedIndex,if_neg hil]
    omega

theorem copiedIndex_letter {l : Nat} (hl : ∀ a ∈ A, a.length = l)
    (F : AmbientShape (A := A)) (x : RootedWord A) {i : Nat}
    (hi : i < x.absolute.length) :
    letterAt (F x).absolute (copiedIndex F l i) = letterAt x.absolute i := by
  by_cases hil : i < l
  · simp only [copiedIndex,if_pos hil]
    change letterAt ((F x).root.val ++ (F x).tail) i =
      letterAt (x.root.val ++ x.tail) i
    rw [letterAt_append_left _ _ (by rw [hl (F x).root.val (F x).root.property]; exact hil),
      letterAt_append_left _ _ (by rw [hl x.root.val x.root.property]; exact hil),
      shape_root F x]
  · let r := i-l
    have hx := absolute_length hl x
    have hr : r < x.tail.length := by dsimp [r]; omega
    have h := (shape_copied F x hr).2
    have he := imageHeight_eq F (cut x r)
    rw [cut_length x hr.le] at he
    rw [← he] at h
    simp only [copiedIndex,if_neg hil]
    change letterAt ((F x).root.val ++ (F x).tail) (l+imageHeight F r) =
      letterAt (x.root.val ++ x.tail) i
    rw [letterAt_append_right _ _ (by rw [hl (F x).root.val (F x).root.property]; omega),
      letterAt_append_right _ _ (by rw [hl x.root.val x.root.property]; omega),
      hl (F x).root.val (F x).root.property,hl x.root.val x.root.property,
      show l+imageHeight F r-l = imageHeight F r by omega]
    exact h

theorem retained_image {l : Nat} (hl : ∀ a ∈ A, a.length = l)
    (F : AmbientShape (A := A)) (hF : F ∈ isometricMaps (A := A))
    (S : Set (RootedWord A)) (hc : PairwiseCompatible (absolute '' S))
    (x : RootedWord A) :
    (retained (absolute '' S) l x.absolute.length).map (copiedIndex F l) =
      retained (absolute '' (F '' S)) l (F x).absolute.length := by
  apply sorted_eq_of_members
  · rw [List.pairwise_map]
    exact (retained_pairwise _ _ _).imp (fun h => copiedIndex_strict F l h)
  · exact retained_pairwise _ _ _
  · intro j
    constructor
    · intro h
      obtain ⟨i,hi,rfl⟩ := List.mem_map.mp h
      obtain ⟨hi,hkeep⟩ := mem_retained.mp hi
      apply mem_retained.mpr
      refine ⟨copiedIndex_lt_length hl F x hi,?_⟩
      by_cases hil : i < l
      · exact Or.inl (by simpa [copiedIndex,hil] using hil)
      · have hI : Interesting (absolute '' S) i := hkeep.resolve_left hil
        have he : i = l+(i-l) := by omega
        have hI' := (copied_interesting_iff hl F hF S hc (i-l)).mpr (by rwa [← he])
        exact Or.inr (by simpa only [copiedIndex,if_neg hil] using hI')
    · intro h
      obtain ⟨hj,hkeep⟩ := mem_retained.mp h
      have hx := absolute_length hl x
      have hFx := absolute_length hl (F x)
      by_cases hjl : j < l
      · apply List.mem_map.mpr
        refine ⟨j,mem_retained.mpr ⟨by omega,Or.inl hjl⟩,?_⟩
        simp [copiedIndex,hjl]
      · have hI : Interesting (absolute '' (F '' S)) j := hkeep.resolve_left hjl
        have hj' : j = l+(j-l) := by omega
        obtain ⟨i,hi,hI'⟩ := (interesting_image_iff hl F hF S hc (j-l)).mp
          (by rwa [← hj'])
        have hheight : imageHeight F i < imageHeight F x.tail.length := by
          rw [hi,imageHeight_eq F x]
          omega
        have hix : i < x.tail.length := (imageHeight_mono F).lt_iff_lt.mp hheight
        apply List.mem_map.mpr
        refine ⟨l+i,mem_retained.mpr ⟨by omega,Or.inr hI'⟩,?_⟩
        rw [copiedIndex,if_neg (by omega),show l+i-l=i by omega,hi]
        omega

/-- The exact compressed-word equality of the lifting lemma (1). -/
theorem relativeShape_isometric {l : Nat} (hl : ∀ a ∈ A, a.length = l)
    (F : AmbientShape (A := A)) (hF : F ∈ isometricMaps (A := A))
    (S : Set (RootedWord A)) (hc : PairwiseCompatible (absolute '' S))
    (x : RootedWord A) :
    relativeShape (absolute '' (F '' S)) l (F x).absolute =
      relativeShape (absolute '' S) l x.absolute := by
  rw [relativeShape_retained,relativeShape_retained,← retained_image hl F hF S hc x,
    List.map_map]
  apply List.map_congr_left
  intro i hi
  exact copiedIndex_letter hl F x (mem_retained.mp hi).1

end RootedWord
end PosetDiariesFatTrees
