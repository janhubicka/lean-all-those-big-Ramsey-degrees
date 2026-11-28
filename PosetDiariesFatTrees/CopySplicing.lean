import PosetDiariesFatTrees.RootedReplacement
import PosetDiariesFatTrees.CopyClosed

/-! Concrete copy-space splicing and stem recovery. The replacement
map works for every source family satisfying the literal trace
condition, including tails of copies not contained in the target. -/
namespace PosetDiariesFatTrees.CopySpace

open CodedPoset RootedWord RamseySpace
open scoped PosetDiariesFatTrees.CodedOrder

def spliceMap (l : Nat) (f : Word → Word) (w : Word) : Word :=
  if w.length < l then w else f w

theorem spliceMap_image (S : Set Word) (l : Nat) (f : Word → Word) :
    spliceMap l f '' S = belowCut S l ∪ f '' aboveCut S l := by
  ext w
  constructor
  · rintro ⟨u,hu,rfl⟩
    by_cases h : u.length < l
    · exact Or.inl (by simpa [spliceMap,h] using (show u ∈ belowCut S l from ⟨hu,h⟩))
    · exact Or.inr ⟨u,⟨hu,by omega⟩,by simp [spliceMap,h]⟩
  · rintro (⟨hw,hl⟩ | ⟨u,⟨hu,hl⟩,rfl⟩)
    · exact ⟨w,hw,by simp [spliceMap,hl]⟩
    · exact ⟨u,hu,by simp [spliceMap,not_lt_of_ge hl]⟩

theorem range_splice (y : Nat → Word) (l : Nat) (f : Word → Word) :
    Set.range (fun i => spliceMap l f (y i)) =
      belowCut (Set.range y) l ∪ f '' aboveCut (Set.range y) l := by
  rw [← spliceMap_image]
  ext w
  constructor
  · rintro ⟨i,rfl⟩
    exact ⟨y i,⟨i,rfl⟩,rfl⟩
  · rintro ⟨v,⟨i,rfl⟩,rfl⟩
    exact ⟨i,rfl⟩

theorem aboveCut_cones (S : Set Word) (l : Nat) :
    aboveCut S l ⊆ coneWords (level S l) := by
  intro w hw
  exact ⟨w.take l,prefix_level_of_leaf hw.1 hw.2,List.take_prefix _ _⟩

theorem aboveCut_trace {S : Set Word} (l : Nat)
    (hc : PairwiseCompatible S) (hD : IsDiary (shapeType S))
    (hsub : ∀ D : Set Word, PairwiseCompatible D → IsDiary D → ∀ E : Set Word, E ⊆ D → IsDiary (shapeType E)) :
    ∃ e : Nat → Option DiaryEvent, ∀ n, traceStep (aboveCut S l) n (e n) :=
  exists_trace_of_subset_diary_type hsub hc hD (fun _ hw => hw.1)

/-- The actual copy obtained by the prescribed splice. In addition
to pointwise preservation of the shape, record exact equality of all
prefix levels through the cut. -/
theorem splice_copy {s : Nat → Word} (hs : StrictMono (fun i => (s i).length))
    (hc : PairwiseCompatible (Set.range s)) (ha : PrefixAntichain (Set.range s))
    (hD : IsDiary (Set.range s))
    (hsub : ∀ D : Set Word, PairwiseCompatible D → IsDiary D → ∀ E : Set Word, E ⊆ D → IsDiary (shapeType E))
    {A : Set Word} {l : Nat} (X Y : Copy s)
    (R : RootedReplacement A l (Set.range Y.val))
    (hstem : belowCut (Set.range X.val) l ⊆ Set.range Y.val)
    (hcones : aboveCut (Set.range X.val) l ⊆ coneWords A) :
    ∃ Z : Copy s, reduction Z Y ∧
      (∀ i, Z.val i = spliceMap l R.map (X.val i)) ∧
      ∀ k ≤ l, level (Set.range Z.val) k = level (Set.range X.val) k := by
  let S := Set.range X.val
  let W := belowCut S l
  let T := aboveCut S l
  let U := R.map '' T
  let z (i : Nat) := spliceMap l R.map (X.val i)
  have hS : W ∪ T = S := cut_partition S l
  have hz : Set.range z = W ∪ U := range_splice X.val l R.map
  have hW : ∀ w ∈ W, w.length < l := fun _ hw => hw.2
  have hT : ∀ w ∈ T, l ≤ w.length := fun _ hw => hw.2
  have hU : ∀ w ∈ U, l ≤ w.length := by
    rintro w ⟨v,hv,rfl⟩
    exact (R.long v (hcones hv)).le
  have hroot : level T l = level U l :=
    (image_roots_eq R.map hT (fun w hw => (R.long w (hcones hw)).le)
      (fun w hw => R.root w (hcones hw))).symm
  have hshape := splice_shape hW hT hU hroot
  have hcS : PairwiseCompatible S := copy_compatible hc X
  have hcT : PairwiseCompatible T := fun u hu v hv h => hcS u hu.1 v hv.1 h
  have haT : PrefixAntichain T := fun u hu v hv h =>
    ha u (X.property.2.1 hu.1) v (X.property.2.1 hv.1) h
  have hD' : IsDiary (shapeType S) := by rw [copy_shapeType X]; exact hD
  have htrace := aboveCut_trace l hcS hD' hsub
  have hcomp := R.compression T hcones hcT haT htrace
  have hshape' (i : Nat) : shape (Set.range z) (z i) = s i := by
    have hx : X.val i ∈ S := ⟨i,rfl⟩
    have he := X.property.2.2 i
    change shape S (X.val i) = s i at he
    rw [← hS] at he
    rw [hz]
    by_cases hi : (X.val i).length < l
    · have hw : X.val i ∈ W := ⟨hx,hi⟩
      have hh := hshape.1 _ hw
      change shape (W ∪ U) (spliceMap l R.map (X.val i)) = s i
      rw [spliceMap,if_pos hi,← hh]
      exact he
    · have ht : X.val i ∈ T := ⟨hx,by omega⟩
      have hu : R.map (X.val i) ∈ U := ⟨X.val i,ht,rfl⟩
      have hh := hshape.2 _ ht _ hu (R.root _ (hcones ht)).symm (hcomp _ ht)
      change shape (W ∪ U) (spliceMap l R.map (X.val i)) = s i
      rw [spliceMap,if_neg hi,← hh]
      exact he
  have hsubY : Set.range z ⊆ Set.range Y.val := by
    rw [hz]
    rintro w (hw | ⟨u,hu,rfl⟩)
    · exact hstem hw
    · exact R.mem_target u (hcones hu)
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

theorem splice_approx_eq {s : Nat → Word} (X Z : Copy s) {n l : Nat}
    (hl : leafCut X.val n = l)
    (hvalues : ∀ i < n, Z.val i = X.val i)
    (hlevels : ∀ k ≤ l, level (Set.range Z.val) k = level (Set.range X.val) k) :
    leafApprox Z.val n = leafApprox X.val n := by
  cases n with
  | zero => simp [leafApprox]
  | succ n =>
    have hcut : leafCut Z.val (n+1) = l := by
      rw [leafCut_succ,hvalues n (Nat.lt_succ_self _),← leafCut_succ,hl]
    apply Prod.ext
    · rw [leafApprox_fst,leafApprox_fst]
      exact firstLeaves_eq_of_values hvalues
    · rw [leafApprox_snd _ (by omega),leafApprox_snd _ (by omega),hl,hcut]
      ext w
      constructor
      · rintro ⟨hw,hw'⟩
        have hm : w ∈ level (Set.range Z.val) w.length := ⟨hw,rfl⟩
        rw [hlevels _ hw'] at hm
        exact ⟨hm.1,hw'⟩
      · rintro ⟨hw,hw'⟩
        have hm : w ∈ level (Set.range X.val) w.length := ⟨hw,rfl⟩
        rw [← hlevels _ hw'] at hm
        exact ⟨hm.1,hw'⟩

theorem leaf_before_cut {s : Nat → Word} (X : Copy s) {i n : Nat} (hi : i < n) :
    (X.val i).length < leafCut X.val n := by
  cases n with
  | zero => omega
  | succ n =>
    rw [leafCut_succ]
    exact Nat.lt_succ_of_le (X.property.1.monotone (by omega : i ≤ n))

theorem splice_approx {s : Nat → Word} (X Z : Copy s) {n : Nat} {f : Word → Word}
    (hvalues : ∀ i, Z.val i = spliceMap (leafCut X.val n) f (X.val i))
    (hlevels : ∀ k ≤ leafCut X.val n,
      level (Set.range Z.val) k = level (Set.range X.val) k) :
    leafApprox Z.val n = leafApprox X.val n := by
  apply splice_approx_eq X Z rfl _ hlevels
  intro i hi
  rw [hvalues i,spliceMap,if_pos (leaf_before_cut X hi)]

/-- The recorded pair below a larger approximation supplies exactly
the short leaves and the root inclusion needed to splice. -/
theorem stem_cones_of_leFin {s : Nat → Word} (X₀ X Y : Copy s) {n d : Nat}
    (h : leFin X₀ ((Sys X₀).finiteApprox n X) ((Sys X₀).finiteApprox d Y))
    (hl : leafCut X.val n = leafCut Y.val d) :
    belowCut (Set.range X.val) (leafCut Y.val d) ⊆ Set.range Y.val ∧
      aboveCut (Set.range X.val) (leafCut Y.val d) ⊆
        coneWords (level (Set.range Y.val) (leafCut Y.val d)) := by
  cases n with
  | zero =>
    have hd : leafCut Y.val d = 0 := by simpa [leafCut] using hl.symm
    have hY0 : ([] : Word) ∈ level (Set.range Y.val) 0 := by
      exact ⟨⟨Y.val 0,⟨0,rfl⟩,List.nil_prefix _⟩,rfl⟩
    rw [hd]
    constructor
    · intro w hw
      exact False.elim (Nat.not_lt_zero _ hw.2)
    · intro w hw
      exact ⟨[],hY0,List.nil_prefix _⟩
  | succ n =>
    have hd : d ≠ 0 := by
      intro he
      subst d
      rw [leafCut_succ] at hl
      simp [leafCut] at hl
    have hleaf : (leafApprox X.val (n+1)).1 ⊆ (leafApprox Y.val d).1 := h.1
    have hpref : (leafApprox X.val (n+1)).2 ⊆ (leafApprox Y.val d).2 := h.2
    rw [leafApprox_fst,leafApprox_fst] at hleaf
    rw [leafApprox_snd _ (by omega),leafApprox_snd _ hd] at hpref
    refine ⟨?_,?_⟩
    · intro w hw
      have hx : w ∈ firstLeaves X.val (n+1) :=
        (firstLeaves_iff X.property.1 (by omega) w).mpr ⟨hw.1,hl.symm ▸ hw.2⟩
      obtain ⟨i,hi,he⟩ := hleaf hx
      exact ⟨i,he⟩
    · intro w hw
      let a := w.take (leafCut Y.val d)
      have ha : a ∈ level (Set.range X.val) (leafCut Y.val d) :=
        prefix_level_of_leaf hw.1 hw.2
      have hm := hpref (show a ∈ {v | v ∈ prefixClosure (Set.range X.val) ∧
        v.length ≤ leafCut X.val (n+1)} from ⟨ha.1,by rw [ha.2,hl]⟩)
      exact ⟨a,⟨hm.1,ha.2⟩,List.take_prefix _ _⟩

end PosetDiariesFatTrees.CopySpace
