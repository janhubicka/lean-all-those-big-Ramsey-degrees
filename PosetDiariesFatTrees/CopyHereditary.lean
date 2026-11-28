import PosetDiariesFatTrees.ShapeMaps
import PosetDiariesFatTrees.CopyApproximations

/-! Hereditary type-completeness, expressed first as uniqueness of
the prefix representing a comparison signature. The proof transfers
equality of prefixes directly, not just the number of prefixes. -/
namespace PosetDiariesFatTrees.CopySpace

open RootedWord

theorem copy_shapeType {s : Nat → Word} (X : Copy s) :
    shapeType (Set.range X.val) = Set.range s := by
  ext w
  constructor
  · rintro ⟨_,⟨i,rfl⟩,rfl⟩
    exact ⟨i,(X.property.2.2 i).symm⟩
  · rintro ⟨i,rfl⟩
    exact ⟨X.val i,⟨i,rfl⟩,X.property.2.2 i⟩

/-- The enumerated representation is equivalent to the set of leaves
with the prescribed compressed type, not a restricted subspace. -/
theorem exists_copy_of_shapeType {s : Nat → Word}
    (hs : StrictMono (fun i => (s i).length))
    (Y : Set Word) (hY : Y ⊆ Set.range s)
    (he : shapeType Y = Set.range s) :
    ∃ X : Copy s, Set.range X.val = Y := by
  classical
  have h (i : Nat) : ∃ w ∈ Y, shape Y w = s i := by
    have hm : s i ∈ shapeType Y := by rw [he]; exact ⟨i,rfl⟩
    exact hm
  let y (i : Nat) := Classical.choose (h i)
  have hy (i : Nat) : y i ∈ Y ∧ shape Y (y i) = s i :=
    Classical.choose_spec (h i)
  have hr : Set.range y = Y := by
    ext w
    constructor
    · rintro ⟨i,rfl⟩
      exact (hy i).1
    · intro hw
      have hm : shape Y w ∈ Set.range s := by
        rw [← he]
        exact ⟨w,hw,rfl⟩
      obtain ⟨i,hi⟩ := hm
      exact ⟨i,compression_injOn Y (hy i).1 hw ((hy i).2.trans hi)⟩
  have hmono : StrictMono (fun i => (y i).length) := by
    intro i j hij
    apply (shape_length_lt_iff (hy i).1 (hy j).1).mp
    rw [(hy i).2,(hy j).2]
    exact hs hij
  have hsub : Set.range y ⊆ Set.range s := hr.symm ▸ hY
  have hshape (i : Nat) : shape (Set.range y) (y i) = s i := by
    rw [hr]
    exact (hy i).2
  exact ⟨⟨y,hmono,hsub,hshape⟩,hr⟩

theorem copy_range_injective {s : Nat → Word} :
    Function.Injective (fun X : Copy s => Set.range X.val) := by
  intro X Y h
  change Set.range X.val = Set.range Y.val at h
  apply Subtype.ext
  funext i
  apply compression_injOn (Set.range X.val) (show X.val i ∈ Set.range X.val from ⟨i,rfl⟩)
    (by rw [h]; exact ⟨i,rfl⟩)
  rw [X.property.2.2 i,h,Y.property.2.2 i]

theorem copy_compatible {s : Nat → Word} (hc : PairwiseCompatible (Set.range s))
    (X : Copy s) : PairwiseCompatible (Set.range X.val) :=
  fun u hu v hv h => hc u (X.property.2.1 hu) v (X.property.2.1 hv) h

theorem copy_preservesPrec {s : Nat → Word} (hc : PairwiseCompatible (Set.range s))
    (X : Copy s) : PreservesLeafPrec s X.val := by
  intro i j
  have h := shape_prec_iff (copy_compatible hc X)
    (show X.val i ∈ Set.range X.val from ⟨i,rfl⟩)
    (show X.val j ∈ Set.range X.val from ⟨j,rfl⟩)
  rw [X.property.2.2 i,X.property.2.2 j] at h
  exact h

theorem copy_exists_ambient {s : Nat → Word}
    (hc : PairwiseCompatible (Set.range s)) (X : Copy s) :
    ∃ F : AmbientShape (A := emptyRoots), F ∈ isometricMaps (A := emptyRoots) ∧
      ∀ i, wordAction F (s i) = X.val i := by
  obtain ⟨F,hF,h⟩ := exists_unrooted_lift (Set.range X.val) (copy_compatible hc X)
  refine ⟨F,hF,?_⟩
  intro i
  rw [← X.property.2.2 i]
  exact h (X.val i) ⟨i,rfl⟩

theorem completeCut_of_tail_prefix {y : Nat → Word} {n c : Nat}
    (h₁ : ∀ i < n, (y i).length < c)
    (h₂ : ∀ i, n ≤ i → c ≤ (y i).length)
    (h : ∀ i j, n ≤ i → n ≤ j →
      leafSignature y n (y i) = leafSignature y n (y j) →
        (y i).take c = (y j).take c) :
    CompleteCut y n c := by
  refine ⟨h₁,h₂,?_⟩
  intro p q he
  obtain ⟨⟨w,⟨i,rfl⟩,hp⟩,hpl⟩ := p.property
  obtain ⟨⟨w,⟨j,rfl⟩,hq⟩,hql⟩ := q.property
  have hi : n ≤ i := by
    by_contra! hi
    have hh := h₁ i hi
    have hl := hp.length_le
    omega
  have hj : n ≤ j := by
    by_contra! hj
    have hh := h₁ j hj
    have hl := hq.length_le
    omega
  have hpt : p.val = (y i).take c := by
    have hh := List.prefix_iff_eq_take.mp hp
    rw [hpl] at hh
    exact hh
  have hqt : q.val = (y j).take c := by
    have hh := List.prefix_iff_eq_take.mp hq
    rw [hql] at hh
    exact hh
  have hshort (k : Nat) (hk : k < n) : (y k).length ≤ c := (h₁ k hk).le
  have hs := leafSignature_take y (y i) hshort (h₂ i hi)
  have ht := leafSignature_take y (y j) hshort (h₂ j hj)
  change leafSignature y n p.val = leafSignature y n q.val at he
  rw [hpt,hqt,hs,ht] at he
  apply Subtype.ext
  exact hpt.trans ((h i j hi hj he).trans hqt.symm)

/-- Equality of source prefixes at the first level after a leaf
implies equality of target prefixes at the first level after its
image. The cut need not itself be a copied level. -/
theorem wordAction_equal_after_leaf (F : AmbientShape (A := emptyRoots))
    (u v w : Word) (h : u.take (w.length+1) = v.take (w.length+1))
    (hu : w.length+1 ≤ u.length) (hv : w.length+1 ≤ v.length) :
    (wordAction F u).take ((wordAction F w).length+1) =
      (wordAction F v).take ((wordAction F w).length+1) := by
  let p := u.take (w.length+1)
  have hp : p <+: u := List.take_prefix _ _
  have hq : p <+: v := by
    change u.take (w.length+1) <+: v
    rw [h]
    exact List.take_prefix _ _
  have hpl : p.length = w.length+1 := by simp [p,hu]
  have hle : (wordAction F w).length+1 ≤ (wordAction F p).length := by
    rw [wordAction_length,wordAction_length,hpl]
    exact Nat.succ_le_of_lt (imageHeight_mono F (Nat.lt_succ_self _))
  have hpu := (wordAction_prefix_iff F p u).mpr hp
  have hpv := (wordAction_prefix_iff F p v).mpr hq
  have hu' := List.prefix_iff_eq_take.mp hpu
  have hv' := List.prefix_iff_eq_take.mp hpv
  have he := hu'.symm.trans hv'
  have hh := congrArg (fun z : Word => z.take ((wordAction F w).length+1)) he
  simpa only [List.take_take,Nat.min_eq_left hle] using hh

theorem completeCut_copy {s : Nat → Word}
    (hs : StrictMono (fun i => (s i).length))
    (hc : PairwiseCompatible (Set.range s))
    (hbase : ∀ n, n ≠ 0 → CompleteCut s n (leafCut s n))
    (X : Copy s) (n : Nat) (hn : n ≠ 0) :
    CompleteCut X.val n (leafCut X.val n) := by
  obtain ⟨F,hF,hFX⟩ := copy_exists_ambient hc X
  obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
  have hprec := copy_preservesPrec hc X
  have h₁ (i : Nat) (hi : i < m+1) : (X.val i).length < leafCut X.val (m+1) := by
    rw [leafCut_succ]
    exact Nat.lt_succ_of_le (X.property.1.monotone (by omega : i ≤ m))
  have h₂ (i : Nat) (hi : m+1 ≤ i) : leafCut X.val (m+1) ≤ (X.val i).length := by
    rw [leafCut_succ]
    exact Nat.succ_le_of_lt (X.property.1 (by omega : m < i))
  apply completeCut_of_tail_prefix h₁ h₂
  intro i j hi hj he
  have hsig : leafSignature s (m+1) (s i) = leafSignature s (m+1) (s j) :=
    (leafSignature_transport hprec (m+1) i).trans
      (he.trans (leafSignature_transport hprec (m+1) j).symm)
  have hcut := hbase (m+1) (by omega)
  have hpre := prefix_of_type hcut hi hj hsig
  have hsi := hcut.2.1 i hi
  have hsj := hcut.2.1 j hj
  rw [leafCut_succ] at hpre hsi hsj
  have hh := wordAction_equal_after_leaf F (s i) (s j) (s m) hpre hsi hsj
  rw [hFX i,hFX j,hFX m] at hh
  simpa only [leafCut_succ] using hh

/-- Type-complete levels are not leaf levels. The strict source gap
between successive leaves persists under the increasing level map. -/
theorem copy_leaf_gap {s : Nat → Word}
    (hc : PairwiseCompatible (Set.range s))
    (hgap : ∀ i, (s i).length+1 < (s (i+1)).length)
    (X : Copy s) (i : Nat) :
    (X.val i).length+1 < (X.val (i+1)).length := by
  obtain ⟨F,_,hFX⟩ := copy_exists_ambient hc X
  rw [← hFX i,← hFX (i+1),wordAction_length,wordAction_length]
  have h₁ := imageHeight_mono F (show (s i).length < (s i).length+1 by omega)
  have h₂ := imageHeight_mono F (hgap i)
  omega

theorem no_leaf_at_completeCut {s : Nat → Word}
    (hc : PairwiseCompatible (Set.range s))
    (hgap : ∀ i, (s i).length+1 < (s (i+1)).length)
    (X : Copy s) (i : Nat) :
    ¬ ∃ w ∈ Set.range X.val, w.length = leafCut X.val (i+1) := by
  rintro ⟨_,⟨j,rfl⟩,hj⟩
  rw [leafCut_succ] at hj
  by_cases hji : j ≤ i
  · have hh := X.property.1.monotone hji
    change (X.val j).length ≤ (X.val i).length at hh
    omega
  · have hh := X.property.1.monotone (show i+1 ≤ j by omega)
    change (X.val (i+1)).length ≤ (X.val j).length at hh
    have hg := copy_leaf_gap hc hgap X i
    omega

/-- Every prefix represents a signature realized by a tail leaf,
and every tail signature is represented by a prefix. Together
with CompleteCut this is the literal bijection onto realized types. -/
theorem signature_image_eq_tail {y : Nat → Word} {n c : Nat}
    (h : CompleteCut y n c) :
    Set.range (fun p : CutPrefixes y c => leafSignature y n p.val) =
      {t | ∃ i, n ≤ i ∧ leafSignature y n (y i) = t} := by
  ext t
  constructor
  · rintro ⟨p,rfl⟩
    obtain ⟨⟨w,⟨i,rfl⟩,hp⟩,hlen⟩ := p.property
    have hi : n ≤ i := by
      by_contra! h'
      have hh := h.1 i h'
      have hl := hp.length_le
      omega
    have htake := List.prefix_iff_eq_take.mp hp
    rw [hlen] at htake
    refine ⟨i,hi,?_⟩
    change leafSignature y n (y i) = leafSignature y n p.val
    rw [htake]
    exact (leafSignature_take y (y i)
      (fun j hj => (h.1 j hj).le) (h.2.1 i hi)).symm
  · rintro ⟨i,hi,rfl⟩
    have hci := h.2.1 i hi
    let p : CutPrefixes y c :=
      ⟨(y i).take c,⟨⟨y i,⟨i,rfl⟩,List.take_prefix _ _⟩,by simp [hci]⟩⟩
    exact ⟨p,leafSignature_take y (y i)
      (fun j hj => (h.1 j hj).le) hci⟩


theorem completeCut_zero (y : Nat → Word) : CompleteCut y 0 0 := by
  refine ⟨fun i hi => by omega,fun _ _ => Nat.zero_le _,?_⟩
  intro p q _
  apply Subtype.ext
  exact (List.length_eq_zero_iff.mp p.property.2).trans
    (List.length_eq_zero_iff.mp q.property.2).symm

theorem copy_root_no_leaf {s : Nat → Word}
    (hc : PairwiseCompatible (Set.range s)) (hroot : 0 < (s 0).length)
    (X : Copy s) : ¬ ∃ w ∈ Set.range X.val, w.length = 0 := by
  obtain ⟨F,_,hF⟩ := copy_exists_ambient hc X
  rintro ⟨w,⟨i,rfl⟩,he⟩
  have h := X.property.1.monotone (Nat.zero_le i)
  change (X.val 0).length ≤ (X.val i).length at h
  have hl : (s 0).length ≤ (X.val 0).length := by
    rw [← hF 0,wordAction_length]
    exact imageHeight_ge F _
  omega

/-- The realized signatures over the first n leaves are literally
the same in the source and in the copy. -/
theorem tail_signature_eq {s : Nat → Word}
    (hc : PairwiseCompatible (Set.range s)) (X : Copy s) (n : Nat) :
    {t | ∃ i, n ≤ i ∧ leafSignature s n (s i) = t} =
      {t | ∃ i, n ≤ i ∧ leafSignature X.val n (X.val i) = t} := by
  ext t
  constructor
  · rintro ⟨i,hi,he⟩
    exact ⟨i,hi,(leafSignature_transport (copy_preservesPrec hc X) n i).symm.trans he⟩
  · rintro ⟨i,hi,he⟩
    exact ⟨i,hi,(leafSignature_transport (copy_preservesPrec hc X) n i).trans he⟩

/-- The signature map is a bijection onto the same set in the base
and the copy. This gives the required equality of level cardinalities,
without making a choice of representatives of abstract types. -/
theorem completeCut_card {s : Nat → Word}
    (hs : StrictMono (fun i => (s i).length))
    (hc : PairwiseCompatible (Set.range s))
    (hbase : ∀ n, n ≠ 0 → CompleteCut s n (leafCut s n))
    (X : Copy s) (n : Nat) (hn : n ≠ 0) :
    (level (Set.range X.val) (leafCut X.val n)).ncard =
      (level (Set.range s) (leafCut s n)).ncard := by
  classical
  let f (p : CutPrefixes s (leafCut s n)) := leafSignature s n p.val
  let g (p : CutPrefixes X.val (leafCut X.val n)) := leafSignature X.val n p.val
  have hf : Function.Injective f := (hbase n hn).2.2
  have hg : Function.Injective g := (completeCut_copy hs hc hbase X n hn).2.2
  have he : Set.range f = Set.range g := by
    change Set.range (fun p : CutPrefixes s (leafCut s n) => leafSignature s n p.val) =
      Set.range (fun p : CutPrefixes X.val (leafCut X.val n) => leafSignature X.val n p.val)
    rw [signature_image_eq_tail (hbase n hn),
      signature_image_eq_tail (completeCut_copy hs hc hbase X n hn)]
    exact tail_signature_eq hc X n
  let e₀ : Set.range g ≃ Set.range f :=
    { toFun := fun x => ⟨x.val,by rw [he]; exact x.property⟩
      invFun := fun x => ⟨x.val,by rw [← he]; exact x.property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  let e : CutPrefixes X.val (leafCut X.val n) ≃ CutPrefixes s (leafCut s n) :=
    (Equiv.ofInjective g hg).trans (e₀.trans (Equiv.ofInjective f hf).symm)
  exact Set.ncard_congr' e

end PosetDiariesFatTrees.CopySpace
