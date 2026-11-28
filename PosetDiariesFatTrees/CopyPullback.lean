import PosetDiariesFatTrees.TailAgreement

/-! Pull back an arbitrary subcopy of a copy along the unique
length-increasing shape map. This uses hereditary recompression
and hence does not assume that an arbitrary order embedding of
the leaves preserves their diary type. -/
namespace PosetDiariesFatTrees.CopySpace

open CodedPoset RootedWord RamseySpace

theorem copy_value_injective {s : Nat → Word} (X : Copy s) :
    Function.Injective X.val := fun _ _ he =>
  X.property.1.injective (congrArg List.length he)

theorem pullback_copy {s : Nat → Word} (hc : PairwiseCompatible (Set.range s))
    (Y Z Q : Copy s) (hQZ : reduction Q Z) :
    ∃ X : Copy s, reduction X Y ∧
      ∃ e : Nat → Nat, StrictMono e ∧
        (∀ i, X.val i = Y.val (e i)) ∧
        (∀ i, Q.val i = Z.val (e i)) := by
  classical
  have h (i : Nat) : ∃ j, Z.val j = Q.val i := hQZ ⟨i,rfl⟩
  let e (i : Nat) := Classical.choose (h i)
  have he (i : Nat) : Z.val (e i) = Q.val i := Classical.choose_spec (h i)
  have hemono : StrictMono e := by
    intro i j hij
    have hh := Q.property.1 hij
    change (Q.val i).length < (Q.val j).length at hh
    rw [← he i,← he j] at hh
    exact Z.property.1.lt_iff_lt.mp hh
  let x (i : Nat) := Y.val (e i)
  have hxsub : Set.range x ⊆ Set.range Y.val := by
    rintro _ ⟨i,rfl⟩
    exact ⟨e i,rfl⟩
  have hcompressed : shape (Set.range Y.val) '' Set.range x =
      shape (Set.range Z.val) '' Set.range Q.val := by
    ext w
    constructor
    · rintro ⟨u,⟨i,rfl⟩,rfl⟩
      refine ⟨Q.val i,⟨i,rfl⟩,?_⟩
      change shape (Set.range Z.val) (Q.val i) = shape (Set.range Y.val) (Y.val (e i))
      rw [← he i,Y.property.2.2 (e i),Z.property.2.2 (e i)]
    · rintro ⟨u,⟨i,rfl⟩,rfl⟩
      exact ⟨x i,⟨i,rfl⟩,by
        change shape (Set.range Y.val) (Y.val (e i)) = _
        rw [← he i,Y.property.2.2 (e i),Z.property.2.2 (e i)]⟩
  have hxshape (i : Nat) : shape (Set.range x) (x i) = s i := by
    rw [shape_subset_transfer (copy_compatible hc Y) hxsub (x i) ⟨i,rfl⟩,
      hcompressed]
    have h' := shape_subset_transfer (copy_compatible hc Z) hQZ (Q.val i) ⟨i,rfl⟩
    have he' : shape (Set.range Y.val) (x i) =
        shape (Set.range Z.val) (Q.val i) := by
      change shape (Set.range Y.val) (Y.val (e i)) = _
      rw [← he i,Y.property.2.2 (e i),Z.property.2.2 (e i)]
    rw [he',← h']
    exact Q.property.2.2 i
  let X : Copy s := ⟨x, Y.property.1.comp hemono,
    hxsub.trans Y.property.2.1,hxshape⟩
  exact ⟨X,hxsub,e,hemono,fun _ => rfl,fun i => (he i).symm⟩

/-- A map that fixes all short leaves and preserves root prefixes
also preserves the finite recorded approximation of every pullback
whose cut is the given cut. -/
theorem pullback_approx {s : Nat → Word} (Y Z Q X : Copy s)
    (e : Nat → Nat) (hX : ∀ i, X.val i = Y.val (e i))
    (hQ : ∀ i, Q.val i = Z.val (e i))
    {l n : Nat} (hcut : leafCut Q.val n = l)
    (hshort : ∀ i, (Y.val i).length < l → Z.val i = Y.val i)
    (hlong : ∀ i, l ≤ (Y.val i).length → l ≤ (Z.val i).length)
    (hroot : ∀ i, l ≤ (Y.val i).length →
      (Y.val i).take l = (Z.val i).take l) :
    leafApprox X.val n = leafApprox Q.val n := by
  have hfixed (i : Nat) (hi : i < n) : X.val i = Q.val i := by
    have hh := leaf_before_cut Q hi
    rw [hcut,hQ i] at hh
    have hy : (Y.val (e i)).length < l := by
      by_contra! h
      exact (not_lt_of_ge (hlong _ h)) hh
    rw [hX i,hQ i,hshort _ hy]
  have hlev : ∀ k ≤ l, level (Set.range X.val) k = level (Set.range Q.val) k := by
    intro k hk
    ext w
    constructor
    · rintro ⟨⟨v,⟨i,rfl⟩,hp⟩,hw⟩
      refine ⟨⟨Q.val i,⟨i,rfl⟩,?_⟩,hw⟩
      rw [hX i] at hp
      rw [hQ i]
      by_cases hi : (Y.val (e i)).length < l
      · rw [hshort _ hi]
        exact hp
      · have hh : w <+: (Y.val (e i)).take l :=
          List.prefix_of_prefix_length_le hp (List.take_prefix _ _)
            (by rw [hw,List.length_take,Nat.min_eq_left (by omega)]; exact hk)
        rw [hroot _ (by omega)] at hh
        exact hh.trans (List.take_prefix _ _)
    · rintro ⟨⟨v,⟨i,rfl⟩,hp⟩,hw⟩
      refine ⟨⟨X.val i,⟨i,rfl⟩,?_⟩,hw⟩
      rw [hQ i] at hp
      rw [hX i]
      by_cases hi : (Y.val (e i)).length < l
      · rw [hshort _ hi] at hp
        exact hp
      · have hh : w <+: (Z.val (e i)).take l :=
          List.prefix_of_prefix_length_le hp (List.take_prefix _ _)
            (by rw [hw,List.length_take,Nat.min_eq_left (hlong _ (by omega))]; exact hk)
        rw [← hroot _ (by omega)] at hh
        exact hh.trans (List.take_prefix _ _)
  exact splice_approx_eq Q X hcut (fun i hi => hfixed i hi) hlev

end PosetDiariesFatTrees.CopySpace
