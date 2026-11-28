import PosetDiariesFatTrees.InsertionDescription

/-! A comparison in the coded partial order is witnessed by a pair of
prefix distances (2,0). The intermediate-cut isometry implies that a
rooted monoid map preserves the set of prefix-distance pairs, in both
directions. This applies to arbitrary words, not merely compatible ones. -/
namespace PosetDiariesFatTrees

theorem wordDelta_le_two (u v : Word) : wordDelta u v ≤ 2 := by
  unfold wordDelta
  apply Finset.sup_le_iff.mpr
  intro i _
  have h := coord_le_two v i
  omega

theorem wordDelta_zero_iff_common (u v : Word) :
    wordDelta u v = 0 ↔
      ∀ i : Nat, i < u.length → i < v.length → coord v i ≤ coord u i := by
  constructor
  · intro h i hi hj
    have h' := wordDelta_coordinate (u := u) (v := v) hi hj
    omega
  · intro h
    apply Nat.le_antisymm
    · unfold wordDelta
      apply Finset.sup_le_iff.mpr
      intro i hi
      have hm := Finset.mem_range.mp hi
      have he := h i (lt_of_lt_of_le hm (min_le_left _ _))
        (lt_of_lt_of_le hm (min_le_right _ _))
      omega
    · exact Nat.zero_le _

theorem wordDelta_two_iff_common (u v : Word) :
    wordDelta u v = 2 ↔ ∃ i : Nat, i < u.length ∧ i < v.length ∧
      coord u i = 0 ∧ coord v i = 2 := by
  constructor
  · intro h
    by_contra! hn
    have hle : wordDelta u v ≤ 1 := by
      unfold wordDelta
      apply Finset.sup_le_iff.mpr
      intro i hi
      have hm := Finset.mem_range.mp hi
      have hu := coord_le_two u i
      have hv := coord_le_two v i
      have hc := hn i (lt_of_lt_of_le hm (min_le_left _ _))
        (lt_of_lt_of_le hm (min_le_right _ _))
      omega
    omega
  · rintro ⟨i,hi,hj,h0,h2⟩
    have h := wordDelta_coordinate (u := u) (v := v) hi hj
    have hb := wordDelta_le_two u v
    omega

def prefixDistances (u v : Word) (k : Nat) : Nat × Nat :=
  (wordDelta (u.take k) (v.take k),wordDelta (v.take k) (u.take k))

theorem wordPrec_iff_prefixDistances (u v : Word) :
    wordPrec u v ↔ ∃ k : Nat, k ≤ u.length ∧ k ≤ v.length ∧
      prefixDistances u v k = (2,0) := by
  constructor
  · rintro ⟨i,hi,hj,h0,h2,hbefore⟩
    have hu : (u.take (i+1)).length = i+1 := by simp [show i+1 ≤ u.length by omega]
    have hv : (v.take (i+1)).length = i+1 := by simp [show i+1 ≤ v.length by omega]
    refine ⟨i+1,by omega,by omega,Prod.ext ?_ ?_⟩
    · change wordDelta (u.take (i+1)) (v.take (i+1)) = 2
      apply (wordDelta_two_iff_common _ _).mpr
      refine ⟨i,by omega,by omega,?_,?_⟩
      · rw [coord_take _ (by omega : i < i+1),h0]
      · rw [coord_take _ (by omega : i < i+1),h2]
    · change wordDelta (v.take (i+1)) (u.take (i+1)) = 0
      apply (wordDelta_zero_iff_common _ _).mpr
      intro j hju hjv
      have hji : j < i+1 := by omega
      rw [coord_take _ hji,coord_take _ hji]
      by_cases h : j < i
      · exact hbefore j h
      · have he : j = i := by omega
        rw [he,h0,h2]
        omega
  · rintro ⟨k,hku,hkv,hpair⟩
    have h2 : wordDelta (u.take k) (v.take k) = 2 := congrArg Prod.fst hpair
    have h0 : wordDelta (v.take k) (u.take k) = 0 := congrArg Prod.snd hpair
    obtain ⟨i,hi,hj,hl,hr⟩ := (wordDelta_two_iff_common _ _).mp h2
    have hu : (u.take k).length = k := by simp [hku]
    have hv : (v.take k).length = k := by simp [hkv]
    have hik : i < k := by omega
    rw [coord_take _ hik] at hl hr
    refine ⟨i,by omega,by omega,hl,hr,?_⟩
    intro j hji
    have h := (wordDelta_zero_iff_common _ _).mp h0 j (by omega) (by omega)
    rw [coord_take _ (by omega : j < k),coord_take _ (by omega : j < k)] at h
    exact h

namespace RootedWord

variable {A : Set Word} [Finite A] [Nonempty A]

/-- Prefix truncations agree below the length of a common ancestor. -/
theorem cut_agrees_of_le {x y : RootedWord A} (h : x ≤ y)
    {j : Nat} (hj : j ≤ x.tail.length) : cut x j = cut y j := by
  apply RootedWord.ext
  · exact (le_iff.mp h).1
  · change x.tail.take j = y.tail.take j
    have hp := List.prefix_iff_eq_take.mp (le_iff.mp h).2
    calc
      x.tail.take j = (y.tail.take x.tail.length).take j :=
        congrArg (fun w : Word => w.take j) hp
      _ = y.tail.take j := by rw [List.take_take,Nat.min_eq_left hj]

theorem cut_pair_distances {l r j : Nat} (hl : ∀ a ∈ A, a.length = l)
    (F : AmbientShape (A := A)) (hF : F ∈ isometricMaps (A := A))
    (x y : RootedWord A) (hx : r ≤ x.tail.length) (hy : r ≤ y.tail.length)
    (hj : j ≤ imageHeight F r) (hprior : ∀ i < r, imageHeight F i < j) :
    prefixDistances (F x).absolute (F y).absolute (l+j) =
      prefixDistances x.absolute y.absolute (l+r) := by
  have hx' := cut_length x hx
  have hy' := cut_length y hy
  have hFx := imageHeight_eq F (cut x r)
  have hFy := imageHeight_eq F (cut y r)
  rw [hx'] at hFx
  rw [hy'] at hFy
  have hcx := cut_agrees_of_le (F.map_le_of_le (cut_le x r))
    (show j ≤ (F (cut x r)).tail.length by omega)
  have hcy := cut_agrees_of_le (F.map_le_of_le (cut_le y r))
    (show j ≤ (F (cut y r)).tail.length by omega)
  unfold prefixDistances
  rw [← cut_absolute hl j (F x), ← cut_absolute hl j (F y),
    ← cut_absolute hl r x, ← cut_absolute hl r y]
  rw [← hcx,← hcy]
  apply Prod.ext
  · exact image_cut_isometric hl F hF _ _ hx' hy' hj hprior
  · exact image_cut_isometric hl F hF _ _ hy' hx' hj hprior

theorem root_prefix_distances {l k : Nat} (hl : ∀ a ∈ A, a.length = l)
    (F : AmbientShape (A := A)) (x y : RootedWord A) (hk : k ≤ l) :
    prefixDistances (F x).absolute (F y).absolute k =
      prefixDistances x.absolute y.absolute k := by
  have h (z : RootedWord A) : (F z).absolute.take k = z.absolute.take k := by
    change ((F z).root.val ++ (F z).tail).take k =
      (z.root.val ++ z.tail).take k
    rw [List.take_append_of_le_length (by rw [hl (F z).root.val (F z).root.property]; exact hk),
      List.take_append_of_le_length (by rw [hl z.root.val z.root.property]; exact hk),
      shape_root F z]
  unfold prefixDistances
  rw [h x,h y]

/-- Every source prefix-distance pair occurs at a common target cut. -/
theorem source_prefixDistances {l : Nat} (hl : ∀ a ∈ A, a.length = l)
    (F : AmbientShape (A := A)) (hF : F ∈ isometricMaps (A := A))
    (x y : RootedWord A) (k : Nat) (hkx : k ≤ x.absolute.length)
    (hky : k ≤ y.absolute.length) :
    ∃ j : Nat, j ≤ (F x).absolute.length ∧ j ≤ (F y).absolute.length ∧
      prefixDistances (F x).absolute (F y).absolute j =
        prefixDistances x.absolute y.absolute k := by
  have hxl := absolute_length hl x
  have hyl := absolute_length hl y
  have hFx := absolute_length hl (F x)
  have hFy := absolute_length hl (F y)
  by_cases hk : k ≤ l
  · exact ⟨k,by omega,by omega,root_prefix_distances hl F x y hk⟩
  · let r := k-l
    have hrx : r ≤ x.tail.length := by dsimp [r]; omega
    have hry : r ≤ y.tail.length := by dsimp [r]; omega
    let j := imageHeight F r
    have hjx := (imageHeight_mono F).monotone hrx
    have hjy := (imageHeight_mono F).monotone hry
    rw [imageHeight_eq F x] at hjx
    rw [imageHeight_eq F y] at hjy
    refine ⟨l+j,by omega,by omega,?_⟩
    have he := cut_pair_distances hl F hF x y hrx hry (j := j) le_rfl
      (fun i hi => imageHeight_mono F hi)
    have hkr : l+r = k := by dsimp [r]; omega
    rwa [hkr] at he

/-- Conversely every common target cut reads a source prefix-distance
pair: take the first source level whose image is at or above the cut. -/
theorem target_prefixDistances {l : Nat} (hl : ∀ a ∈ A, a.length = l)
    (F : AmbientShape (A := A)) (hF : F ∈ isometricMaps (A := A))
    (x y : RootedWord A) (k : Nat) (hkx : k ≤ (F x).absolute.length)
    (hky : k ≤ (F y).absolute.length) :
    ∃ j : Nat, j ≤ x.absolute.length ∧ j ≤ y.absolute.length ∧
      prefixDistances (F x).absolute (F y).absolute k =
        prefixDistances x.absolute y.absolute j := by
  classical
  have hxl := absolute_length hl x
  have hyl := absolute_length hl y
  have hFx := absolute_length hl (F x)
  have hFy := absolute_length hl (F y)
  by_cases hk : k ≤ l
  · exact ⟨k,by omega,by omega,root_prefix_distances hl F x y hk⟩
  · let j := k-l
    have hjx : j ≤ imageHeight F x.tail.length := by
      rw [imageHeight_eq F x]; dsimp [j]; omega
    have hjy : j ≤ imageHeight F y.tail.length := by
      rw [imageHeight_eq F y]; dsimp [j]; omega
    have hex : ∃ r : Nat, j ≤ imageHeight F r := ⟨x.tail.length,hjx⟩
    let r := Nat.find hex
    have hr := Nat.find_spec hex
    have hrx : r ≤ x.tail.length := Nat.find_min' hex hjx
    have hry : r ≤ y.tail.length := Nat.find_min' hex hjy
    have hprior : ∀ i < r, imageHeight F i < j := by
      intro i hi
      exact Nat.lt_of_not_ge (Nat.find_min hex hi)
    refine ⟨l+r,by omega,by omega,?_⟩
    have he := cut_pair_distances hl F hF x y hrx hry hr hprior
    have hjk : l+j = k := by dsimp [j]; omega
    rwa [hjk] at he

theorem isometric_prec_iff {l : Nat} (hl : ∀ a ∈ A, a.length = l)
    (F : AmbientShape (A := A)) (hF : F ∈ isometricMaps (A := A))
    (x y : RootedWord A) :
    wordPrec (F x).absolute (F y).absolute ↔ wordPrec x.absolute y.absolute := by
  rw [wordPrec_iff_prefixDistances,wordPrec_iff_prefixDistances]
  constructor
  · rintro ⟨k,hx,hy,h⟩
    obtain ⟨j,hjx,hjy,he⟩ := target_prefixDistances hl F hF x y k hx hy
    exact ⟨j,hjx,hjy,he.symm.trans h⟩
  · rintro ⟨k,hx,hy,h⟩
    obtain ⟨j,hjx,hjy,he⟩ := source_prefixDistances hl F hF x y k hx hy
    exact ⟨j,hjx,hjy,he.trans h⟩

end RootedWord
end PosetDiariesFatTrees
