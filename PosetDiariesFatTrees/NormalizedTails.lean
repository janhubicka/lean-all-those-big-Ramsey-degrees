import PosetDiariesFatTrees.CopyAmalgamationAxioms

/-! Normalize a rooted tail by retaining the root and compressing
its suffix. A simultaneous lift of the normalized family, not
separate lifts of the individual words, is essential. -/
namespace PosetDiariesFatTrees.RootedWord

variable {A : Set Word} {l : Nat} [Finite A] [Nonempty A]

noncomputable def normalizedNode (T : Set (RootedWord A)) (l : Nat)
    (x : RootedWord A) : RootedWord A :=
  ⟨x.root,(relativeShape (absolute '' T) l x.absolute).drop l⟩

theorem normalized_absolute (hl : ∀ a ∈ A, a.length = l)
    (T : Set (RootedWord A)) (x : RootedWord A) :
    (normalizedNode T l x).absolute = relativeShape (absolute '' T) l x.absolute := by
  have hlen : l ≤ x.absolute.length := by rw [absolute_length hl]; omega
  have hroot := relativeShape_take_root (absolute '' T) l x.absolute hlen
  have htake : x.absolute.take l = x.root.val := by
    have h := List.prefix_iff_eq_take.mp
      (show x.root.val <+: x.absolute from List.prefix_append _ _)
    rw [hl x.root.val x.root.property] at h
    exact h.symm
  rw [htake] at hroot
  change x.root.val ++ (relativeShape (absolute '' T) l x.absolute).drop l = _
  rw [← hroot,List.take_append_drop]

theorem normalized_injOn (hl : ∀ a ∈ A, a.length = l)
    (T : Set (RootedWord A)) : Set.InjOn (normalizedNode T l) T := by
  intro x hx y hy he
  apply absolute_injective hl
  have h := congrArg (fun z : RootedWord A => z.absolute) he
  rw [normalized_absolute hl,normalized_absolute hl] at h
  have hxl : l ≤ x.absolute.length := by rw [absolute_length hl]; omega
  have hyl : l ≤ y.absolute.length := by rw [absolute_length hl]; omega
  have hroot := congrArg (fun w : Word => w.take l) h
  rw [relativeShape_take_root _ _ _ hxl,relativeShape_take_root _ _ _ hyl] at hroot
  apply compression_injOn (absolute '' T) ⟨x,hx,rfl⟩ ⟨y,hy,rfl⟩
  rw [shape_split_root _ l _ hxl,shape_split_root _ l _ hyl,hroot,h]

/-- Every compatible tail is an ambient rooted image of its own
normalized tail. The root equality and inverse map are derived
from actual prefix compression. -/
theorem lift_normalized (hl : ∀ a ∈ A, a.length = l)
    (T : Set (RootedWord A)) (hc : PairwiseCompatible (absolute '' T)) :
    ∃ G : AmbientShape (A := A), G ∈ isometricMaps (A := A) ∧
      ∀ x ∈ T, G (normalizedNode T l x) = x := by
  classical
  let S := normalizedNode T l '' T
  have hpre (z : S) : ∃ x ∈ T, normalizedNode T l x = z.val := z.property
  let g (z : S) : RootedWord A := Classical.choose (hpre z)
  have hg (z : S) : g z ∈ T ∧ normalizedNode T l (g z) = z.val :=
    Classical.choose_spec (hpre z)
  have hT : targetWords g = absolute '' T := by
    ext w
    constructor
    · rintro ⟨x,⟨z,rfl⟩,rfl⟩
      exact ⟨g z,(hg z).1,rfl⟩
    · rintro ⟨x,hx,rfl⟩
      let z : S := ⟨normalizedNode T l x,⟨x,hx,rfl⟩⟩
      have he : g z = x := normalized_injOn hl T (hg z).1 hx (hg z).2
      exact ⟨g z,⟨z,rfl⟩,congrArg absolute he⟩
  have hshape (z : S) :
      relativeShape (targetWords g) l (g z).absolute = z.val.absolute := by
    rw [hT,← normalized_absolute hl T (g z),(hg z).2]
  have hr (z : S) : (g z).root = z.val.root := by
    have he : (normalizedNode T l (g z)).root = z.val.root :=
      congrArg (fun x : RootedWord A => x.root) (hg z).2
    exact he
  obtain ⟨G,hG,hagree⟩ := lift_compressed g hl hshape hr (by rwa [hT])
  refine ⟨G,hG,?_⟩
  intro x hx
  let z : S := ⟨normalizedNode T l x,⟨x,hx,rfl⟩⟩
  exact (hagree z).trans (normalized_injOn hl T (hg z).1 hx (hg z).2)

theorem normalized_image_eq (hl : ∀ a ∈ A, a.length = l)
    (T : Set (RootedWord A)) (G : AmbientShape (A := A))
    (hG : ∀ x ∈ T, G (normalizedNode T l x) = x) :
    G '' (normalizedNode T l '' T) = T := by
  ext x
  constructor
  · rintro ⟨z,⟨y,hy,rfl⟩,rfl⟩
    rwa [hG y hy]
  · intro hx
    exact ⟨normalizedNode T l x,⟨x,hx,rfl⟩,hG x hx⟩

theorem compatible_of_ambient_image (hl : ∀ a ∈ A, a.length = l)
    (G : AmbientShape (A := A)) (hG : G ∈ isometricMaps (A := A))
    (T : Set (RootedWord A)) (hc : PairwiseCompatible (absolute '' (G '' T))) :
    PairwiseCompatible (absolute '' T) := by
  rintro u ⟨x,hx,rfl⟩ v ⟨y,hy,rfl⟩ hlex
  have hlex' := (isometric_lex_iff hl G hG x y).mpr hlex
  exact (isometric_compatible_iff hl G hG x y).mp
    (hc _ ⟨G x,⟨x,hx,rfl⟩,rfl⟩ _ ⟨G y,⟨y,hy,rfl⟩,rfl⟩ hlex')

theorem antichain_of_ambient_image (hl : ∀ a ∈ A, a.length = l)
    (G : AmbientShape (A := A)) (T : Set (RootedWord A))
    (ha : PrefixAntichain (absolute '' (G '' T))) :
    PrefixAntichain (absolute '' T) := by
  rintro u ⟨x,hx,rfl⟩ v ⟨y,hy,rfl⟩ hpre
  have he := ha _ ⟨G x,⟨x,hx,rfl⟩,rfl⟩ _ ⟨G y,⟨y,hy,rfl⟩,rfl⟩
    ((absolute_prefix hl _ _).mp (G.map_le_of_le ((absolute_prefix hl _ _).mpr hpre)))
  exact congrArg absolute (G.injective (absolute_injective hl he))

theorem ambient_image_antichain (hl : ∀ a ∈ A, a.length = l)
    (G : AmbientShape (A := A)) (T : Set (RootedWord A))
    (ha : PrefixAntichain (absolute '' T)) :
    PrefixAntichain (absolute '' (G '' T)) := by
  rintro u ⟨_,⟨x,hx,rfl⟩,rfl⟩ v ⟨_,⟨y,hy,rfl⟩,rfl⟩ hpre
  have hp := shape_reflect_prefix G x y ((absolute_prefix hl _ _).mpr hpre)
  have he := ha _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩ ((absolute_prefix hl _ _).mp hp)
  rw [absolute_injective hl he]

theorem normalized_fixed (hl : ∀ a ∈ A, a.length = l)
    (T : Set (RootedWord A)) (hc : PairwiseCompatible (absolute '' T)) :
    let S := normalizedNode T l '' T
    PairwiseCompatible (absolute '' S) ∧
      ∀ x ∈ S, relativeShape (absolute '' S) l x.absolute = x.absolute := by
  dsimp
  obtain ⟨G,hG,hagree⟩ := lift_normalized hl T hc
  have he := normalized_image_eq hl T G hagree
  have hc' : PairwiseCompatible (absolute '' (normalizedNode T l '' T)) :=
    compatible_of_ambient_image hl G hG _ (by rwa [he])
  refine ⟨hc',?_⟩
  rintro x ⟨y,hy,rfl⟩
  have h := relativeShape_isometric hl G hG _ hc' (normalizedNode T l y)
  rw [he,hagree y hy] at h
  rw [normalized_absolute hl]
  rw [normalized_absolute hl] at h
  exact h.symm

end PosetDiariesFatTrees.RootedWord
