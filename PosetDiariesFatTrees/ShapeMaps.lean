import PosetDiariesFatTrees.UnrootedLifting

/-! Shape maps on compatible word families. The simultaneous lift
of each family supplies the relational properties of compression.
Composition follows from hereditary recompression; no diary axiom
is used in these statements. -/
namespace PosetDiariesFatTrees

open RootedWord

theorem wordAction_length (F : AmbientShape (A := emptyRoots)) (w : Word) :
    (wordAction F w).length = imageHeight F w.length := by
  unfold wordAction
  rw [absolute_length emptyRoots_length]
  exact (Nat.zero_add _).trans (imageHeight_eq F (unrootedNode w)).symm

theorem wordAction_prefix_iff (F : AmbientShape (A := emptyRoots)) (u v : Word) :
    wordAction F u <+: wordAction F v ↔ u <+: v := by
  change (F (unrootedNode u)).absolute <+: (F (unrootedNode v)).absolute ↔
    (unrootedNode u).absolute <+: (unrootedNode v).absolute
  rw [← absolute_prefix emptyRoots_length,← absolute_prefix emptyRoots_length]
  exact ⟨shape_reflect_prefix F _ _,fun h => F.map_le_of_le h⟩

theorem wordAction_prec_iff (F : AmbientShape (A := emptyRoots))
    (hF : F ∈ isometricMaps (A := emptyRoots)) (u v : Word) :
    wordPrec (wordAction F u) (wordAction F v) ↔ wordPrec u v :=
  isometric_prec_iff emptyRoots_length F hF (unrootedNode u) (unrootedNode v)

theorem shape_prec_iff {S : Set Word} (hc : PairwiseCompatible S)
    {u v : Word} (hu : u ∈ S) (hv : v ∈ S) :
    wordPrec (shape S u) (shape S v) ↔ wordPrec u v := by
  obtain ⟨F,hF,h⟩ := exists_unrooted_lift S hc
  have he := wordAction_prec_iff F hF (shape S u) (shape S v)
  rw [h u hu,h v hv] at he
  exact he.symm

theorem shape_lex_iff {S : Set Word} (hc : PairwiseCompatible S)
    {u v : Word} (hu : u ∈ S) (hv : v ∈ S) :
    lexLT (shape S u) (shape S v) ↔ lexLT u v := by
  obtain ⟨F,hF,h⟩ := exists_unrooted_lift S hc
  have he : lexLT (wordAction F (shape S u)) (wordAction F (shape S v)) ↔
      lexLT (shape S u) (shape S v) :=
    isometric_lex_iff emptyRoots_length F hF _ _
  rw [h u hu,h v hv] at he
  exact he.symm

theorem shape_prefix_iff {S : Set Word} (hc : PairwiseCompatible S)
    {u v : Word} (hu : u ∈ S) (hv : v ∈ S) :
    shape S u <+: shape S v ↔ u <+: v := by
  obtain ⟨F,_,h⟩ := exists_unrooted_lift S hc
  have he := wordAction_prefix_iff F (shape S u) (shape S v)
  rw [h u hu,h v hv] at he
  exact he.symm

theorem shape_compatible_iff {S : Set Word} (hc : PairwiseCompatible S)
    {u v : Word} (hu : u ∈ S) (hv : v ∈ S) :
    compatible (shape S u) (shape S v) ↔ compatible u v := by
  obtain ⟨F,hF,h⟩ := exists_unrooted_lift S hc
  have he : compatible (wordAction F (shape S u)) (wordAction F (shape S v)) ↔
      compatible (shape S u) (shape S v) :=
    isometric_compatible_iff emptyRoots_length F hF _ _
  rw [h u hu,h v hv] at he
  exact he.symm

theorem shape_length_lt_iff {S : Set Word} {u v : Word}
    (hu : u ∈ S) (hv : v ∈ S) :
    (shape S u).length < (shape S v).length ↔ u.length < v.length := by
  have h := (interestingHeight_strict S 0).lt_iff_lt
    (a := (shape S u).length) (b := (shape S v).length)
  rw [compression_length_at_leaf hu,compression_length_at_leaf hv] at h
  exact h.symm

theorem shape_length_le_iff {S : Set Word} {u v : Word}
    (hu : u ∈ S) (hv : v ∈ S) :
    (shape S u).length ≤ (shape S v).length ↔ u.length ≤ v.length := by
  rw [← not_lt,← not_lt,shape_length_lt_iff hv hu]

namespace ShapePreserving

variable {S T : Set Word} {f : S → Word}

theorem injective (hf : ShapePreserving S f) : Function.Injective f := by
  intro x y h
  apply Subtype.ext
  apply compression_injOn S x.property y.property
  rw [← hf x,← hf y,h]

theorem length_lt_iff (hf : ShapePreserving S f) (x y : S) :
    (f x).length < (f y).length ↔ x.val.length < y.val.length := by
  rw [← shape_length_lt_iff (show f x ∈ Set.range f from ⟨x,rfl⟩)
    (show f y ∈ Set.range f from ⟨y,rfl⟩),hf x,hf y,
    shape_length_lt_iff x.property y.property]

theorem length_le_iff (hf : ShapePreserving S f) (x y : S) :
    (f x).length ≤ (f y).length ↔ x.val.length ≤ y.val.length := by
  rw [← not_lt,← not_lt,hf.length_lt_iff y x]

theorem prec_iff (hf : ShapePreserving S f)
    (hc : PairwiseCompatible S) (hc' : PairwiseCompatible (Set.range f)) (x y : S) :
    wordPrec (f x) (f y) ↔ wordPrec x.val y.val := by
  rw [← shape_prec_iff hc' (show f x ∈ Set.range f from ⟨x,rfl⟩)
    (show f y ∈ Set.range f from ⟨y,rfl⟩),hf x,hf y,
    shape_prec_iff hc x.property y.property]

theorem lex_iff (hf : ShapePreserving S f)
    (hc : PairwiseCompatible S) (hc' : PairwiseCompatible (Set.range f)) (x y : S) :
    lexLT (f x) (f y) ↔ lexLT x.val y.val := by
  rw [← shape_lex_iff hc' (show f x ∈ Set.range f from ⟨x,rfl⟩)
    (show f y ∈ Set.range f from ⟨y,rfl⟩),hf x,hf y,
    shape_lex_iff hc x.property y.property]

theorem prefix_iff (hf : ShapePreserving S f)
    (hc : PairwiseCompatible S) (hc' : PairwiseCompatible (Set.range f)) (x y : S) :
    f x <+: f y ↔ x.val <+: y.val := by
  rw [← shape_prefix_iff hc' (show f x ∈ Set.range f from ⟨x,rfl⟩)
    (show f y ∈ Set.range f from ⟨y,rfl⟩),hf x,hf y,
    shape_prefix_iff hc x.property y.property]

theorem compatible_iff (hf : ShapePreserving S f)
    (hc : PairwiseCompatible S) (hc' : PairwiseCompatible (Set.range f)) (x y : S) :
    compatible (f x) (f y) ↔ compatible x.val y.val := by
  rw [← shape_compatible_iff hc' (show f x ∈ Set.range f from ⟨x,rfl⟩)
    (show f y ∈ Set.range f from ⟨y,rfl⟩),hf x,hf y,
    shape_compatible_iff hc x.property y.property]

theorem shapeType_range (hf : ShapePreserving S f) :
    shapeType (Set.range f) = shapeType S := by
  ext w
  constructor
  · rintro ⟨v,⟨x,rfl⟩,rfl⟩
    exact ⟨x.val,x.property,(hf x).symm⟩
  · rintro ⟨u,hu,rfl⟩
    exact ⟨f ⟨u,hu⟩,⟨⟨u,hu⟩,rfl⟩,hf ⟨u,hu⟩⟩

theorem unique_of_range {g : S → Word}
    (hf : ShapePreserving S f) (hg : ShapePreserving S g)
    (he : Set.range f = Set.range g) : f = g := by
  funext x
  apply compression_injOn (Set.range f) (show f x ∈ Set.range f from ⟨x,rfl⟩)
    (by rw [he]; exact ⟨x,rfl⟩)
  rw [hf x,he,hg x]

/-- The range determines the unique map whenever its compressed
type is the source's compressed type. -/
theorem exists_of_shapeType_eq (he : shapeType S = shapeType T) :
    ∃ f : S → Word, ShapePreserving S f ∧ Set.range f = T := by
  classical
  have h (x : S) : ∃ y ∈ T, shape T y = shape S x.val := by
    have hm : shape S x.val ∈ shapeType S := ⟨x.val,x.property,rfl⟩
    rw [he] at hm
    exact hm
  let f (x : S) := Classical.choose (h x)
  have hf (x : S) := Classical.choose_spec (h x)
  have hr : Set.range f = T := by
    ext y
    constructor
    · rintro ⟨x,rfl⟩
      exact (hf x).1
    · intro hy
      have hm : shape T y ∈ shapeType S := by rw [he]; exact ⟨y,hy,rfl⟩
      obtain ⟨u,hu,hue⟩ := hm
      refine ⟨⟨u,hu⟩,?_⟩
      exact compression_injOn T (hf ⟨u,hu⟩).1 hy
        ((hf ⟨u,hu⟩).2.trans hue)
  refine ⟨f,?_,hr⟩
  intro x
  rw [hr]
  exact (hf x).2

/-- Shape preservation is stable under composition into a compatible
target. Recompression must be taken in the restricted ranges. -/
theorem comp {g : T → Word} (hf : ShapePreserving S f)
    (hg : ShapePreserving T g) (hsub : ∀ x, f x ∈ T)
    (hc : PairwiseCompatible T) (hc' : PairwiseCompatible (Set.range g)) :
    ShapePreserving S (fun x => g ⟨f x,hsub x⟩) := by
  let Z := Set.range f
  let V := Set.range (fun x : S => g ⟨f x,hsub x⟩)
  have hZ : Z ⊆ T := by rintro _ ⟨x,rfl⟩; exact hsub x
  have hV : V ⊆ Set.range g := by
    rintro _ ⟨x,rfl⟩
    exact ⟨⟨f x,hsub x⟩,rfl⟩
  have he : shape T '' Z = shape (Set.range g) '' V := by
    ext w
    constructor
    · rintro ⟨_,⟨x,rfl⟩,rfl⟩
      exact ⟨g ⟨f x,hsub x⟩,⟨x,rfl⟩,hg ⟨f x,hsub x⟩⟩
    · rintro ⟨_,⟨x,rfl⟩,rfl⟩
      exact ⟨f x,⟨x,rfl⟩,(hg ⟨f x,hsub x⟩).symm⟩
  intro x
  change shape V (g ⟨f x,hsub x⟩) = shape S x.val
  rw [shape_subset_transfer hc' hV (g ⟨f x,hsub x⟩) ⟨x,rfl⟩,
    ← he,hg ⟨f x,hsub x⟩,← shape_subset_transfer hc hZ (f x) ⟨x,rfl⟩]
  exact hf x

end ShapePreserving
end PosetDiariesFatTrees
