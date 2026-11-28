import PosetDiariesFatTrees.RootedReplacement
import PosetDiariesFatTrees.RestrictTrace
import PosetDiariesFatTrees.FatConeCover
import PosetDiariesFatTrees.FiniteTransfer
import PosetDiariesFatTrees.SouslinTransfer

/-! The unrooted theorem for arbitrary compatible diaries coding
the generic poset. No type-complete base, approximation system
of diary copies, or diary A.3 is used. -/
namespace PosetDiariesFatTrees.UnrootedRamsey

open RootedWord CodedPoset SuccessorTree SuccessorTree.SMTree
open scoped PosetDiariesFatTrees.CodedOrder

theorem fixed_of_diary {E : Set Word} (hc : PairwiseCompatible E) (hd : IsDiary E)
    (w : Word) (hw : w ∈ E) : shape E w = w := by
  classical
  have hi (i : Nat) (hi : i < w.length) : Interesting E i := by
    obtain ⟨k,hk,_⟩ := hd.2.2 i ⟨w,hw,hi⟩
    exact (traceStep_interesting_iff hc
      (show traceStep E i (some k) from hk)).mpr (by simp)
  unfold shape
  rw [relativeShape_retained]
  have he : retained E 0 w.length = List.range w.length := by
    unfold retained
    apply List.filter_eq_self.mpr
    intro i hm
    simp [hi i (List.mem_range.mp hm)]
  rw [he]
  apply List.ext_getElem (by simp)
  intro i h₁ h₂
  rw [List.getElem_map,List.getElem_range]
  exact letterAt_get _ _ h₂

theorem shapeType_eq_of_diary {E : Set Word} (hc : PairwiseCompatible E) (hd : IsDiary E) :
    shapeType E = E := by
  ext w
  constructor
  · rintro ⟨v,hv,rfl⟩
    rwa [fixed_of_diary hc hd v hv]
  · intro hw
    exact ⟨w,hw,fixed_of_diary hc hd w hw⟩

/-- Shape-preserving functions with a specified target. The
function space topology is pointwise convergence of word values. -/
def ShapeInto (E Y : Set Word) :=
  {f : E → Word // ShapePreserving E f ∧ ∀ x, f x ∈ Y}

def shapeTopology (E Y : Set Word) : TopologicalSpace (ShapeInto E Y) :=
  TopologicalSpace.induced (fun f : ShapeInto E Y => f.val)
    (@Pi.topologicalSpace E (fun _ => Word) (fun _ => ⊥))

theorem range_subset {E Y : Set Word} (g : ShapeInto E Y) : Set.range g.val ⊆ Y := by
  rintro _ ⟨x,rfl⟩
  exact g.property.2 x

theorem range_compatible {E Y : Set Word} (hc : PairwiseCompatible Y) (g : ShapeInto E Y) :
    PairwiseCompatible (Set.range g.val) :=
  compatible_mono_set (range_subset g) hc

theorem range_antichain {E Y : Set Word} (ha : PrefixAntichain Y) (g : ShapeInto E Y) :
    PrefixAntichain (Set.range g.val) :=
  antichain_mono_set (range_subset g) ha

theorem cone_emptyRoots (w : Word) : w ∈ coneWords emptyRoots :=
  ⟨[],by rfl,List.nil_prefix⟩

theorem emptyRoot_no_leaf (Y : Set Word) (ha : PrefixAntichain Y)
    (hY : OneType.OnePointExtensionProperty Y) : ¬ ∃ w ∈ Y, w.length = 0 := by
  rintro ⟨w,hw,hl⟩
  have he := List.length_eq_zero_iff.mp hl
  have hsingle : ∀ y : Y, y.val = w := by
    intro y
    exact (ha w hw y.val y.property (by rw [he]; exact List.nil_prefix)).symm
  let W : Set Y := {⟨w,hw⟩}
  let t : OneType W :=
    { lower := ∅, upper := ∅, lower_closed := by simp,
      upper_closed := by simp, cross := by simp }
  obtain ⟨y,hy,_⟩ := hY W (Set.finite_singleton _) t
  exact hy (Set.mem_singleton_iff.mpr (Subtype.ext (hsingle y)))

theorem unrooted_replacement (Y : Set Word)
    (hc : PairwiseCompatible Y) (ha : PrefixAntichain Y)
    (hd : IsDiary (shapeType Y)) (hY : OneType.OnePointExtensionProperty Y) :
    Nonempty (RootedReplacement emptyRoots 0 Y) := by
  obtain ⟨f,_⟩ := universal_fixing_shortLeaves Y 0 hY
  let g (x : RootedWord emptyRoots) := (f x.absolute).val
  have hg : Function.Injective g := by
    intro x y he
    exact absolute_injective emptyRoots_length (f.injective (Subtype.ext he))
  have hroot (x : RootedWord emptyRoots) : x.root.val <+: g x := by
    have he : x.root.val = [] := Set.mem_singleton_iff.mp x.root.property
    rw [he]
    exact List.nil_prefix
  have hlong (x : RootedWord emptyRoots) : 0 < (g x).length := by
    by_contra! h
    exact emptyRoot_no_leaf Y ha hY ⟨g x,(f x.absolute).property,by omega⟩
  obtain ⟨R,_⟩ := exists_replacement (B := emptyRoots) (X := Y)
    emptyRoots_length (fun _ h => h) hc ha hd
    (fun D hc hd Z hZ => compatible_subdiary hc hd hZ)
    g hg (fun x => (f x.absolute).property)
    (fun x y => embed_prec_iff f x.absolute y.absolute)
    hroot hlong (fun x _ => (f x.absolute).property)
  exact ⟨R⟩

theorem wordAction_compatible (F : AmbientShape (A := emptyRoots))
    (hF : F ∈ isometricMaps (A := emptyRoots))
    {E : Set Word} (hc : PairwiseCompatible E) :
    PairwiseCompatible (wordAction F '' E) := by
  rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩ hl
  have hl' := (isometric_lex_iff emptyRoots_length F hF
    (unrootedNode x) (unrootedNode y)).mp hl
  exact (isometric_compatible_iff emptyRoots_length F hF
    (unrootedNode x) (unrootedNode y)).mpr (hc x hx y hy hl')

theorem wordAction_antichain (F : AmbientShape (A := emptyRoots))
    {E : Set Word} (ha : PrefixAntichain E) :
    PrefixAntichain (wordAction F '' E) := by
  rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩ hp
  rw [ha x hx y hy ((wordAction_prefix_iff F x y).mp hp)]

theorem wordAction_shapeType (F : AmbientShape (A := emptyRoots))
    (hF : F ∈ isometricMaps (A := emptyRoots))
    {E : Set Word} (hc : PairwiseCompatible E) :
    shapeType (wordAction F '' E) = shapeType E := by
  ext w
  constructor
  · rintro ⟨_,⟨u,hu,rfl⟩,rfl⟩
    exact ⟨u,hu,(wordAction_image_shape F hF E (wordAction_compatible F hF hc) u).symm⟩
  · rintro ⟨u,hu,rfl⟩
    exact ⟨wordAction F u,⟨u,hu,rfl⟩,
      wordAction_image_shape F hF E (wordAction_compatible F hF hc) u⟩

noncomputable def parameter {E Y : Set Word} (hc : PairwiseCompatible E)
    (ha : PrefixAntichain E) (hd : IsDiary (shapeType E))
    (R : RootedReplacement emptyRoots 0 Y)
    (F : AmbientShape (A := emptyRoots)) (hF : F ∈ isometricMaps (A := emptyRoots)) :
    ShapeInto E Y := by
  let T := wordAction F '' E
  let f (x : E) := R.map (wordAction F x.val)
  have hT : PairwiseCompatible T := wordAction_compatible F hF hc
  have haT : PrefixAntichain T := wordAction_antichain F ha
  have hdT : IsDiary (shapeType T) := by
    rw [wordAction_shapeType F hF hc]
    exact hd
  have htrace := exists_trace_of_diary_type T hT hdT
  have hr : Set.range f = R.map '' T := by
    ext w
    constructor
    · rintro ⟨x,rfl⟩
      exact ⟨wordAction F x.val,⟨x.val,x.property,rfl⟩,rfl⟩
    · rintro ⟨_,⟨u,hu,rfl⟩,rfl⟩
      exact ⟨⟨u,hu⟩,rfl⟩
  refine ⟨f,?_,fun x => R.mem_target _ (cone_emptyRoots _)⟩
  intro x
  change shape (Set.range f) (f x) = shape E x.val
  rw [hr]
  exact (R.compression T (fun w _ => cone_emptyRoots w) hT haT htrace
    (wordAction F x.val) ⟨x.val,x.property,rfl⟩).symm.trans
      (wordAction_image_shape F hF E hT x.val)

theorem parameter_apply {E Y : Set Word} (hc : PairwiseCompatible E)
    (ha : PrefixAntichain E) (hd : IsDiary (shapeType E))
    (R : RootedReplacement emptyRoots 0 Y)
    (F : AmbientShape (A := emptyRoots)) (hF : F ∈ isometricMaps (A := emptyRoots))
    (x : E) : (parameter hc ha hd R F hF).val x = R.map (wordAction F x.val) := rfl

theorem lift_shapeInto {E Y : Set Word} (hc : PairwiseCompatible Y)
    (hfixed : ∀ x ∈ E, shape E x = x) (g : ShapeInto E Y) :
    ∃ F : AmbientShape (A := emptyRoots), F ∈ isometricMaps (A := emptyRoots) ∧
      ∀ x : E, wordAction F x.val = g.val x := by
  obtain ⟨F,hF,he⟩ := exists_unrooted_lift (Set.range g.val) (range_compatible hc g)
  refine ⟨F,hF,?_⟩
  intro x
  have hh := he (g.val x) ⟨x,rfl⟩
  rw [g.property.1 x,hfixed x.val x.property] at hh
  exact hh

/-- Pull a shape map into the range of a shape map back to its
domain. The subset compression identity is essential. -/
theorem pullback_shapeInto {E S Y : Set Word}
    (hcS : PairwiseCompatible S) (hcY : PairwiseCompatible Y)
    (h : ShapeInto S Y) (q : ShapeInto E (Set.range h.val)) :
    ∃ g : ShapeInto E S, ∀ x : E, h.val ⟨g.val x,g.property.2 x⟩ = q.val x := by
  classical
  let f (x : E) : S := Classical.choose (q.property.2 x)
  have hf (x : E) : h.val (f x) = q.val x := Classical.choose_spec (q.property.2 x)
  let g (x : E) := (f x).val
  let U := Set.range g
  have hU : U ⊆ S := by rintro _ ⟨x,rfl⟩; exact (f x).property
  have hV : Set.range q.val ⊆ Set.range h.val := range_subset q
  have he : shape S '' U = shape (Set.range h.val) '' Set.range q.val := by
    ext w
    constructor
    · rintro ⟨_,⟨x,rfl⟩,rfl⟩
      refine ⟨q.val x,⟨x,rfl⟩,?_⟩
      rw [← hf x,h.property.1 (f x)]
      rfl
    · rintro ⟨_,⟨x,rfl⟩,rfl⟩
      refine ⟨g x,⟨x,rfl⟩,?_⟩
      rw [← hf x,h.property.1 (f x)]
      rfl
  have hg : ShapePreserving E g := by
    intro x
    rw [shape_subset_transfer hcS hU (g x) ⟨x,rfl⟩,he]
    have hx : shape S (g x) = shape (Set.range h.val) (q.val x) := by
      rw [← hf x,h.property.1 (f x)]
      rfl
    rw [hx,← shape_subset_transfer (range_compatible hcY h) hV (q.val x) ⟨x,rfl⟩]
    exact q.property.1 x
  exact ⟨⟨g,hg,fun x => (f x).property⟩,hf⟩

local notation "M" => isometricSMTree emptyRoots_length

theorem parameter_cone {E S Y : Set Word}
    (hcE : PairwiseCompatible E) (haE : PrefixAntichain E)
    (hdE : IsDiary (shapeType E)) (hfixed : ∀ w ∈ E, shape E w = w)
    (hcS : PairwiseCompatible S) (haS : PrefixAntichain S) (hdS : IsDiary (shapeType S))
    (hcY : PairwiseCompatible Y) (R : RootedReplacement emptyRoots 0 Y)
    (F : MMap M) :
    let h := parameter hcS haS hdS R F.map F.mem
    ∀ q : ShapeInto E (Set.range h.val), ∃ G : MMap M,
      ∀ x, (parameter hcE haE hdE R (MMap.comp M F G).map (MMap.comp M F G).mem).val x =
        q.val x := by
  dsimp
  intro q
  let h := parameter hcS haS hdS R F.map F.mem
  obtain ⟨g,hg⟩ := pullback_shapeInto hcS hcY h q
  obtain ⟨G,hG,he⟩ := lift_shapeInto hcS hfixed g
  refine ⟨⟨G,hG⟩,?_⟩
  intro x
  rw [← hg x]
  change R.map (wordAction (F.map.comp G) x.val) = R.map (wordAction F.map (g.val x))
  apply congrArg R.map
  have hh : G (unrootedNode x.val) = unrootedNode (g.val x) := by
    apply absolute_injective emptyRoots_length
    exact he x
  change (F.map (G (unrootedNode x.val))).absolute = _
  rw [hh]

def widenTarget {E Y Z : Set Word} (h : Y ⊆ Z) (g : ShapeInto E Y) : ShapeInto E Z :=
  ⟨g.val,g.property.1,fun x => h (g.property.2 x)⟩

theorem finite_parameter_dependence {E Y : Set Word} [Finite E]
    (hc : PairwiseCompatible E) (ha : PrefixAntichain E) (hd : IsDiary (shapeType E))
    (R : RootedReplacement emptyRoots 0 Y) :
    ∃ k, ∀ F G : MMap M, (∀ x : RootedWord emptyRoots, LevelTree.lev x < k → F x = G x) →
      parameter hc ha hd R F.map F.mem = parameter hc ha hd R G.map G.mem := by
  classical
  letI := Fintype.ofFinite E
  let k := (Finset.univ : Finset E).sup (fun x => x.val.length+1)
  refine ⟨k,?_⟩
  intro F G h
  apply Subtype.ext
  funext x
  have hx : LevelTree.lev (unrootedNode x.val) < k := by
    have he := Finset.le_sup (s := (Finset.univ : Finset E))
      (f := fun x => x.val.length+1) (Finset.mem_univ x)
    change x.val.length < k
    omega
  have hh := h (unrootedNode x.val) hx
  change R.map (F (unrootedNode x.val)).absolute = R.map (G (unrootedNode x.val)).absolute
  rw [hh]

theorem finite_diary_ramsey {E S Y : Set Word} [Finite E]
    (hcE : PairwiseCompatible E) (hdE : IsDiary E)
    (hcS : PairwiseCompatible S) (hdS : IsDiary S)
    (hcY : PairwiseCompatible Y) (hdY : IsDiary (shapeType Y)) (haY : PrefixAntichain Y)
    (hY : OneType.OnePointExtensionProperty Y)
    {κ : Type*} [Fintype κ] (colour : ShapeInto E Y → κ) :
    ∃ h : ShapeInto S Y, ∀ q q' : ShapeInto E (Set.range h.val),
      colour (widenTarget (range_subset h) q) =
        colour (widenTarget (range_subset h) q') := by
  have he : IsDiary (shapeType E) := by rwa [shapeType_eq_of_diary hcE hdE]
  have hs : IsDiary (shapeType S) := by rwa [shapeType_eq_of_diary hcS hdS]
  obtain ⟨R⟩ := unrooted_replacement Y hcY haY hdY hY
  let π (F : MMap M) := parameter hcE hdE.1 he R F.map F.mem
  obtain ⟨k,hk⟩ := finite_parameter_dependence hcE hdE.1 he R
  obtain ⟨F,hF⟩ := finiteMonoidColouring M k (fun G => colour (π G))
    (fun G G' h => congrArg colour (hk G G' h))
  let h := parameter hcS hdS.1 hs R F.map F.mem
  refine ⟨h,?_⟩
  intro q q'
  obtain ⟨G,hG⟩ := parameter_cone hcE hdE.1 he (fixed_of_diary hcE hdE)
    hcS hdS.1 hs hcY R F q
  obtain ⟨G',hG'⟩ := parameter_cone hcE hdE.1 he (fixed_of_diary hcE hdE)
    hcS hdS.1 hs hcY R F q'
  have h₁ : π (MMap.comp M F G) = widenTarget (range_subset h) q :=
    Subtype.ext (funext hG)
  have h₂ : π (MMap.comp M F G') = widenTarget (range_subset h) q' :=
    Subtype.ext (funext hG')
  rw [← h₁,← h₂]
  exact hF G G'

end PosetDiariesFatTrees.UnrootedRamsey
