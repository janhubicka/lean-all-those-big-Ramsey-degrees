import PosetDiariesFatTrees.CopyPullback

/-! Every compatible tail has a normalized rooted representative.
Apply an arbitrary monoid map to that representative, then the
synchronised replacement. The intermediate family is not assumed
to lie in the target diary. Its trace follows by recompression. -/
namespace PosetDiariesFatTrees.CopySpace

open CodedPoset RootedWord

variable {A : Set Word} {l : Nat} [Finite A] [Nonempty A]

noncomputable def tailNodes (T : Set Word) : Set (RootedWord A) :=
  {x | x.absolute ∈ T}

noncomputable def normNode (hl : ∀ a ∈ A, a.length = l)
    (T : Set Word) (w : Word) : RootedWord A := by
  classical
  exact if h : w ∈ coneWords A then
    normalizedNode (tailNodes T) l ((rootedConeEquiv hl).symm ⟨w,h⟩)
  else ⟨Classical.choice (inferInstance : Nonempty A),[]⟩

theorem normNode_absolute (hl : ∀ a ∈ A, a.length = l)
    (T : Set Word) (hT : T ⊆ coneWords A) {w : Word} (hw : w ∈ T) :
    (normNode hl T w).absolute = relativeShape T l w := by
  classical
  unfold normNode
  rw [dif_pos (hT hw),normalized_absolute hl,absolute_preimage_eq hT]
  have he := congrArg (fun z : RootCone A => z.val)
    ((rootedConeEquiv hl).apply_symm_apply (⟨w,hT hw⟩ : RootCone A))
  exact congrArg (relativeShape T l) he

theorem normNode_on_absolute (hl : ∀ a ∈ A, a.length = l)
    (T : Set Word) (x : RootedWord A) :
    normNode hl T x.absolute = normalizedNode (tailNodes T) l x := by
  classical
  unfold normNode
  rw [dif_pos (show x.absolute ∈ coneWords A from x.absolute_mem)]
  have h : rootedConeEquiv hl x = ⟨x.absolute,x.absolute_mem⟩ := rfl
  rw [← h,Equiv.symm_apply_apply]

theorem normNode_lift (hl : ∀ a ∈ A, a.length = l)
    (T : Set Word) (hT : T ⊆ coneWords A) (hc : PairwiseCompatible T) :
    ∃ G : AmbientShape (A := A), G ∈ isometricMaps (A := A) ∧
      ∀ w ∈ T, (G (normNode hl T w)).absolute = w := by
  have he : absolute '' (tailNodes T : Set (RootedWord A)) = T :=
    absolute_preimage_eq hT
  obtain ⟨G,hG,hagree⟩ := lift_normalized hl (tailNodes T) (by rwa [he])
  refine ⟨G,hG,?_⟩
  intro w hw
  obtain ⟨x,hx⟩ := absolute_of_cone (hT hw)
  have hx' : x ∈ tailNodes T := by
    change x.absolute ∈ T
    rwa [hx]
  rw [← hx,normNode_on_absolute,hagree x hx']

noncomputable def normalizedAction (hl : ∀ a ∈ A, a.length = l)
    (T : Set Word) (F : AmbientShape (A := A)) (w : Word) : Word :=
  (F (normNode hl T w)).absolute

theorem normalizedAction_family (hl : ∀ a ∈ A, a.length = l)
    (T : Set Word) (hT : T ⊆ coneWords A)
    (hc : PairwiseCompatible T) (ha : PrefixAntichain T)
    (F : AmbientShape (A := A)) (hF : F ∈ isometricMaps (A := A)) :
    let f := normalizedAction hl T F
    (∀ w ∈ T, f w ∈ coneWords A ∧ (f w).take l = w.take l) ∧
      PairwiseCompatible (f '' T) ∧ PrefixAntichain (f '' T) ∧
      (∀ w ∈ T, relativeShape T l w = relativeShape (f '' T) l (f w)) ∧
      shapeType (f '' T) = shapeType T := by
  dsimp
  let U : Set (RootedWord A) := tailNodes T
  let V := normalizedNode U l '' U
  let f := normalizedAction hl T F
  have hU : absolute '' U = T := absolute_preimage_eq hT
  have hV := normalized_fixed hl U (by rwa [hU])
  obtain ⟨G,hG,hagree⟩ := lift_normalized hl U (by rwa [hU])
  have hGV := normalized_image_eq hl U G hagree
  have haV : PrefixAntichain (absolute '' V) :=
    antichain_of_ambient_image hl G V (by rwa [hGV,hU])
  have himage : absolute '' (F '' V) = f '' T := by
    ext w
    constructor
    · rintro ⟨_,⟨_,⟨x,hx,rfl⟩,rfl⟩,rfl⟩
      exact ⟨x.absolute,hx,by simp only [f,normalizedAction,normNode_on_absolute]⟩
    · rintro ⟨w,hw,rfl⟩
      obtain ⟨x,hx⟩ := absolute_of_cone (hT hw)
      have hx' : x ∈ U := by
      change x.absolute ∈ T
      rwa [hx]
      refine ⟨F (normalizedNode U l x),⟨normalizedNode U l x,⟨x,hx',rfl⟩,rfl⟩,?_⟩
      change (F (normalizedNode U l x)).absolute = f w
      rw [← hx]
      simp only [f,normalizedAction,normNode_on_absolute]
  have hroots (w : Word) (hw : w ∈ T) :
      f w ∈ coneWords A ∧ (f w).take l = w.take l := by
    obtain ⟨x,hx⟩ := absolute_of_cone (hT hw)
    rw [← hx]
    change (F (normNode hl T x.absolute)).absolute ∈ coneWords A ∧ _
    rw [normNode_on_absolute]
    refine ⟨(F (normalizedNode U l x)).absolute_mem,?_⟩
    rw [cone_take hl (F (normalizedNode U l x)).root.property
        (show (F (normalizedNode U l x)).root.val <+: (F (normalizedNode U l x)).absolute
          from List.prefix_append _ _),
      cone_take hl x.root.property (show x.root.val <+: x.absolute from List.prefix_append _ _),
      shape_root F]
    rfl
  have hcI : PairwiseCompatible (f '' T) := by
    rw [← himage]
    exact image_compatible hl F hF hV.1
  have haI : PrefixAntichain (f '' T) := by
    rw [← himage]
    exact ambient_image_antichain hl F V haV
  have hrel (w : Word) (hw : w ∈ T) :
      relativeShape T l w = relativeShape (f '' T) l (f w) := by
    obtain ⟨x,hx⟩ := absolute_of_cone (hT hw)
    have hx' : x ∈ U := by
      change x.absolute ∈ T
      rwa [hx]
    have hz : normalizedNode U l x ∈ V := ⟨x,hx',rfl⟩
    have he := relativeShape_isometric hl F hF V hV.1 (normalizedNode U l x)
    rw [himage,hV.2 _ hz,normalized_absolute hl U,hU,hx] at he
    change relativeShape (f '' T) l (F (normalizedNode U l x)).absolute =
      relativeShape T l w at he
    rw [← normNode_on_absolute hl T x,hx] at he
    exact he.symm
  refine ⟨hroots,hcI,haI,hrel,?_⟩
  have htl : ∀ w ∈ T, l ≤ w.length := fun w hw => long_of_cone hl (hT hw)
  have hil : ∀ w ∈ f '' T, l ≤ w.length := by
    rintro _ ⟨u,hu,rfl⟩
    exact long_of_cone hl (hroots u hu).1
  have hre := image_roots_eq f htl
    (fun w hw => long_of_cone hl (hroots w hw).1) (fun w hw => (hroots w hw).2)
  have h := (splice_shape (W := ∅) (fun _ h => False.elim h) htl hil hre.symm).2
  have hs (w : Word) (hw : w ∈ T) : shape T w = shape (f '' T) (f w) := by
    simpa only [Set.empty_union] using h w hw (f w) ⟨w,hw,rfl⟩
      (hroots w hw).2.symm (hrel w hw)
  ext w
  constructor
  · rintro ⟨_,⟨u,hu,rfl⟩,rfl⟩
    exact ⟨u,hu,hs u hu⟩
  · rintro ⟨u,hu,rfl⟩
    exact ⟨f u,⟨u,hu,rfl⟩,(hs u hu).symm⟩

/-- The composite of a normalized action with the synchronized
replacement preserves relative compression of the whole tail.
Trace existence for the intermediate family follows from its
unchanged full compressed type. -/
theorem normalized_then_replace (hl : ∀ a ∈ A, a.length = l)
    {T Y : Set Word} (hT : T ⊆ coneWords A)
    (hc : PairwiseCompatible T) (ha : PrefixAntichain T)
    (hd : IsDiary (shapeType T))
    (R : RootedReplacement A l Y) (F : AmbientShape (A := A))
    (hF : F ∈ isometricMaps (A := A)) :
    let f := fun w => R.map (normalizedAction hl T F w)
    (∀ w ∈ T, f w ∈ Y ∧ l < (f w).length ∧ (f w).take l = w.take l) ∧
      ∀ w ∈ T, relativeShape T l w = relativeShape (f '' T) l (f w) := by
  dsimp
  let g := normalizedAction hl T F
  let V := g '' T
  obtain ⟨hroot,hcV,haV,hrel,hshape⟩ := normalizedAction_family hl T hT hc ha F hF
  have hcone : V ⊆ coneWords A := by
    rintro _ ⟨w,hw,rfl⟩
    exact (hroot w hw).1
  have htrace := exists_trace_of_diary_type V hcV (by rwa [hshape])
  have h := R.compression V hcone hcV haV htrace
  refine ⟨?_,?_⟩
  · intro w hw
    have hgw := (hroot w hw).1
    exact ⟨R.mem_target _ hgw,R.long _ hgw,
      (R.root _ hgw).trans (hroot w hw).2⟩
  · intro w hw
    have he := (hrel w hw).trans (h (g w) ⟨w,hw,rfl⟩)
    rw [Set.image_image] at he
    exact he

end PosetDiariesFatTrees.CopySpace
