import PosetDiariesFatTrees.ConverseLifting

/-! Lift an entire compatible word family from its compression. This
makes the passage from literal diaries to sets with diary embedding
type explicit. In particular, hereditary compression for the latter
reduces to hereditary compression for literal diaries. -/
namespace PosetDiariesFatTrees

theorem compression_length_at_leaf {Y : Set Word} {u : Word}
    (hu : u ∈ Y) :
    interestingHeight Y 0 (shape Y u).length = u.length := by
  have hI : Interesting Y (0+u.length) := by simpa using leaf_interesting hu
  obtain ⟨r,hr⟩ := interestingHeight_covers hI
  have hreal : Interesting Y (0+interestingHeight Y 0 r) := by rw [hr]; exact hI
  have hw : 0+interestingHeight Y 0 r = u.length := by rw [hr,Nat.zero_add]
  have he := compression_at_interesting_cut Y 0 r (interestingHeight Y 0 r) u
    hw.le le_rfl (fun i hi => interestingHeight_strict Y 0 hi) hreal
  rw [hw,List.take_of_length_le le_rfl] at he
  have hl := congrArg List.length he
  simp only [List.length_map,List.length_range,Nat.zero_add] at hl
  change (shape Y u).length = r at hl
  rw [hl]
  exact hr

/-- Injectivity at each prefix level holds without compatibility.
A retained coordinate records the last letter. At a deleted coordinate
the natural parent map is a bijection. -/
theorem compression_level_injOn (Y : Set Word) (l k : Nat) :
    Set.InjOn (relativeShape Y l) (level Y k) := by
  classical
  induction k with
  | zero =>
    intro u hu v hv _
    exact (List.length_eq_zero_iff.mp hu.2).trans (List.length_eq_zero_iff.mp hv.2).symm
  | succ k ih =>
    intro u hu v hv he
    let x : level Y (k+1) := ⟨u,hu⟩
    let y : level Y (k+1) := ⟨v,hv⟩
    let p := levelParent Y k x
    let q := levelParent Y k y
    have hu' : u = u.take k ++ [letterAt u k] := by
      have hlt : k < u.length := by rw [hu.2]; omega
      have h := take_succ_letter u hlt
      rw [List.take_of_length_le (by rw [hu.2])] at h
      exact h
    have hv' : v = v.take k ++ [letterAt v k] := by
      have hlt : k < v.length := by rw [hv.2]; omega
      have h := take_succ_letter v hlt
      rw [List.take_of_length_le (by rw [hv.2])] at h
      exact h
    have hcu : relativeShape Y l u = relativeShape Y l (u.take k ++ [letterAt u k]) :=
      congrArg (relativeShape Y l) hu'
    have hcv : relativeShape Y l v = relativeShape Y l (v.take k ++ [letterAt v k]) :=
      congrArg (relativeShape Y l) hv'
    have h := hcu.symm.trans (he.trans hcv)
    rw [relativeShape_append_letter,relativeShape_append_letter,
      show (u.take k).length=k by simp [hu.2],
      show (v.take k).length=k by simp [hv.2]] at h
    by_cases hkeep : k < l ∨ Interesting Y k
    · simp only [if_pos hkeep] at h
      obtain ⟨hp,hc⟩ := List.append_inj' h (by simp)
      have hparent : u.take k = v.take k := ih p.property q.property hp
      have hletter : letterAt u k = letterAt v k := List.singleton_inj.mp hc
      calc
        u = u.take k ++ [letterAt u k] := hu'
        _ = v.take k ++ [letterAt v k] := by rw [hparent,hletter]
        _ = v := hv'.symm
    · simp only [if_neg hkeep] at h
      have hn : ¬ Interesting Y k := fun hi => hkeep (Or.inr hi)
      have hIso : Nonempty (LevelIso (level Y k) (level Y (k+1))) := by
        by_contra h'
        exact hn (Or.inl h')
      obtain ⟨e⟩ := hIso
      have hleaf : ¬ ∃ w ∈ Y, w.length = k := fun h' => hn (Or.inr (Or.inr h'))
      have hparent : p = q := Subtype.ext (ih p.property q.property h)
      have hp := boring_parent_eq e hleaf x
      have hq := boring_parent_eq e hleaf y
      have heq : e.equiv.symm x = e.equiv.symm y := hp.symm.trans (hparent.trans hq)
      exact congrArg Subtype.val (e.equiv.symm.injective heq)

/-- No two distinct leaves of any word family have the same compressed
word. Their lengths agree because all leaf levels are retained, and
then injectivity on the corresponding prefix level applies. -/
theorem compression_injOn (Y : Set Word) : Set.InjOn (shape Y) Y := by
  intro u hu v hv he
  have hlen : u.length = v.length := by
    rw [← compression_length_at_leaf hu,← compression_length_at_leaf hv,he]
  have hU : u ∈ level Y u.length := ⟨⟨u,hu,List.prefix_rfl⟩,rfl⟩
  have hV : v ∈ level Y u.length := ⟨⟨v,hv,List.prefix_rfl⟩,hlen.symm⟩
  exact compression_level_injOn Y 0 u.length hU hV he

namespace RootedWord

def emptyRoots : Set Word := {[]}

instance : Finite emptyRoots := by
  apply Finite.of_injective (fun _ : emptyRoots => ())
  intro x y _
  apply Subtype.ext
  exact (Set.mem_singleton_iff.mp x.property).trans
    (Set.mem_singleton_iff.mp y.property).symm

instance : Nonempty emptyRoots := ⟨⟨[],rfl⟩⟩

theorem emptyRoots_length : ∀ a ∈ emptyRoots, a.length = 0 := by
  intro a ha
  have he : a = [] := Set.mem_singleton_iff.mp ha
  simp [he]

def unrootedNode (w : Word) : RootedWord emptyRoots :=
  ⟨⟨[],rfl⟩,w⟩

@[simp] theorem unrootedNode_absolute (w : Word) :
    (unrootedNode w).absolute = w := rfl

theorem unrootedNode_injective : Function.Injective unrootedNode :=
  fun _ _ h => congrArg RootedWord.tail h

def wordAction (F : AmbientShape (A := emptyRoots)) (w : Word) : Word :=
  (F (unrootedNode w)).absolute

theorem wordAction_injective (F : AmbientShape (A := emptyRoots)) :
    Function.Injective (wordAction F) := by
  intro x y h
  exact unrootedNode_injective (F.injective (absolute_injective emptyRoots_length h))

theorem wordAction_image_shape (F : AmbientShape (A := emptyRoots))
    (hF : F ∈ isometricMaps (A := emptyRoots)) (B : Set Word)
    (hc : PairwiseCompatible (wordAction F '' B)) :
    ∀ u : Word, shape (wordAction F '' B) (wordAction F u) = shape B u := by
  have hsource : PairwiseCompatible B := by
    intro u hu v hv huv
    have hlex := (isometric_lex_iff emptyRoots_length F hF
      (unrootedNode u) (unrootedNode v)).mpr (by simpa using huv)
    have hcomp := hc _ ⟨u,hu,rfl⟩ _ ⟨v,hv,rfl⟩ hlex
    exact (isometric_compatible_iff emptyRoots_length F hF
      (unrootedNode u) (unrootedNode v)).mp hcomp
  let S := unrootedNode '' B
  have hS : absolute '' S = B := by
    ext u
    constructor
    · rintro ⟨x,⟨w,hw,rfl⟩,rfl⟩
      exact hw
    · intro hu
      exact ⟨unrootedNode u,⟨u,hu,rfl⟩,rfl⟩
  have hT : absolute '' (F '' S) = wordAction F '' B := by
    ext u
    constructor
    · rintro ⟨z,⟨x,⟨w,hw,rfl⟩,rfl⟩,rfl⟩
      exact ⟨w,hw,rfl⟩
    · rintro ⟨w,hw,rfl⟩
      exact ⟨F (unrootedNode w),⟨unrootedNode w,⟨w,hw,rfl⟩,rfl⟩,rfl⟩
  have hcomp : PairwiseCompatible (absolute '' S) := by rwa [hS]
  intro u
  have he := relativeShape_isometric emptyRoots_length F hF S hcomp (unrootedNode u)
  rw [hS,hT] at he
  exact he

/-- Every compatible family is obtained from its compressed family
by one ambient isometric map. This is a simultaneous statement,
not a separate lift for each member of the family. -/
theorem exists_unrooted_lift (Y : Set Word) (hc : PairwiseCompatible Y) :
    ∃ F : AmbientShape (A := emptyRoots), F ∈ isometricMaps (A := emptyRoots) ∧
      ∀ w ∈ Y, wordAction F (shape Y w) = w := by
  classical
  let S := unrootedNode '' shapeType Y
  have hpre (x : S) : ∃ w ∈ Y, unrootedNode (shape Y w) = x.val := by
    obtain ⟨u,⟨w,hw,rfl⟩,he⟩ := x.property
    exact ⟨w,hw,he⟩
  let pick (x : S) : Word := Classical.choose (hpre x)
  have hp (x : S) : pick x ∈ Y ∧ unrootedNode (shape Y (pick x)) = x.val :=
    Classical.choose_spec (hpre x)
  let g : S → RootedWord emptyRoots := fun x => unrootedNode (pick x)
  have hy (x : S) : (g x).absolute = pick x := rfl
  have hall (w : Word) (hw : w ∈ Y) :
      pick (⟨unrootedNode (shape Y w),⟨shape Y w,⟨w,hw,rfl⟩,rfl⟩⟩ : S) = w := by
    let x : S := ⟨unrootedNode (shape Y w),⟨shape Y w,⟨w,hw,rfl⟩,rfl⟩⟩
    apply compression_injOn Y (hp x).1 hw
    exact unrootedNode_injective (hp x).2
  have hY : targetWords g = Y := by
    ext w
    constructor
    · rintro ⟨z,⟨x,rfl⟩,rfl⟩
      rw [hy]
      exact (hp x).1
    · intro hw
      let x : S := ⟨unrootedNode (shape Y w),⟨shape Y w,⟨w,hw,rfl⟩,rfl⟩⟩
      exact ⟨g x,⟨x,rfl⟩,(hy x).trans (hall w hw)⟩
  have hshape (x : S) : relativeShape (targetWords g) 0 (g x).absolute = x.val.absolute := by
    rw [hY,hy]
    exact congrArg absolute (hp x).2
  have hroot (x : S) : (g x).root = x.val.root := by
    apply Subtype.ext
    exact (Set.mem_singleton_iff.mp (g x).root.property).trans
      (Set.mem_singleton_iff.mp x.val.root.property).symm
  obtain ⟨F,hF,hagree⟩ := lift_compressed g emptyRoots_length hshape hroot (by rwa [hY])
  refine ⟨F,hF,?_⟩
  intro w hw
  let x : S := ⟨unrootedNode (shape Y w),⟨shape Y w,⟨w,hw,rfl⟩,rfl⟩⟩
  exact (congrArg absolute (hagree x)).trans ((hy x).trans (hall w hw))

end RootedWord

/-- Restriction commutes with compression up to recompression. This
also covers arbitrary infinite subsets, not only finite subdiaries. -/
theorem shape_subset_transfer {Y Z : Set Word} (hc : PairwiseCompatible Y)
    (hZ : Z ⊆ Y) :
    ∀ w ∈ Z, shape Z w = shape (shape Y '' Z) (shape Y w) := by
  obtain ⟨F,hF,he⟩ := RootedWord.exists_unrooted_lift Y hc
  let B := shape Y '' Z
  have hB : RootedWord.wordAction F '' B = Z := by
    ext w
    constructor
    · rintro ⟨u,⟨z,hz,rfl⟩,rfl⟩
      rw [he z (hZ hz)]
      exact hz
    · intro hw
      exact ⟨shape Y w,⟨w,hw,rfl⟩,he w (hZ hw)⟩
  have hc' : PairwiseCompatible (RootedWord.wordAction F '' B) := by
    rw [hB]
    exact fun u hu v hv h => hc u (hZ hu) v (hZ hv) h
  intro w hw
  have hh := RootedWord.wordAction_image_shape F hF B hc' (shape Y w)
  rw [hB,he w (hZ hw)] at hh
  exact hh

theorem shapeType_subset_transfer {Y Z : Set Word} (hc : PairwiseCompatible Y)
    (hZ : Z ⊆ Y) :
    shapeType Z = shapeType (shape Y '' Z) := by
  ext w
  constructor
  · rintro ⟨u,hu,rfl⟩
    exact ⟨shape Y u,⟨u,hu,rfl⟩,(shape_subset_transfer hc hZ u hu).symm⟩
  · rintro ⟨v,⟨u,hu,rfl⟩,rfl⟩
    exact ⟨u,hu,shape_subset_transfer hc hZ u hu⟩

/-- The exact remaining external combinatorial premise is the
subdiary theorem for literal diaries (Observation 6.5). No assertion
about compression of a general target is assumed. -/
theorem shapeType_pairwiseCompatible (Y : Set Word) (hc : PairwiseCompatible Y) :
    PairwiseCompatible (shapeType Y) := by
  obtain ⟨F,hF,h⟩ := RootedWord.exists_unrooted_lift Y hc
  rintro _ ⟨u,hu,rfl⟩ _ ⟨v,hv,rfl⟩ hlex
  have he := (RootedWord.isometric_lex_iff RootedWord.emptyRoots_length F hF
    (RootedWord.unrootedNode (shape Y u)) (RootedWord.unrootedNode (shape Y v))).mpr hlex
  change lexLT (RootedWord.wordAction F (shape Y u))
    (RootedWord.wordAction F (shape Y v)) at he
  rw [h u hu,h v hv] at he
  have hcomp := hc u hu v hv he
  apply (RootedWord.isometric_compatible_iff RootedWord.emptyRoots_length F hF
    (RootedWord.unrootedNode (shape Y u)) (RootedWord.unrootedNode (shape Y v))).mp
  change compatible (RootedWord.wordAction F (shape Y u))
    (RootedWord.wordAction F (shape Y v))
  rwa [h u hu,h v hv]

theorem subdiary_of_diary_type
    (hsub : ∀ D : Set Word, PairwiseCompatible D → IsDiary D → ∀ B : Set Word, B ⊆ D → IsDiary (shapeType B))
    {Y Z : Set Word} (hc : PairwiseCompatible Y) (hY : IsDiary (shapeType Y))
    (hZ : Z ⊆ Y) : IsDiary (shapeType Z) := by
  rw [shapeType_subset_transfer hc hZ]
  apply hsub (shapeType Y) (shapeType_pairwiseCompatible Y hc) hY
  exact Set.image_mono hZ

end PosetDiariesFatTrees
