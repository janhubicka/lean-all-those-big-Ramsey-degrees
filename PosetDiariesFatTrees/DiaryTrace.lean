import PosetDiariesFatTrees.AmbientTrace
import PosetDiariesFatTrees.PrefixSynchronisation

/-! A literal diary admits a trace through the last leaf and all
subsequent empty levels. Transfer this property to any compatible
family whose compressed type is a diary. -/
namespace PosetDiariesFatTrees

theorem finite_of_bounded_lengths {S : Set Word} (n : Nat)
    (h : ∀ w ∈ S, w.length ≤ n) : S.Finite := by
  letI : Finite S := Finite.of_injective
    (fun x : S => (⟨x.val,h x.val x.property⟩ : RootedWord.BoundedWord n))
    (fun _ _ he => Subtype.ext (congrArg (fun w : RootedWord.BoundedWord n => w.val) he))
  exact Set.toFinite S

theorem level_empty_of_short {S : Set Word} {n : Nat}
    (h : ∀ w ∈ S, w.length < n) : level S n = ∅ := by
  apply Set.eq_empty_iff_forall_notMem.mpr
  intro w hw
  obtain ⟨⟨v,hv,hp⟩,hlen⟩ := hw
  have hle := hp.length_le
  have hlt := h v hv
  omega

theorem diary_final_leaf {S : Set Word} (hD : IsDiary S) {n : Nat}
    (hn : ∃ w ∈ S, w.length = n)
    (hb : ∀ w ∈ S, w.length ≤ n) :
    leafEvent (level S n) (level S (n+1)) := by
  obtain ⟨w,hw,hu⟩ := hD.2.1 (finite_of_bounded_lengths n hb) n hn hb
  have he : level S n = {w} := by
    ext u
    exact ⟨fun h => Set.mem_singleton_iff.mpr (hu u h),
      fun h => by obtain rfl := Set.mem_singleton_iff.mp h; exact hw⟩
  refine ⟨w,hw,?_,?_⟩
  · intro u hu' hne
    rw [he] at hu'
    exact False.elim (hne (Set.mem_singleton_iff.mp hu'))
  · have he' : level S (n+1) = ∅ := level_empty_of_short (fun v hv =>
      Nat.lt_succ_of_le (hb v hv))
    rw [he',he]
    simp [appendBy]

theorem exists_literal_trace (S : Set Word) (hc : PairwiseCompatible S)
    (hD : IsDiary S) :
    ∃ e : Nat → Option DiaryEvent, ∀ n, traceStep S n (e n) := by
  classical
  have hstep (n : Nat) : ∃ k : Option DiaryEvent, traceStep S n k := by
    by_cases hlong : ∃ w ∈ S, n < w.length
    · obtain ⟨k,hk,_⟩ := hD.2.2 n hlong
      exact ⟨some k,hk⟩
    · have hbound (w : Word) (hw : w ∈ S) : w.length ≤ n := by
        by_contra! h
        exact hlong ⟨w,hw,h⟩
      by_cases hn : ∃ w ∈ S, w.length = n
      · exact ⟨some .leaf,diary_final_leaf hD hn hbound⟩
      · refine ⟨none,?_⟩
        have hshort (w : Word) (hw : w ∈ S) : w.length < n :=
          lt_of_le_of_ne (hbound w hw) (fun he => hn ⟨w,hw,he⟩)
        have h1 : level S n = ∅ := level_empty_of_short hshort
        have h2 : level S (n+1) = ∅ := level_empty_of_short
          (fun w hw => (hshort w hw).trans (Nat.lt_succ_self _))
        have hiso : Nonempty (LevelIso (level S n) (level S (n+1))) := by
          rw [h1,h2]
          exact ⟨LevelIso.refl _⟩
        exact fun hi => ((interesting_iff_of_compatible hc n).mp hi).elim
          (fun h => h hiso) hn
  exact ⟨fun n => Classical.choose (hstep n),fun n => Classical.choose_spec (hstep n)⟩

namespace RootedWord

theorem absolute_unrooted_image (B : Set Word) :
    absolute '' (unrootedNode '' B) = B := by
  ext u
  constructor
  · rintro ⟨x,⟨w,hw,rfl⟩,rfl⟩
    exact hw
  · intro hu
    exact ⟨unrootedNode u,⟨u,hu,rfl⟩,rfl⟩

theorem absolute_wordAction_image (F : AmbientShape (A := emptyRoots))
    (B : Set Word) :
    absolute '' (F '' (unrootedNode '' B)) = wordAction F '' B := by
  ext u
  constructor
  · rintro ⟨z,⟨x,⟨w,hw,rfl⟩,rfl⟩,rfl⟩
    exact ⟨w,hw,rfl⟩
  · rintro ⟨w,hw,rfl⟩
    exact ⟨F (unrootedNode w),⟨unrootedNode w,⟨w,hw,rfl⟩,rfl⟩,rfl⟩

theorem lifted_shape_image_eq {Y : Set Word}
    (F : AmbientShape (A := emptyRoots))
    (h : ∀ w ∈ Y, wordAction F (shape Y w) = w) :
    wordAction F '' shapeType Y = Y := by
  ext w
  constructor
  · rintro ⟨u,⟨v,hv,rfl⟩,rfl⟩
    rw [h v hv]
    exact hv
  · intro hw
    exact ⟨shape Y w,⟨w,hw,rfl⟩,h w hw⟩

theorem source_compatible_of_image (F : AmbientShape (A := emptyRoots))
    (hF : F ∈ isometricMaps (A := emptyRoots)) (B : Set Word)
    (hc : PairwiseCompatible (wordAction F '' B)) :
    PairwiseCompatible B := by
  intro u hu v hv hlex
  have he := (isometric_lex_iff emptyRoots_length F hF
    (unrootedNode u) (unrootedNode v)).mpr (by simpa using hlex)
  have hcomp := hc _ ⟨u,hu,rfl⟩ _ ⟨v,hv,rfl⟩ he
  exact (isometric_compatible_iff emptyRoots_length F hF
    (unrootedNode u) (unrootedNode v)).mp hcomp

end RootedWord

open RootedWord

/-- The trace representation needed by synchronisation. The only
structural premise here is that the compressed family is literally
a diary. In particular the target itself need not be a diary. -/
theorem exists_trace_of_diary_type (Y : Set Word) (hc : PairwiseCompatible Y)
    (hD : IsDiary (shapeType Y)) :
    ∃ e : Nat → Option DiaryEvent, ∀ n, traceStep Y n (e n) := by
  obtain ⟨F,hF,h⟩ := exists_unrooted_lift Y hc
  have hY := lifted_shape_image_eq F h
  have hB : PairwiseCompatible (shapeType Y) :=
    source_compatible_of_image F hF _ (by rwa [hY])
  obtain ⟨e,he⟩ := exists_literal_trace (shapeType Y) hB hD
  let S := unrootedNode '' shapeType Y
  have hS : absolute '' S = shapeType Y := absolute_unrooted_image _
  have hT : absolute '' (F '' S) = Y := (absolute_wordAction_image F _).trans hY
  have hs : PairwiseCompatible (absolute '' S) := by rwa [hS]
  have htrace (r : Nat) : traceStep (absolute '' S) (0+r) (e r) := by
    simpa only [hS,Nat.zero_add] using he r
  obtain ⟨e',he',_,_⟩ := exists_image_trace emptyRoots_length F hF S hs e htrace
  exact ⟨e',fun n => by simpa only [hT,Nat.zero_add] using he' n⟩

/-- Apply the explicit external literal-diary subset theorem only
to the literal compressed type of Y. This is the actual trace
interface used for the image of a synchronised subset. -/
theorem exists_trace_of_subset_diary_type
    (hsub : ∀ D : Set Word, PairwiseCompatible D → IsDiary D → ∀ B : Set Word, B ⊆ D → IsDiary (shapeType B))
    {Y Z : Set Word} (hc : PairwiseCompatible Y) (hD : IsDiary (shapeType Y))
    (hZ : Z ⊆ Y) :
    ∃ e : Nat → Option DiaryEvent, ∀ n, traceStep Z n (e n) :=
  exists_trace_of_diary_type Z (fun u hu v hv h => hc u (hZ hu) v (hZ hv) h)
    (subdiary_of_diary_type hsub hc hD hZ)

end PosetDiariesFatTrees
