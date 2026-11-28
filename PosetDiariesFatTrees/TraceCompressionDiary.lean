import PosetDiariesFatTrees.ShapeMaps
import PosetDiariesFatTrees.StepRigidity
import PosetDiariesFatTrees.DiaryTrace

/-! The converse of the trace representation: a compatible
antichain with a literal event-or-boring trace compresses to a
diary. This separates the restriction of individual diary steps
from the removal of the boring coordinates in Observation 6.5. -/
namespace PosetDiariesFatTrees

theorem perpStepData_kind {S : Set Word} {n : Nat}
    (hc : PairwiseCompatible S) (h : newPerpEvent (level S n) (level S (n+1))) :
    ∃ d : RelationStepData S n, d.isPrec = false := by
  classical
  have hu := boundaryNew_perp_subsingleton hc h
  obtain ⟨v,hv,w,hw,hlex,hn,_,he⟩ := h
  apply relationStepData_of_labels_kind hc false ⟨v,hv⟩ ⟨w,hw⟩ hlex hn he hu
  have hvv : ¬ lexLT v v := fun h => lexLT_ne h rfl
  have hne := lexLT_ne hlex
  simp [relationLetter,perpLetter,hvv,hne]

theorem precStepData_kind {S : Set Word} {n : Nat}
    (hc : PairwiseCompatible S) (h : newPrecEvent (level S n) (level S (n+1))) :
    ∃ d : RelationStepData S n, d.isPrec = true := by
  classical
  have hu := boundaryNew_prec_subsingleton hc h
  obtain ⟨v,hv,w,hw,hlex,hn,_,_,he⟩ := h
  apply relationStepData_of_labels_kind hc true ⟨v,hv⟩ ⟨w,hw⟩ hlex hn he hu
  have hvv : ¬ lexLT v v := fun h => lexLT_ne h rfl
  have hww : ¬ lexLT w w := fun h => lexLT_ne h rfl
  have hwv := lexLT_asymm hlex
  have hne := lexLT_ne hlex
  simp [relationLetter,precLetter,hvv,hww,hwv,hne.symm]

theorem relation_kinds_disjoint {S : Set Word} {n : Nat}
    (hc : PairwiseCompatible S)
    (h₁ : newPerpEvent (level S n) (level S (n+1)))
    (h₂ : newPrecEvent (level S n) (level S (n+1))) : False := by
  obtain ⟨d,hd⟩ := perpStepData_kind hc h₁
  obtain ⟨e,he⟩ := precStepData_kind hc h₂
  have hp := d.unique_pair d.pair_mem e.pair_mem
  have h := d.distance
  have h' := e.distance
  rw [hp,hd] at h
  rw [he] at h'
  simp at h h'
  omega

theorem event_kind_unique {S : Set Word} {n : Nat}
    (hc : PairwiseCompatible S) {k k' : DiaryEvent}
    (h : k.holds (level S n) (level S (n+1)))
    (h' : k'.holds (level S n) (level S (n+1))) : k = k' := by
  have h₁ := traceStep_card (show traceStep S n (some k) from h)
  have h₂ := traceStep_card (show traceStep S n (some k') from h')
  cases k <;> cases k'
  all_goals
    first
    | rfl
    | exact False.elim (relation_kinds_disjoint hc h h')
    | exact False.elim (relation_kinds_disjoint hc h' h)
    | norm_num [eventWeight] at h₁ h₂ <;> omega

namespace RootedWord

theorem compressed_family_fixed (Z : Set Word) (hc : PairwiseCompatible Z) :
    PairwiseCompatible (shapeType Z) ∧
      ∀ w ∈ shapeType Z, shape (shapeType Z) w = w := by
  obtain ⟨F,hF,h⟩ := exists_unrooted_lift Z hc
  have he := lifted_shape_image_eq F h
  have hcB := source_compatible_of_image F hF (shapeType Z) (by rwa [he])
  refine ⟨hcB,?_⟩
  rintro _ ⟨w,hw,rfl⟩
  have hh := wordAction_image_shape F hF (shapeType Z) (by rwa [he]) (shape Z w)
  rw [he,h w hw] at hh
  exact hh.symm

end RootedWord

theorem interesting_of_fixed_leaf {B : Set Word} {w : Word}
    (h : shape B w = w) {n : Nat} (hn : n < w.length) :
    Interesting B n := by
  classical
  have he := congrArg List.length h
  unfold shape at he
  rw [relativeShape_retained,List.length_map] at he
  unfold retained at he
  have hlen : (List.range w.length).length = w.length := List.length_range
  have hh : ((List.range w.length).filter (fun i => decide (i < 0 ∨ Interesting B i))).length =
      (List.range w.length).length := he.trans hlen.symm
  have hmem := List.length_filter_eq_length_iff.mp hh n (List.mem_range.mpr hn)
  exact (of_decide_eq_true hmem).resolve_left (Nat.not_lt_zero _)

theorem LevelIso.respectsChildren_symm {S T : Set Word} {n m : Nat}
    (e : LevelIso (level S n) (level T m)) (h : e.RespectsChildren) :
    e.symm.RespectsChildren := by
  intro y c
  have he := h (e.equiv.symm y) c
  rw [Equiv.apply_symm_apply] at he
  exact he.symm

open RootedWord

theorem trace_compression (Z : Set Word) (hc : PairwiseCompatible Z)
    (events : Nat → Option DiaryEvent) (ht : ∀ n, traceStep Z n (events n)) :
    ∃ e : Nat → Option DiaryEvent, ∀ n, traceStep (shapeType Z) n (e n) := by
  obtain ⟨F,hF,hagree⟩ := exists_unrooted_lift Z hc
  let B := shapeType Z
  let S := unrootedNode '' B
  have hS : absolute '' S = B := absolute_unrooted_image _
  have hZ : absolute '' (F '' S) = Z :=
    (absolute_wordAction_image F _).trans (lifted_shape_image_eq F hagree)
  have hcB := (compressed_family_fixed Z hc).1
  have hcS : PairwiseCompatible (absolute '' S) := by rwa [hS]
  refine ⟨fun n => events (imageHeight F n),?_⟩
  intro n
  let j := imageHeight F n
  have he := ht j
  have hstep : traceStep (absolute '' (F '' S)) (0+j) (events j) := by
    simpa only [hZ,Nat.zero_add] using he
  have hgoal : traceStep (absolute '' S) (0+n) (events j) := by
    cases h : events j with
    | none =>
      rw [h] at hstep
      change ¬ Interesting (absolute '' (F '' S)) (0+j) at hstep
      exact fun hI => hstep ((interesting_image_iff emptyRoots_length F hF S hcS j).mpr
        ⟨n,rfl,hI⟩)
    | some k =>
      rw [h] at hstep
      let E := copiedLevelIso emptyRoots_length F hF S hcS n
      have hE := copiedLevelIso_respectsChildren emptyRoots_length F hF S hcS n
      exact E.symm.transport_event (E.respectsChildren_symm hE) k hstep
  simpa only [hS,Nat.zero_add] using hgoal

theorem diary_of_fixed_trace (B : Set Word) (hc : PairwiseCompatible B)
    (ha : PrefixAntichain B) (hfixed : ∀ w ∈ B, shape B w = w)
    (events : Nat → Option DiaryEvent) (ht : ∀ n, traceStep B n (events n)) :
    IsDiary B := by
  refine ⟨ha,?_,?_⟩
  · intro _ m hm hb
    have hleaf := (traceStep_leaf_iff ha (ht m)).mpr hm
    have h := ht m
    rw [hleaf] at h
    obtain ⟨w,hw⟩ := leafEvent_unique_leaf ha h
    have he : level B m = {v | v ∈ B ∧ v.length = m} := by
      ext v
      constructor
      · rintro ⟨⟨u,hu,hp⟩,hlen⟩
        have hle := hp.length_le
        have hlen' := hb u hu
        have hvu : v = u := hp.eq_of_length (by omega)
        exact ⟨hvu.symm ▸ hu,hlen⟩
      · rintro ⟨hv,hlen⟩
        exact ⟨⟨v,hv,List.prefix_rfl⟩,hlen⟩
    rw [hw] at he
    refine ⟨w,?_,?_⟩
    · rw [he]
      exact Set.mem_singleton w
    · intro v hv
      rw [he] at hv
      exact hv
  · intro n hn
    obtain ⟨w,hw,hlen⟩ := hn
    have hI := interesting_of_fixed_leaf (hfixed w hw) hlen
    have he := (traceStep_interesting_iff hc (ht n)).mp hI
    cases h : events n with
    | none => exact False.elim (he h)
    | some k =>
      have hstep := ht n
      rw [h] at hstep
      exact ⟨k,hstep,fun k' hk' => event_kind_unique hc hk' hstep⟩

/-- Once the local restriction trace is established, the original
subdiary assertion follows, with all compression and uniqueness
arguments discharged by the verified lifting infrastructure. -/
theorem shapeType_diary_of_trace (Z : Set Word) (hc : PairwiseCompatible Z)
    (ha : PrefixAntichain Z) (events : Nat → Option DiaryEvent)
    (ht : ∀ n, traceStep Z n (events n)) :
    IsDiary (shapeType Z) := by
  obtain ⟨hcB,hfixed⟩ := compressed_family_fixed Z hc
  have haB : PrefixAntichain (shapeType Z) := by
    rintro _ ⟨u,hu,rfl⟩ _ ⟨v,hv,rfl⟩ hp
    have he := ha u hu v hv ((shape_prefix_iff hc hu hv).mp hp)
    rw [he]
  obtain ⟨e,he⟩ := trace_compression Z hc events ht
  exact diary_of_fixed_trace (shapeType Z) hcB haB hfixed e he

end PosetDiariesFatTrees
