import PosetDiariesFatTrees.AssembledDiary
import PosetDiariesFatTrees.DoubledTypes
import PosetDiariesFatTrees.CopyEllentuck

/-! The doubled coding and coherent diary refinement produce a
type-complete base. Repetition of every one-point type gives the
strict gap after every leaf; this must not be inferred just from
the fact that a leaf-removal event has occurred. -/
namespace PosetDiariesFatTrees.DoubledCode

open LevelRefinement OneType CodedPoset CopySpace
open scoped PosetDiariesFatTrees.CodedOrder

variable {P : Type*} [PartialOrder P] (e : Nat ≃ P)

theorem doubled_source : Source (code e) where
  lengths := code_strictLength e
  compatible := code_compatible e
  antichain := code_prefixAntichain e
  positive := by simp
  related_leaf := by
    intro n w hw v hv
    obtain ⟨i,hi⟩ := hw
    have hn : n = 2*(i+1) := by
      have h := w.property.2
      rw [← hi,code_length] at h
      omega
    have hmem : v.val ∈ level (Set.range (code e)) (2*(i+1)) \ {code e i} := by
      refine ⟨hn ▸ v.property,?_⟩
      intro h
      exact hv (Subtype.ext (h.trans hi))
    rw [even_level_without_leaf] at hmem
    rw [← hi]
    exact code_related_to_active e i hmem

noncomputable def refined (i : Nat) : Word := imageLeaf (doubled_source e) i

theorem refined_length_strict : StrictMono (fun i => (refined e i).length) :=
  imageLeaf_strict (doubled_source e)

theorem refined_injective : Function.Injective (refined e) :=
  fun _ _ h => (refined_length_strict e).injective (congrArg List.length h)

theorem refined_prec (i j : Nat) :
    wordPrec (refined e i) (refined e j) ↔ e i < e j :=
  (imageLeaf_prec (doubled_source e) i j).symm.trans (code_prec_iff e i j)

noncomputable def refinedOrderIso : P ≃o (Set.range (refined e)) where
  toEquiv := e.symm.trans (Equiv.ofInjective (refined e) (refined_injective e))
  map_rel_iff' := by
    intro a b
    obtain ⟨i,rfl⟩ := e.surjective a
    obtain ⟨j,rfl⟩ := e.surjective b
    change wordLE (refined e (e.symm (e i))) (refined e (e.symm (e j))) ↔ e i ≤ e j
    rw [Equiv.symm_apply_apply,Equiv.symm_apply_apply]
    unfold wordLE
    rw [refined_prec e]
    constructor
    · rintro (he | h)
      · exact (congrArg e (refined_injective e he)).le
      · exact h.le
    · intro h
      rcases eq_or_lt_of_le h with h' | h'
      · exact Or.inl (congrArg (refined e) (e.injective h'))
      · exact Or.inr h'

theorem refined_extension (hP : OnePointExtensionProperty P) :
    OnePointExtensionProperty (Set.range (refined e)) :=
  extensionProperty_of_orderIso (refinedOrderIso e) hP

theorem source_prefix_eq {n j k : Nat} (hj : n ≤ j) (hk : n ≤ k)
    (h : ∀ i < n, (e i < e j ↔ e i < e k) ∧ (e j < e i ↔ e k < e i)) :
    (code e j).take (2*n) = (code e k).take (2*n) := by
  have ht (a : Nat) (ha : n ≤ a) :
      (code e a).take (2*n) = row e (e a) n := by
    have hp := (row_prefix e (e a) ha).trans (List.prefix_append (row e (e a) a) [0,2])
    have he := List.prefix_iff_eq_take.mp hp
    rw [row_length] at he
    exact he.symm
  rw [ht j hj,ht k hk,row_eq_iff]
  intro i hi
  exact ⟨(h i hi).2,(h i hi).1⟩

theorem refined_postLeaf_prefix_eq {i j k : Nat} (hj : i < j) (hk : i < k)
    (h : ∀ a ≤ i, (e a < e j ↔ e a < e k) ∧ (e j < e a ↔ e k < e a)) :
    (refined e j).take ((refined e i).length+1) =
      (refined e k).take ((refined e i).length+1) := by
  unfold refined
  rw [postLeaf_take (doubled_source e) i j hj,postLeaf_take (doubled_source e) i k hk]
  have he : levelAncestor (Set.range (code e)) (code e i).length (code e j).length
      ((code_strictLength e hj).le) (sourceLeaf (code e) j) =
    levelAncestor (Set.range (code e)) (code e i).length (code e k).length
      ((code_strictLength e hk).le) (sourceLeaf (code e) k) := by
    apply Subtype.ext
    change (code e j).take (code e i).length = (code e k).take (code e i).length
    rw [code_length,show 2*i+2=2*(i+1) by omega]
    exact source_prefix_eq e (by omega) (by omega) (fun a ha => h a (by omega))
  rw [he]

/-- Any point has another realization of its type over all earlier
points. Realize its type over the old set including the point
itself, so the new realization is certainly different. -/
theorem repeat_type (hP : OnePointExtensionProperty P) (j : Nat) :
    ∃ k > j, ∀ a ≤ j,
      (e a < e j ↔ e a < e k) ∧ (e j < e a ↔ e k < e a) := by
  let W := oldPoints e (j+1)
  let t := ofPoint W (e j)
  obtain ⟨x,hx,hrel⟩ := hP W (oldPoints_finite e (j+1)) t
  obtain ⟨k,hk⟩ := e.surjective x
  have hjk : j < k := by
    by_contra! hn
    apply hx
    rw [← hk]
    exact oldPoints_mem (e := (e : Nat → P)) (by omega)
  refine ⟨k,hjk,?_⟩
  intro a ha
  let z : W := ⟨e a,oldPoints_mem (by omega)⟩
  have h := hrel z
  change (e a < e j ↔ e a < x) ∧ (e j < e a ↔ x < e a) at h
  rwa [← hk] at h

theorem refined_gap (hP : OnePointExtensionProperty P) (i : Nat) :
    (refined e i).length+1 < (refined e (i+1)).length := by
  have hle := Nat.succ_le_of_lt (refined_length_strict e (Nat.lt_succ_self i))
  apply lt_of_le_of_ne hle
  intro he
  obtain ⟨k,hk,ht⟩ := repeat_type e hP (i+1)
  have hp := refined_postLeaf_prefix_eq e (Nat.lt_succ_self i)
    (lt_trans (Nat.lt_succ_self i) hk) (fun a ha => ht a (by omega))
  rw [he,List.take_of_length_le le_rfl] at hp
  have hpre : refined e (i+1) <+: refined e k := hp.symm ▸ List.take_prefix _ _
  have hEq := imageLeaf_prefixAntichain (doubled_source e) _ ⟨i+1,rfl⟩ _ ⟨k,rfl⟩ hpre
  have hEq' := refined_injective e hEq
  omega

theorem refined_root_positive : 0 < (refined e 0).length := by
  by_contra! h
  have he : refined e 0 = [] := List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero h)
  have hp : refined e 0 <+: refined e 1 := by rw [he]; exact List.nil_prefix
  have hEq := imageLeaf_prefixAntichain (doubled_source e) _ ⟨0,rfl⟩ _ ⟨1,rfl⟩ hp
  have hEq' := refined_injective e hEq
  omega

theorem refined_signature_cut (n : Nat) :
    CompleteCut (refined e) n (leafCut (refined e) n) := by
  classical
  cases n with
  | zero => simpa [leafCut] using completeCut_zero (refined e)
  | succ n =>
    rw [leafCut_succ]
    apply completeCut_of_tail_prefix
    · intro i hi
      exact Nat.lt_succ_of_le ((refined_length_strict e).monotone (by omega : i ≤ n))
    · intro i hi
      exact Nat.succ_le_of_lt (refined_length_strict e (by omega : n < i))
    · intro j k hj hk hsig
      apply refined_postLeaf_prefix_eq e (by omega) (by omega)
      intro a ha
      let i : Fin (n+1) := ⟨a,by omega⟩
      have h := congrFun hsig i
      have h₁ := congrArg Prod.fst h
      have h₂ := congrArg Prod.snd h
      change decide (wordPrec (refined e a) (refined e j)) =
        decide (wordPrec (refined e a) (refined e k)) at h₁
      change decide (wordPrec (refined e j) (refined e a)) =
        decide (wordPrec (refined e k) (refined e a)) at h₂
      rw [refined_prec e,refined_prec e] at h₁ h₂
      exact ⟨by
        by_cases h : e a < e j <;> by_cases h' : e a < e k <;> simp [h,h'] at h₁ ⊢,
        by
          by_cases h : e j < e a <;> by_cases h' : e k < e a <;> simp [h,h'] at h₂ ⊢⟩

theorem refined_typeComplete (hP : OnePointExtensionProperty P) (n : Nat) :
    TypeComplete (Set.range (refined e)) (leafCut (refined e) n) := by
  constructor
  · rintro ⟨w,⟨i,rfl⟩,he⟩
    cases n with
    | zero =>
      have h := refined_root_positive e
      have h' := (refined_length_strict e).monotone (Nat.zero_le i)
      simp [leafCut] at he
      omega
    | succ n =>
      rw [leafCut_succ] at he
      by_cases hi : i ≤ n
      · have h := (refined_length_strict e).monotone hi
        omega
      · have h := refined_gap e hP n
        have h' := (refined_length_strict e).monotone (by omega : n+1 ≤ i)
        omega
  · apply rootType_card_of_unique _ _ (refined_extension e hP)
    exact uniqueRootTypes_of_completeCut (refined_signature_cut e n)

/-- Actual type-complete base data, not just a finite-level
refinement or a conditional extension property. -/
theorem refined_base (hP : OnePointExtensionProperty P) :
    DiaryBase (refined e) :=
  ⟨refined_length_strict e,imageLeaf_compatible (doubled_source e),
    imageLeaf_diary (doubled_source e),refined_extension e hP,refined_typeComplete e hP⟩

noncomputable def refined_basePoint : Copy (refined e) :=
  basePoint (refined e) (refined_length_strict e) (imageLeaf_fixed (doubled_source e))

theorem exists_typeComplete_base :
    ∃ s : Nat → Word, ∃ X₀ : Copy s, DiaryBase s := by
  exact ⟨refined GenericPoset.enumeration,refined_basePoint GenericPoset.enumeration,
    refined_base GenericPoset.enumeration GenericPoset.extensionProperty⟩

/-- End-to-end existence version of the manuscript's main theorem.
This depends only on the concrete construction and the imported
abstract Ellentuck theorem. -/
theorem exists_poset_diary_ramsey_space :
    ∃ s : Nat → Word, ∃ X₀ : Copy s,
      DiaryBase s ∧ RamseySpace.IsTopologicalRamseySpaceTextbook (S := Sys X₀) := by
  obtain ⟨s,X₀,h⟩ := exists_typeComplete_base
  exact ⟨s,X₀,h,ellentuck_of_compatible_base X₀ h⟩

end PosetDiariesFatTrees.DoubledCode
