import PosetDiariesFatTrees.RootTypes
import PosetDiariesFatTrees.CopyHereditary

/-! Connect the type-complete base as stated in the paper to the
comparison-signature cut interface used by the closedness proof.
The one-point extension property is transported to every copy
by the actual coded-order isomorphism. -/
namespace PosetDiariesFatTrees

namespace OneType

theorem extensionProperty_of_orderIso {P Q : Type*} [PartialOrder P] [PartialOrder Q]
    (e : P ≃o Q) (hP : OnePointExtensionProperty P) :
    OnePointExtensionProperty Q := by
  intro W hW t
  letI : Finite W := hW.to_subtype
  let g : W ↪o P :=
    ⟨⟨fun x => e.symm x.val,fun a b h =>
      Subtype.ext (e.symm.injective h)⟩,
      fun {_ _} => e.symm.le_iff_le⟩
  obtain ⟨x,hx,hrel⟩ := realize_over_embedding hP t g
  refine ⟨e x,?_,?_⟩
  · intro he
    exact hx ⟨⟨e x,he⟩,e.symm_apply_apply x⟩
  · intro a
    have h := hrel a
    have hl : g a < x ↔ a.val < e x := by
      change e.symm a.val < x ↔ a.val < e x
      have he := e.lt_iff_lt (x := e.symm a.val) (y := x)
      rw [e.apply_symm_apply] at he
      exact he.symm
    have hu : x < g a ↔ e x < a.val := by
      change x < e.symm a.val ↔ e x < a.val
      have he := e.lt_iff_lt (x := x) (y := e.symm a.val)
      rw [e.apply_symm_apply] at he
      exact he.symm
    exact ⟨h.1.trans hl,h.2.trans hu⟩

end OneType

namespace CodedPoset
open CopySpace

open scoped PosetDiariesFatTrees.CodedOrder

def TypeComplete (Y : Set Word) (c : Nat) : Prop :=
  (¬ ∃ w ∈ Y, w.length = c) ∧
    (level Y c).ncard = Nat.card (OneType (shortLeaves Y c))

/-- Recover the exact CompleteCut signature interface from the
manuscript's cardinality condition and the position of the cut. -/
theorem completeCut_of_unique {y : Nat → Word} {n c : Nat}
    (h₁ : ∀ i < n, (y i).length < c)
    (h₂ : ∀ i, n ≤ i → c ≤ (y i).length)
    (huniq : UniqueRootTypes (Set.range y) c) : CompleteCut y n c := by
  classical
  refine ⟨h₁,h₂,?_⟩
  intro p q he
  apply Subtype.ext
  apply huniq p.val p.property q.val q.property
  rintro w ⟨⟨i,rfl⟩,hw⟩
  have hi : i < n := by
    by_contra! hn
    exact (not_lt_of_ge (h₂ i hn)) hw
  let j : Fin n := ⟨i,hi⟩
  have hs := congrFun he j
  have hl := congrArg Prod.fst hs
  have hu := congrArg Prod.snd hs
  change decide (wordPrec (y i) p.val) = decide (wordPrec (y i) q.val) at hl
  change decide (wordPrec p.val (y i)) = decide (wordPrec q.val (y i)) at hu
  exact ⟨by
    by_cases h : wordPrec (y i) p.val <;>
      by_cases h' : wordPrec (y i) q.val <;> simp [h,h'] at hl ⊢,
    by
      by_cases h : wordPrec p.val (y i) <;>
        by_cases h' : wordPrec q.val (y i) <;> simp [h,h'] at hu ⊢⟩

theorem completeCut_of_typeComplete {s : Nat → Word}
    (hs : StrictMono (fun i => (s i).length))
    (hP : OneType.OnePointExtensionProperty (Set.range s))
    (n : Nat) (h : TypeComplete (Set.range s) (leafCut s n)) :
    CompleteCut s n (leafCut s n) := by
  cases n with
  | zero => simpa [leafCut] using completeCut_zero s
  | succ n =>
    have huniq := (uniqueRootTypes_iff_card _ _ hP).mpr h.2
    apply completeCut_of_unique _ _ huniq
    · intro i hi
      rw [leafCut_succ]
      exact Nat.lt_succ_of_le (hs.monotone (by omega : i ≤ n))
    · intro i hi
      rw [leafCut_succ]
      exact Nat.succ_le_of_lt (hs (by omega : n < i))

theorem copy_orderIso_exists {s : Nat → Word}
    (hs : StrictMono (fun i => (s i).length))
    (hc : PairwiseCompatible (Set.range s)) (X : Copy s) :
    ∃ e : (Set.range s) ≃o (Set.range X.val),
      ∀ i, (e ⟨s i,⟨i,rfl⟩⟩).val = X.val i := by
  have hs' : Function.Injective s := fun i j h =>
    hs.injective (congrArg List.length h)
  have hx' : Function.Injective X.val := fun i j h =>
    X.property.1.injective (congrArg List.length h)
  let e₁ := Equiv.ofInjective s hs'
  let e₂ := Equiv.ofInjective X.val hx'
  let e := e₁.symm.trans e₂
  have he (i : Nat) : e ⟨s i,⟨i,rfl⟩⟩ = ⟨X.val i,⟨i,rfl⟩⟩ := by
    change e₂ (e₁.symm (e₁ i)) = e₂ i
    rw [Equiv.symm_apply_apply]
  have hprec := copy_preservesPrec hc X
  let E : (Set.range s) ≃o (Set.range X.val) :=
    { toEquiv := e
      map_rel_iff' := by
        intro a b
        obtain ⟨i,hi⟩ := a.property
        obtain ⟨j,hj⟩ := b.property
        have ha : a = ⟨s i,⟨i,rfl⟩⟩ := Subtype.ext hi.symm
        have hb : b = ⟨s j,⟨j,rfl⟩⟩ := Subtype.ext hj.symm
        rw [ha,hb,he i,he j]
        change wordLE (X.val i) (X.val j) ↔ wordLE (s i) (s j)
        unfold wordLE
        have hEq : X.val i = X.val j ↔ s i = s j :=
          ⟨fun h => congrArg s (hx' h),fun h => congrArg X.val (hs' h)⟩
        exact or_congr hEq (hprec i j).symm }
  refine ⟨E,?_⟩
  intro i
  exact congrArg Subtype.val (he i)

theorem copy_extensionProperty {s : Nat → Word}
    (hs : StrictMono (fun i => (s i).length))
    (hc : PairwiseCompatible (Set.range s))
    (hP : OneType.OnePointExtensionProperty (Set.range s)) (X : Copy s) :
    OneType.OnePointExtensionProperty (Set.range X.val) := by
  obtain ⟨e,_⟩ := copy_orderIso_exists hs hc X
  exact OneType.extensionProperty_of_orderIso e hP

theorem copy_typeComplete {s : Nat → Word}
    (hs : StrictMono (fun i => (s i).length))
    (hc : PairwiseCompatible (Set.range s))
    (hP : OneType.OnePointExtensionProperty (Set.range s))
    (hbase : ∀ n, TypeComplete (Set.range s) (leafCut s n))
    (X : Copy s) (n : Nat) :
    TypeComplete (Set.range X.val) (leafCut X.val n) := by
  have hPX := copy_extensionProperty hs hc hP X
  have hcut (k : Nat) (_ : k ≠ 0) : CompleteCut s k (leafCut s k) :=
    completeCut_of_typeComplete hs hP k (hbase k)
  have hgap (i : Nat) : (s i).length+1 < (s (i+1)).length := by
    have hle := Nat.succ_le_of_lt (hs (Nat.lt_succ_self i))
    apply lt_of_le_of_ne hle
    intro he
    exact (hbase (i+1)).1 ⟨s (i+1),⟨i+1,rfl⟩,by rw [leafCut_succ]; exact he.symm⟩
  cases n with
  | zero =>
    have hroot : 0 < (s 0).length := by
      by_contra! h
      have hz : (s 0).length = 0 := by omega
      exact (hbase 0).1 ⟨s 0,⟨0,rfl⟩,by simpa [leafCut] using hz⟩
    constructor
    · simpa [leafCut] using copy_root_no_leaf hc hroot X
    · apply rootType_card_of_unique _ _ hPX
      apply uniqueRootTypes_of_completeCut
      simpa [leafCut] using completeCut_zero X.val
  | succ n =>
    refine ⟨no_leaf_at_completeCut hc hgap X n,?_⟩
    apply rootType_card_of_unique _ _ hPX
    apply uniqueRootTypes_of_completeCut
    exact completeCut_copy hs hc hcut X (n+1) (by omega)

end CodedPoset
end PosetDiariesFatTrees
