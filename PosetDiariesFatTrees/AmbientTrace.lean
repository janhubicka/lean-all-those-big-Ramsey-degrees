import PosetDiariesFatTrees.StepTransport
import PosetDiariesFatTrees.TraceInteresting
import PosetDiariesFatTrees.UnrootedLifting
import PosetDiariesFatTrees.SyncWitnesses

/-! At a copied coordinate the rooted shape map preserves the
literal incidence of parent and child letters. Thus the trace of
an ambient image is obtained from the original trace by insertion
of boring steps. -/
namespace PosetDiariesFatTrees

namespace RootedWord
open SuccessorTree

variable {A : Set Word} [Finite A] [Nonempty A]

theorem absolute_child_mem_iff {l : Nat} (hl : ∀ a ∈ A, a.length = l)
    (S : Set (RootedWord A)) (x : RootedWord A) (c : Letter) (r : Nat)
    (hx : x.tail.length = r) :
    x.absolute ++ [c] ∈ level (absolute '' S) (l+r+1) ↔
      ∃ y ∈ S, child x c ≤ y := by
  constructor
  · rintro ⟨⟨w,⟨y,hy,rfl⟩,hp⟩,_⟩
    rw [← child_absolute] at hp
    exact ⟨y,hy,(absolute_prefix hl _ _).mpr hp⟩
  · rintro ⟨y,hy,hxy⟩
    rw [← child_absolute]
    exact ⟨⟨y.absolute,⟨y,hy,rfl⟩,(absolute_prefix hl _ _).mp hxy⟩,
      by rw [absolute_length hl]; simp [child,hx,Nat.add_assoc]⟩

theorem copied_child_prefix_iff (F : AmbientShape (A := A)) (x y : RootedWord A)
    (c : Letter) :
    child (F x) c ≤ F y ↔ child x c ≤ y := by
  constructor
  · intro h
    have hFx : F x ≤ F y := ((child_cover (F x) c).lt.le).trans h
    have hxy := shape_reflect_prefix F x y hFx
    have hlen := (le_iff.mp h).2.length_le
    have hchildlen : (child (F x) c).tail.length = (F x).tail.length+1 := by simp [child]
    have hlt : x.tail.length < y.tail.length := by
      by_contra! hn
      have h' := (le_iff.mp hxy).2.length_le
      have he := shape_level_eq F (show x.tail.length = y.tail.length by omega)
      omega
    have hcut : cut y x.tail.length = x := cut_eq_at_level hxy rfl
    have hcopy := (shape_copied F y hlt).2
    rw [hcut] at hcopy
    have hpre : (child (F x) c).tail <+: (F y).tail := (le_iff.mp h).2
    have he := letterAt_prefix hpre (i := (F x).tail.length) (by omega)
    change letterAt ((F x).tail ++ [c]) (F x).tail.length =
      letterAt (F y).tail (F x).tail.length at he
    rw [letterAt_append_singleton,hcopy] at he
    rw [he]
    have hh := child_prefix y hlt
    rw [hcut] at hh
    exact hh
  · intro h
    exact (shape_child F x c).trans (F.map_le_of_le h)

noncomputable def copiedLevelIso {l : Nat} (hl : ∀ a ∈ A, a.length = l)
    (F : AmbientShape (A := A)) (hF : F ∈ isometricMaps (A := A))
    (S : Set (RootedWord A)) (hc : PairwiseCompatible (absolute '' S)) (r : Nat) :
    LevelIso (level (absolute '' S) (l+r))
      (level (absolute '' (F '' S)) (l+imageHeight F r)) :=
  cutLevelIso hl F hF S hc r (imageHeight F r) le_rfl
    (fun i hi => imageHeight_mono F hi)

theorem copiedLevelIso_apply {l : Nat} (hl : ∀ a ∈ A, a.length = l)
    (F : AmbientShape (A := A)) (hF : F ∈ isometricMaps (A := A))
    (S : Set (RootedWord A)) (hc : PairwiseCompatible (absolute '' S))
    (r : Nat) (x : rootedLevel S r) :
    ((copiedLevelIso hl F hF S hc r).equiv
      (absoluteLevelEquiv hl S r x)).val = (F x.val).absolute := by
  change (cut (F ((absoluteLevelEquiv hl S r).symm
      (absoluteLevelEquiv hl S r x)).val) (imageHeight F r)).absolute = _
  rw [Equiv.symm_apply_apply]
  have hx := imageHeight_eq F x.val
  rw [x.property.1] at hx
  rw [cut_eq_at_level (le_rfl : F x.val ≤ F x.val) hx.symm]

theorem copiedLevelIso_respectsChildren {l : Nat} (hl : ∀ a ∈ A, a.length = l)
    (F : AmbientShape (A := A)) (hF : F ∈ isometricMaps (A := A))
    (S : Set (RootedWord A)) (hc : PairwiseCompatible (absolute '' S)) (r : Nat) :
    (copiedLevelIso hl F hF S hc r).RespectsChildren := by
  intro u c
  let x := (absoluteLevelEquiv hl S r).symm u
  have hxu : absoluteLevelEquiv hl S r x = u :=
    (absoluteLevelEquiv hl S r).apply_symm_apply u
  rw [← hxu,copiedLevelIso_apply hl F hF S hc r x]
  change x.val.absolute ++ [c] ∈ level (absolute '' S) (l+r+1) ↔
    (F x.val).absolute ++ [c] ∈ level (absolute '' (F '' S)) (l+imageHeight F r+1)
  have hFx := imageHeight_eq F x.val
  rw [x.property.1] at hFx
  rw [absolute_child_mem_iff hl S x.val c r x.property.1,
    absolute_child_mem_iff hl (F '' S) (F x.val) c (imageHeight F r) hFx.symm]
  constructor
  · rintro ⟨y,hy,h⟩
    exact ⟨F y,⟨y,hy,rfl⟩,(copied_child_prefix_iff F _ _ _).mpr h⟩
  · rintro ⟨z,⟨y,hy,rfl⟩,h⟩
    exact ⟨y,hy,(copied_child_prefix_iff F _ _ _).mp h⟩

theorem copied_event {l : Nat} (hl : ∀ a ∈ A, a.length = l)
    (F : AmbientShape (A := A)) (hF : F ∈ isometricMaps (A := A))
    (S : Set (RootedWord A)) (hc : PairwiseCompatible (absolute '' S))
    (r : Nat) (k : DiaryEvent) (hs : k.holds
      (level (absolute '' S) (l+r)) (level (absolute '' S) (l+r+1))) :
    k.holds (level (absolute '' (F '' S)) (l+imageHeight F r))
      (level (absolute '' (F '' S)) (l+imageHeight F r+1)) :=
  (copiedLevelIso hl F hF S hc r).transport_event
    (copiedLevelIso_respectsChildren hl F hF S hc r) k hs

/-- An arbitrary ambient image of a family admitting a literal trace
again admits a trace, with the same events at copied coordinates.
The source trace includes its final leaf-to-empty step. -/
theorem exists_image_trace {l : Nat} (hl : ∀ a ∈ A, a.length = l)
    (F : AmbientShape (A := A)) (hF : F ∈ isometricMaps (A := A))
    (S : Set (RootedWord A)) (hc : PairwiseCompatible (absolute '' S))
    (events : Nat → Option DiaryEvent)
    (hs : ∀ r, traceStep (absolute '' S) (l+r) (events r)) :
    ∃ e : Nat → Option DiaryEvent,
      (∀ j, traceStep (absolute '' (F '' S)) (l+j) (e j)) ∧
      (∀ r, e (imageHeight F r) = events r) ∧
      (∀ j, (∀ r, imageHeight F r ≠ j) → e j = none) := by
  classical
  let e (j : Nat) : Option DiaryEvent :=
    if h : ∃ r, imageHeight F r = j then events (Classical.choose h) else none
  have hcopied (r : Nat) : e (imageHeight F r) = events r := by
    have hex : ∃ i, imageHeight F i = imageHeight F r := ⟨r,rfl⟩
    change (if h : ∃ i, imageHeight F i = imageHeight F r
      then events (Classical.choose h) else none) = _
    rw [dif_pos hex,(imageHeight_mono F).injective (Classical.choose_spec hex)]
  have hskip (j : Nat) (h : ∀ r, imageHeight F r ≠ j) : e j = none := by
    have hn : ¬ ∃ r, imageHeight F r = j := fun ⟨r,hr⟩ => h r hr
    simp [e,hn]
  refine ⟨e,?_,hcopied,hskip⟩
  intro j
  by_cases h : ∃ r, imageHeight F r = j
  · obtain ⟨r,rfl⟩ := h
    rw [hcopied]
    have ht := hs r
    cases he : events r with
    | none =>
      rw [he] at ht
      exact fun hi => ht ((copied_interesting_iff hl F hF S hc r).mp hi)
    | some k =>
      rw [he] at ht
      exact copied_event hl F hF S hc r k ht
  · have hn : ∀ r, imageHeight F r ≠ j := fun r hr => h ⟨r,hr⟩
    rw [hskip j hn]
    exact skipped_not_interesting hl F hF S hc j hn

end RootedWord
end PosetDiariesFatTrees
