import PosetDiariesFatTrees.SynchronisedLevels
import PosetDiariesFatTrees.SourceBoundary

/-! Discharge the two geometric hypotheses of interval_relation_count
for the selected cuts of a synchronised forest. All identifications
are via natural ancestors, including leaves terminating in the interval. -/
namespace PosetDiariesFatTrees

theorem related_symm' {u v : Word} (h : related u v) : related v u := by
  rcases h with h | h | h
  · exact Or.inr (Or.inl h)
  · exact Or.inl h
  · exact Or.inr (Or.inr ⟨h.2,h.1⟩)

theorem resolved_of_related_ne {B : Set Word} (hc : PairwiseCompatible B)
    {u v : Word} (hu : u ∈ B) (hv : v ∈ B) (hlen : u.length = v.length)
    (hne : u ≠ v) (hr : related u v) : Resolved u v := by
  rcases lexLT_trichotomy u v with h | h | h
  · exact (resolved_iff_related_distinct hlen h (hc u hu v hv h)).mpr hr
  · exact False.elim (hne h)
  · exact (resolved_comm v u).mp
      ((resolved_iff_related_distinct hlen.symm h (hc v hv u hu h)).mpr
        (related_symm' hr))

/-- At a leaf transition the actual terminating word is related to
every other node. Identifying the omitted vertex uses the prefix
antichain axiom, not a choice of the leaf event's witness. -/
theorem leafEvent_resolved {S : Set Word} (ha : PrefixAntichain S)
    (hc : PairwiseCompatible S) {n : Nat}
    (h : leafEvent (level S n) (level S (n+1)))
    {u v : Word} (hu : u ∈ S) (hlen : u.length = n)
    (hv : v ∈ level S n) (hne : u ≠ v) : Resolved u v := by
  obtain ⟨w,hw,hrel,he⟩ := h
  have huL : u ∈ level S n := ⟨⟨u,hu,List.prefix_rfl⟩,hlen⟩
  have huw : u = w := by
    by_contra hn
    have hum : u ∈ level S n \ {w} := ⟨huL,fun h' => hn (Set.mem_singleton_iff.mp h')⟩
    have hchild : ∃ z ∈ level S (n+1), u <+: z := by
      refine ⟨u ++ [1],?_,List.prefix_append _ _⟩
      rw [he]
      exact ⟨u,hum,rfl⟩
    exact (leaf_iff_no_child ha huL).mp hu hchild
  subst w
  exact resolved_of_related_ne (compatible_level hc n) huL hv
    (hlen.trans hv.2.symm) hne (hrel v hv hne.symm)

namespace RootedWord
open SuccessorTree

variable {A : Set Word} [Finite A] [Nonempty A]
variable {l : Nat} (D : Synchronised A l)

namespace Synchronised

/-- The selected level isomorphism is exactly the selected-prefix
map on a source node, expressed in absolute coordinates. -/
theorem selectedLevelIso_apply (hl : ∀ a ∈ A, a.length = l) (S : Set (RootedWord A))
    (hc : PairwiseCompatible (absolute '' S)) (n : Nat)
    (x : rootedLevel S n) :
    ((D.selectedLevelIso hl S hc n).equiv
      (absoluteLevelEquiv hl S n x)).val = D.mu x.val := by
  change D.mu ((absoluteLevelEquiv hl S n).symm
    (absoluteLevelEquiv hl S n x)).val = D.mu x.val
  rw [Equiv.symm_apply_apply]

theorem selectedCut_le {n m : Nat} (hnm : n ≤ m) :
    D.N (3*n) ≤ D.N (3*m) :=
  D.mono.monotone (Nat.mul_le_mul_left 3 hnm)

theorem image_family_compatible (S : Set (RootedWord A)) :
    PairwiseCompatible (D.J '' S) := by
  intro u hu v hv h
  obtain ⟨x,hx,rfl⟩ := hu
  obtain ⟨y,hy,rfl⟩ := hv
  exact D.range_compatible _ ⟨tripleFun x,rfl⟩ _ ⟨tripleFun y,rfl⟩ h

theorem take_J_at (x : RootedWord A) {n : Nat}
    (hn : n ≤ x.tail.length) :
    (D.J x).take (D.N (3*n)) = D.mu (cut x n) := by
  have hpre := D.mu_prefix_J (cut x n) x (cut_le x n)
  have he := List.prefix_iff_eq_take.mp hpre
  rw [D.mu_length,cut_length x hn] at he
  exact he.symm

theorem take_mu_at (x : RootedWord A) {n : Nat}
    (hn : n ≤ x.tail.length) :
    (D.mu x).take (D.N (3*n)) = D.mu (cut x n) := by
  have hpre := D.mu_prefix (cut x n) x (cut_le x n)
  have he := List.prefix_iff_eq_take.mp hpre
  rw [D.mu_length,cut_length x hn] at he
  exact he.symm

/-- Commutation of the natural ancestor maps at any two selected
cuts, not just consecutive ones. -/
theorem selectedLevelIso_ancestor (hl : ∀ a ∈ A, a.length = l) (S : Set (RootedWord A))
    (hc : PairwiseCompatible (absolute '' S)) {n m : Nat} (hnm : n ≤ m)
    (x : level (absolute '' S) (l+m)) :
    levelAncestor (D.J '' S) (D.N (3*n)) (D.N (3*m))
      (D.selectedCut_le hnm) ((D.selectedLevelIso hl S hc m).equiv x) =
    (D.selectedLevelIso hl S hc n).equiv
      (levelAncestor (absolute '' S) (l+n) (l+m) (by omega) x) := by
  let z := (absoluteLevelEquiv hl S m).symm x
  have hz : z.val.tail.length = m := z.property.1
  have hzx : absoluteLevelEquiv hl S m z = x :=
    (absoluteLevelEquiv hl S m).apply_symm_apply x
  let p : rootedLevel S n := ⟨cut z.val n,by
    obtain ⟨_,y,hy,hzy⟩ := z.property
    exact ⟨cut_length z.val (by omega),y,hy,(cut_le z.val n).trans hzy⟩⟩
  have hp : levelAncestor (absolute '' S) (l+n) (l+m) (by omega) x =
      absoluteLevelEquiv hl S n p := by
    apply Subtype.ext
    change x.val.take (l+n) = (cut z.val n).absolute
    have he : z.val.absolute = x.val := congrArg Subtype.val hzx
    rw [← he,cut_absolute hl]
  rw [hp,← hzx]
  apply Subtype.ext
  change (((D.selectedLevelIso hl S hc m).equiv
      (absoluteLevelEquiv hl S m z)).val).take (D.N (3*n)) =
    ((D.selectedLevelIso hl S hc n).equiv (absoluteLevelEquiv hl S n p)).val
  rw [D.selectedLevelIso_apply hl S hc m z,D.selectedLevelIso_apply hl S hc n p]
  exact D.take_mu_at z.val (by omega)

/-- The leaves in a selected interval are exactly the images of the
leaves at its source level. -/
theorem J_in_interval_iff (x : RootedWord A) (n : Nat) :
    (D.N (3*n) ≤ (D.J x).length ∧
      (D.J x).length < D.N (3*(n+1))) ↔ x.tail.length = n := by
  have h := D.J_length_bounds x
  constructor
  · intro he
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · have ht := D.mono.monotone
        (show 3*x.tail.length+1 ≤ 3*n by omega)
      omega
    · have ht := D.selectedCut_le (show n+1 ≤ x.tail.length by omega)
      omega
  · intro he
    rw [he] at h
    exact ⟨h.1,h.2.trans_le (D.mono.monotone (by omega))⟩

theorem J_preimage_long {v : Word} {x : RootedWord A} {n : Nat}
    (hpre : v <+: D.J x) (hv : D.N (3*n) ≤ v.length) :
    n ≤ x.tail.length := by
  by_contra! hn
  have h := (D.J_length_bounds x).2
  have h' := D.mono.monotone (show 3*x.tail.length+1 ≤ 3*n by omega)
  have hp := hpre.length_le
  omega

/-- At an interior leaf in a selected interval, the source word is
an actual leaf at the left source level, and every other terminal
word has a distinct source ancestor at that level. -/
theorem selectedInteriorLeavesResolved (hl : ∀ a ∈ A, a.length = l) (S : Set (RootedWord A))
    (hc : PairwiseCompatible (absolute '' S))
    (ha : PrefixAntichain (absolute '' S))
    (ha' : PrefixAntichain (D.J '' S))
    (n : Nat) (source : Option DiaryEvent)
    (hs : traceStep (absolute '' S) (l+n) source) :
    InteriorLeavesResolved (D.J '' S) (D.N (3*n)) (D.N (3*(n+1))) := by
  classical
  intro u hu hua hub v hv hva hne
  have hu' : u ∈ D.J '' S := by
    rcases hu with hu | hu
    · exact False.elim (by have h := hu.2; omega)
    · exact hu.1
  obtain ⟨x,hx,rfl⟩ := hu'
  have hxn : x.tail.length = n :=
    (D.J_in_interval_iff x n).mp ⟨hua.le,hub⟩
  obtain ⟨w,hw,hvw⟩ := terminal_prefix hv
  obtain ⟨y,hy,rfl⟩ := hw
  have hyn : n ≤ y.tail.length := D.J_preimage_long hvw hva.le
  let q := cut y n
  have hqn : q.tail.length = n := cut_length y hyn
  have hqy : q ≤ y := cut_le y n
  have hneq : x.absolute ≠ q.absolute := by
    intro he
    have he' : x = q := absolute_injective hl he
    have hxy : x ≤ y := by rw [he']; exact hqy
    have hyx : x.absolute = y.absolute :=
      ha _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩ ((absolute_prefix hl _ _).mp hxy)
    have he'' := absolute_injective hl hyx
    subst y
    rcases hv with hv | hv
    · have hh := hvw.length_le
      have hh' := hv.2
      omega
    · exact hne ((ha' _ hv.1 _ ⟨x,hx,rfl⟩ hvw).symm)
  have hleaf : source = some .leaf :=
    (traceStep_leaf_iff ha hs).mpr
      ⟨x.absolute,⟨x,hx,rfl⟩,by rw [absolute_length hl,hxn]⟩
  have hs' : leafEvent (level (absolute '' S) (l+n))
      (level (absolute '' S) (l+n+1)) := by
    rw [hleaf] at hs
    simpa only [traceStep,DiaryEvent.holds] using hs
  let X : rootedLevel S n := ⟨x,hxn,x,hx,le_rfl⟩
  let Q : rootedLevel S n := ⟨q,hqn,y,hy,hqy⟩
  let e := D.selectedLevelIso hl S hc n
  have hr : Resolved x.absolute q.absolute :=
    leafEvent_resolved ha hc hs' ⟨x,hx,rfl⟩
      (by rw [absolute_length hl,hxn])
      (absoluteLevelEquiv hl S n Q).property hneq
  have hr' := (levelIso_resolved e (fun u hu => hu.2) (fun u hu => hu.2)
    (compatible_level hc _) (compatible_level (D.image_family_compatible S) _)
    (absoluteLevelEquiv hl S n X) (absoluteLevelEquiv hl S n Q)).mpr hr
  change Resolved ((D.selectedLevelIso hl S hc n).equiv
      (absoluteLevelEquiv hl S n X)).val
    ((D.selectedLevelIso hl S hc n).equiv (absoluteLevelEquiv hl S n Q)).val at hr'
  rw [D.selectedLevelIso_apply hl S hc n X,D.selectedLevelIso_apply hl S hc n Q] at hr'
  have hu_eq : (D.J x).take (D.N (3*n)) = D.mu x := by
    change (D.J x).take (D.N (3*n)) = (D.J x).take (D.N (3*x.tail.length))
    rw [hxn]
  have hv_eq : v.take (D.N (3*n)) = D.mu q := by
    have htake := congrArg (fun z : Word => z.take (D.N (3*n)))
      (List.prefix_iff_eq_take.mp hvw)
    rw [List.take_take,Nat.min_eq_left hva.le] at htake
    exact htake.trans (D.take_J_at y hyn)
  rw [hu_eq,hv_eq]
  exact hr'

/-- The relation-event count for a selected interval with no
remaining abstract ancestor or interior-leaf premise. The trace
premises describe the actual source and target steps; establishing
these traces from diary representation is a separate task. -/
theorem selected_relation_count (hl : ∀ a ∈ A, a.length = l) (S : Set (RootedWord A))
    (hc : PairwiseCompatible (absolute '' S))
    (ha : PrefixAntichain (absolute '' S))
    (ha' : PrefixAntichain (D.J '' S))
    (n : Nat) (source : Option DiaryEvent)
    (hs : traceStep (absolute '' S) (l+n) source)
    (events : Nat → Option DiaryEvent)
    (ht : ∀ i, D.N (3*n) ≤ i → i < D.N (3*(n+1)) →
      traceStep (D.J '' S) i (events i)) :
    ((source = some .newPerp ∨ source = some .newPrec) →
      ∃! i : Nat, D.N (3*n) ≤ i ∧ i < D.N (3*(n+1)) ∧
        (events i = some .newPerp ∨ events i = some .newPrec)) ∧
    (source ≠ some .newPerp ∧ source ≠ some .newPrec →
      ∀ i, D.N (3*n) ≤ i → i < D.N (3*(n+1)) →
        events i ≠ some .newPerp ∧ events i ≠ some .newPrec) := by
  have hb := D.selectedCut_le (Nat.le_succ n)
  exact interval_relation_count hb hc (D.image_family_compatible S)
    (D.selectedLevelIso hl S hc n) (D.selectedLevelIso hl S hc (n+1))
    (D.selectedLevelIso_ancestor hl S hc (Nat.le_succ n))
    (D.selectedInteriorLeavesResolved hl S hc ha ha' n source hs)
    source hs events ht

end Synchronised
end RootedWord
end PosetDiariesFatTrees
