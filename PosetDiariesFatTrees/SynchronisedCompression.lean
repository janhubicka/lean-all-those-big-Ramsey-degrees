import PosetDiariesFatTrees.BoringIntervals
import PosetDiariesFatTrees.StepRigidity
import PosetDiariesFatTrees.IntervalTrace
import PosetDiariesFatTrees.TraceCompression
import PosetDiariesFatTrees.DiaryTrace

/-! The selected cuts now recover the actual letters of the compressed
words. The last interval is handled at each individual leaf, without
any finite/infinite case distinction. -/
namespace PosetDiariesFatTrees.RootedWord

variable {A : Set Word} [Finite A] [Nonempty A]
namespace Synchronised
variable {l : Nat} (D : Synchronised A l)

theorem J_injective (hl : ∀ a ∈ A, a.length = l) :
    Function.Injective D.J := by
  intro x y h
  have he : (D.J x).length = (D.J y).length := congrArg List.length h
  have hx := D.J_length_bounds x
  have hy := D.J_length_bounds y
  have hxy : x.tail.length = y.tail.length := by
    by_contra hn
    rcases lt_or_gt_of_ne hn with ht | ht
    · have hb := D.mono.monotone (show 3*x.tail.length+1 ≤ 3*y.tail.length by omega)
      omega
    · have hb := D.mono.monotone (show 3*y.tail.length+1 ≤ 3*x.tail.length by omega)
      omega
  apply D.mu_injective_on_level hl x y hxy
  change (D.J x).take (D.N (3*x.tail.length)) =
    (D.J y).take (D.N (3*y.tail.length))
  rw [h,hxy]

/-- The actual child corresponding to a source node at a selected
cut preserves its appended letter at the sole interesting step. -/
theorem selected_interval_letter (hl : ∀ a ∈ A, a.length = l)
    (S : Set (RootedWord A)) (hc : PairwiseCompatible (absolute '' S))
    (n q : Nat) (ha : D.N (3*n) ≤ q) (hb : q < D.N (3*(n+1)))
    (hpre : ∀ i, D.N (3*n) ≤ i → i < q → ¬ Interesting (D.J '' S) i)
    (hpost : ∀ i, q+1 ≤ i → i < D.N (3*(n+1)) → ¬ Interesting (D.J '' S) i)
    (k k' : DiaryEvent)
    (hs : traceStep (absolute '' S) (l+n) (some k))
    (ht : traceStep (D.J '' S) q (some k'))
    (x : RootedWord A) (hx : x ∈ S) (hn : n < x.tail.length) :
    letterAt x.absolute (l+n) = letterAt (D.J x) q := by
  let e := D.selectedLevelIso hl S hc n
  let f := D.selectedLevelIso hl S hc (n+1)
  have hcomm (y : level (absolute '' S) (l+n+1)) :
      levelAncestor (D.J '' S) (D.N (3*n)) (D.N (3*(n+1)))
        (D.selectedCut_le (Nat.le_succ n)) (f.equiv y) = e.equiv (levelParent (absolute '' S) (l+n) y) := by
    exact D.selectedLevelIso_ancestor hl S hc (Nat.le_succ n) y
  obtain ⟨E,F,_,hF,hEF⟩ :=
    isolate_interesting_step ha hb hpre hpost e f hcomm
  let z : rootedLevel S (n+1) :=
    ⟨cut x (n+1),cut_length x (by omega),x,hx,cut_le x _⟩
  let y := absoluteLevelEquiv hl S (n+1) z
  have hy : y.val = x.absolute.take (l+n+1) := by
    change (cut x (n+1)).absolute = _
    simp only [cut_absolute hl,Nat.add_assoc]
  have hFy : (F.equiv y).val = (D.J x).take (q+1) := by
    rw [hF y]
    change ((f.equiv y).val).take (q+1) = _
    have he : (f.equiv y).val = D.mu (cut x (n+1)) :=
      D.selectedLevelIso_apply hl S hc (n+1) z
    rw [he,← D.take_J_at x (show n+1 ≤ x.tail.length by omega),
      List.take_take,Nat.min_eq_left (Nat.succ_le_of_lt hb)]
  have hleft : y.val <+: x.absolute := by rw [hy]; exact List.take_prefix _ _
  have hright : (F.equiv y).val <+: D.J x := by rw [hFy]; exact List.take_prefix _ _
  have hletter := diary_step_letters hc (D.image_family_compatible S) E F hEF k k' hs ht y
  exact (letterAt_prefix hleft (by rw [y.property.2]; omega)).symm.trans
    (hletter.trans (letterAt_prefix hright (by rw [(F.equiv y).property.2]; omega)))

/-- Relative shape equality for every word of a synchronised family
admitting literal traces. Neither the source nor target need be a
literal diary. All event-counting hypotheses are discharged here. -/
theorem selected_relativeShape (hl : ∀ a ∈ A, a.length = l)
    (S : Set (RootedWord A)) (hc : PairwiseCompatible (absolute '' S))
    (ha : PrefixAntichain (absolute '' S)) (ha' : PrefixAntichain (D.J '' S))
    (source events : Nat → Option DiaryEvent)
    (hs : ∀ i, traceStep (absolute '' S) (l+i) (source i))
    (ht : ∀ i, traceStep (D.J '' S) i (events i))
    (x : RootedWord A) (hx : x ∈ S) :
    relativeShape (absolute '' S) l x.absolute =
      relativeShape (D.J '' S) l (D.J x) := by
  let N (i : Nat) := D.N (3*i)
  have hmono : StrictMono N := fun i j hij =>
    D.mono (by omega)
  have hzero : N 0 = l := D.zero
  have hlen := absolute_length hl x
  have hroot : x.absolute.take l = (D.J x).take l := by
    have h1 := List.prefix_iff_eq_take.mp
      (show x.root.val <+: x.absolute from List.prefix_append _ _)
    have h2 := List.prefix_iff_eq_take.mp (D.root_prefix (tripleFun x))
    change x.root.val = (D.J x).take x.root.val.length at h2
    rw [hl x.root.val x.root.property] at h1 h2
    exact h1.symm.trans h2
  have hJ := (D.J_in_interval_iff x x.tail.length).mpr rfl
  have hcount (i : Nat) :=
    D.selected_interesting_count hl S hc ha ha' i (source i) (hs i) events
      (fun j _ _ => ht j)
  have htarget := D.image_family_compatible S
  have hdiff : x.absolute.length-l = x.tail.length := by omega
  apply compression_of_selected_intervals (absolute '' S) (D.J '' S) l
    x.absolute (D.J x) N hzero hmono hroot (by omega)
  · rw [hdiff]
    exact hJ.1
  · intro i hi
    have hii : i < x.tail.length := by omega
    have hiff := traceStep_interesting_iff hc (hs i)
    constructor
    · intro hboring
      have he : source i = none := by
        by_contra hne
        exact hboring (hiff.mpr hne)
      exact (hcount i).1 he
    · intro hI
      have hne := hiff.mp hI
      obtain ⟨q,hq,hu⟩ := (hcount i).2 hne
      have hsource : ∃ k, source i = some k := by
        cases he : source i with
        | none => exact False.elim (hne he)
        | some k => exact ⟨k,rfl⟩
      have hqne := (traceStep_interesting_iff htarget (ht q)).mp hq.2.2
      have hevent : ∃ k, events q = some k := by
        cases he : events q with
        | none => exact False.elim (hqne he)
        | some k => exact ⟨k,rfl⟩
      obtain ⟨k,hk⟩ := hsource
      obtain ⟨k',hk'⟩ := hevent
      have hstep := hs i
      rw [hk] at hstep
      have hstep' := ht q
      rw [hk'] at hstep'
      refine ⟨q,hq.1,hq.2.1,hq.2.2,fun j hj hj' hI' => hu j ⟨hj,hj',hI'⟩,?_⟩
      refine D.selected_interval_letter hl S hc i q hq.1 hq.2.1 ?_ ?_ k k' hstep hstep' x hx hii
      · intro j hj hj' hjI
        have he := hu j ⟨hj,lt_trans hj' hq.2.1,hjI⟩
        omega
      · intro j hj hj' hjI
        have he := hu j ⟨by omega,hj',hjI⟩
        omega
  · rw [hdiff]
    have hleaf : Interesting (absolute '' S) (l+x.tail.length) := by
      rw [← hlen]
      exact leaf_interesting ⟨x,hx,rfl⟩
    have hne := (traceStep_interesting_iff hc (hs x.tail.length)).mp hleaf
    obtain ⟨q,hq,hu⟩ := (hcount x.tail.length).2 hne
    have hJleaf : Interesting (D.J '' S) (D.J x).length :=
      leaf_interesting ⟨x,hx,rfl⟩
    have hq' := hu (D.J x).length ⟨hJ.1,hJ.2,hJleaf⟩
    intro j hj hj' hjI
    have he := hu j ⟨hj,lt_trans hj' hJ.2,hjI⟩
    omega

end Synchronised

/-- Rooted synchronization through the exact relative-compression
conclusion, with the cited literal-subdiary result as an explicit
premise. Source trace existence is the local transition hypothesis
of the manuscript. A single J works for every such source family. -/
theorem exists_rooted_compression {l : Nat} (hl : ∀ a ∈ A, a.length = l)
    (Y : Set Word) (hcY : PairwiseCompatible Y) (haY : PrefixAntichain Y)
    (hY : IsDiary (shapeType Y))
    (hsub : ∀ D : Set Word, PairwiseCompatible D → IsDiary D → ∀ B : Set Word, B ⊆ D → IsDiary (shapeType B))
    (f : RootedWord A → Word) (hf : Function.Injective f)
    (hfY : ∀ x, f x ∈ Y)
    (hprec : ∀ x y, wordPrec (f x) (f y) ↔ wordPrec x.absolute y.absolute)
    (hroot : ∀ x, x.root.val <+: f x) :
    ∃ J : RootedWord A → Word, Function.Injective J ∧
      (∀ x y, wordPrec (J x) (J y) ↔ wordPrec x.absolute y.absolute) ∧
      (∀ x, ∃ y : RootedWord A, y.root = x.root ∧ J x = f y) ∧
      ∀ (S : Set (RootedWord A)), PairwiseCompatible (absolute '' S) →
        PrefixAntichain (absolute '' S) →
        (∃ source : Nat → Option DiaryEvent,
          ∀ i, traceStep (absolute '' S) (l+i) (source i)) →
        ∀ x ∈ S, relativeShape (absolute '' S) l x.absolute =
          relativeShape (J '' S) l (J x) := by
  have hcompat : PairwiseCompatible (Set.range f) := by
    intro u hu v hv h
    obtain ⟨x,rfl⟩ := hu
    obtain ⟨y,rfl⟩ := hv
    exact hcY _ (hfY x) _ (hfY y) h
  obtain ⟨D,hD⟩ := exists_synchronised hl f hf hprec hroot hcompat
  have hJ (x : RootedWord A) : ∃ y : RootedWord A,
      y.root = x.root ∧ D.J x = f y := hD (tripleFun x)
  refine ⟨D.J,D.J_injective hl,D.J_prec_iff hl,hJ,?_⟩
  intro S hc ha htrace x hx
  have hsubset : D.J '' S ⊆ Y := by
    rintro w ⟨z,hz,rfl⟩
    obtain ⟨y,_,he⟩ := hJ z
    rw [he]
    exact hfY y
  have ha' : PrefixAntichain (D.J '' S) :=
    fun u hu v hv hp => haY u (hsubset hu) v (hsubset hv) hp
  obtain ⟨source,hs⟩ := htrace
  obtain ⟨events,ht⟩ := exists_trace_of_subset_diary_type hsub hcY hY hsubset
  exact D.selected_relativeShape hl S hc ha ha' source events hs ht x hx

end PosetDiariesFatTrees.RootedWord
