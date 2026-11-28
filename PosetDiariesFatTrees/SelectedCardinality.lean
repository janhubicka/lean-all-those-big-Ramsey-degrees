import PosetDiariesFatTrees.SynchronisedBoundaries

/-! Cardinality accounting at selected cuts. Source and target leaf
events have exactly the same count, by the interval estimates and the
antichain axiom. The endpoint cardinalities then give the same count
of splitting events. -/
namespace PosetDiariesFatTrees

theorem countEvents_zero_of {events : Nat → Option DiaryEvent}
    {k : DiaryEvent} {a m : Nat}
    (h : ∀ j, a ≤ j → j < a+m → events j ≠ some k) :
    countEvents events k a m = 0 := by
  induction m with
  | zero => rfl
  | succ m ih =>
    have he := h (a+m) (by omega) (by omega)
    change countEvents events k a m + eventWeight (events (a+m)) k = 0
    rw [ih (fun j hj hj' => h j hj (by omega))]
    simp [eventWeight,he]

theorem countEvents_one_of {events : Nat → Option DiaryEvent}
    {k : DiaryEvent} {a m j : Nat}
    (haj : a ≤ j) (hjm : j < a+m) (hj : events j = some k)
    (huniq : ∀ i, a ≤ i → i < a+m → events i = some k → i = j) :
    countEvents events k a m = 1 := by
  induction m with
  | zero => omega
  | succ m ih =>
    change countEvents events k a m + eventWeight (events (a+m)) k = 1
    by_cases he : j = a+m
    · have hzero : countEvents events k a m = 0 := by
        apply countEvents_zero_of
        intro i hi hi' hei
        have h := huniq i hi (by omega) hei
        omega
      rw [hzero,← he,hj]
      simp [eventWeight]
    · have hjm' : j < a+m := by omega
      have hc := ih hjm' (fun i hi hi' hei => huniq i hi (by omega) hei)
      have hn : events (a+m) ≠ some k := by
        intro h
        exact he (huniq (a+m) (by omega) (by omega) h).symm
      rw [hc]
      simp [eventWeight,hn]

theorem exists_event_of_pos_count {events : Nat → Option DiaryEvent}
    {k : DiaryEvent} {a m : Nat} (h : 0 < countEvents events k a m) :
    ∃ j, a ≤ j ∧ j < a+m ∧ events j = some k := by
  classical
  by_contra! hn
  have he := countEvents_zero_of hn
  omega

namespace RootedWord
open SuccessorTree
variable {A : Set Word} [Finite A] [Nonempty A]

namespace Synchronised

variable {l : Nat} (D : Synchronised A l)

/-- All target leaves in the selected interval come from source
leaves on the left source level. -/
theorem selectedLeafSet_eq (S : Set (RootedWord A)) (n : Nat) :
    {w | w ∈ D.J '' S ∧ D.N (3*n) ≤ w.length ∧
      w.length < D.N (3*(n+1))} =
    D.J '' {x ∈ S | x.tail.length = n} := by
  ext w
  constructor
  · rintro ⟨⟨x,hx,rfl⟩,ha,hb⟩
    exact ⟨x,⟨hx,(D.J_in_interval_iff x n).mp ⟨ha,hb⟩⟩,rfl⟩
  · rintro ⟨x,⟨hx,hn⟩,rfl⟩
    exact ⟨⟨x,hx,rfl⟩,(D.J_in_interval_iff x n).mpr hn⟩

theorem selected_leaf_count (hl : ∀ a ∈ A, a.length = l)
    (S : Set (RootedWord A)) (ha : PrefixAntichain (absolute '' S))
    (ha' : PrefixAntichain (D.J '' S)) (n : Nat)
    (source : Option DiaryEvent)
    (hs : traceStep (absolute '' S) (l+n) source)
    (events : Nat → Option DiaryEvent)
    (ht : ∀ i, D.N (3*n) ≤ i → i < D.N (3*(n+1)) →
      traceStep (D.J '' S) i (events i)) :
    countEvents events .leaf (D.N (3*n)) (D.N (3*(n+1))-D.N (3*n)) =
      eventWeight source .leaf := by
  classical
  let a := D.N (3*n)
  let b := D.N (3*(n+1))
  have hab : a ≤ b := D.selectedCut_le (Nat.le_succ n)
  have he : a+(b-a) = b := by omega
  change countEvents events .leaf a (b-a) = _
  by_cases hleaf : source = some .leaf
  · have h := hs
    rw [hleaf] at h
    obtain ⟨w,hw⟩ := leafEvent_unique_leaf ha
      (show leafEvent (level (absolute '' S) (l+n))
        (level (absolute '' S) (l+n+1)) from h)
    have hw' : w ∈ {u | u ∈ absolute '' S ∧ u.length = l+n} := by
      rw [hw]
      exact Set.mem_singleton_iff.mpr rfl
    obtain ⟨⟨x,hx,rfl⟩,hxn⟩ := hw'
    have hxlen : x.tail.length = n := by rw [absolute_length hl] at hxn; omega
    let j := (D.J x).length
    have hj := (D.J_in_interval_iff x n).mpr hxlen
    have hjleaf : events j = some .leaf :=
      (traceStep_leaf_iff ha' (ht j hj.1 hj.2)).mpr ⟨D.J x,⟨x,hx,rfl⟩,rfl⟩
    rw [eventWeight,if_pos hleaf]
    apply countEvents_one_of hj.1 (by rw [he]; exact hj.2) hjleaf
    intro i hi hib hei
    have hib' : i < b := by rwa [he] at hib
    obtain ⟨u,hu,hui⟩ := (traceStep_leaf_iff ha' (ht i hi hib')).mp hei
    obtain ⟨y,hy,rfl⟩ := hu
    have hyn := (D.J_in_interval_iff y n).mp
      ⟨by rw [hui]; exact hi,by rw [hui]; exact hib'⟩
    have hym : y.absolute ∈ {u | u ∈ absolute '' S ∧ u.length = l+n} :=
      ⟨⟨y,hy,rfl⟩,by rw [absolute_length hl,hyn]⟩
    rw [hw] at hym
    have hxy := absolute_injective hl (Set.mem_singleton_iff.mp hym)
    subst y
    exact hui.symm
  · rw [eventWeight,if_neg hleaf]
    apply countEvents_zero_of
    intro i hi hib hei
    have hib' : i < b := by rwa [he] at hib
    obtain ⟨u,hu,hui⟩ := (traceStep_leaf_iff ha' (ht i hi hib')).mp hei
    obtain ⟨x,hx,rfl⟩ := hu
    have hxn := (D.J_in_interval_iff x n).mp
      ⟨by rw [hui]; exact hi,by rw [hui]; exact hib'⟩
    exact hleaf ((traceStep_leaf_iff ha hs).mpr
      ⟨x.absolute,⟨x,hx,rfl⟩,by rw [absolute_length hl,hxn]⟩)

theorem selected_split_count (hl : ∀ a ∈ A, a.length = l)
    (S : Set (RootedWord A)) (hc : PairwiseCompatible (absolute '' S))
    (ha : PrefixAntichain (absolute '' S)) (ha' : PrefixAntichain (D.J '' S))
    (n : Nat) (source : Option DiaryEvent)
    (hs : traceStep (absolute '' S) (l+n) source)
    (events : Nat → Option DiaryEvent)
    (ht : ∀ i, D.N (3*n) ≤ i → i < D.N (3*(n+1)) →
      traceStep (D.J '' S) i (events i)) :
    countEvents events .split (D.N (3*n)) (D.N (3*(n+1))-D.N (3*n)) =
      eventWeight source .split := by
  let a := D.N (3*n)
  let b := D.N (3*(n+1))
  have hab : a ≤ b := D.selectedCut_le (Nat.le_succ n)
  have he : a+(b-a) = b := by omega
  have htarget := interval_card_balance (D.J '' S) events a (b-a)
    (fun i hi hib => ht i hi (by rwa [he] at hib))
  rw [he] at htarget
  have hsource := traceStep_card hs
  have hleft := Set.ncard_congr' (D.selectedLevelIso hl S hc n).equiv
  have hright := Set.ncard_congr' (D.selectedLevelIso hl S hc (n+1)).equiv
  have hleaf := D.selected_leaf_count hl S ha ha' n source hs events ht
  change (level (D.J '' S) b).ncard + countEvents events .leaf a (b-a) =
      (level (D.J '' S) a).ncard + countEvents events .split a (b-a) at htarget
  change countEvents events .leaf a (b-a) = eventWeight source .leaf at hleaf
  rw [hleaf,← hleft,← hright] at htarget
  have hsource' : (level (absolute '' S) (l+(n+1))).ncard +
      eventWeight source .leaf = (level (absolute '' S) (l+n)).ncard +
        eventWeight source .split := by simpa only [Nat.add_assoc] using hsource
  change countEvents events .split a (b-a) = _
  omega

end Synchronised
end RootedWord
end PosetDiariesFatTrees
