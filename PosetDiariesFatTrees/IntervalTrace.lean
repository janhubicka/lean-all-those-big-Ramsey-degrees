import PosetDiariesFatTrees.SelectedCardinality
import PosetDiariesFatTrees.TraceInteresting

/-! Turn the three independent event counts into a count of retained
coordinates. No identification of the kind or letters of the unique
relation event is assumed here. -/
namespace PosetDiariesFatTrees

theorem countEvents_pos_of {events : Nat → Option DiaryEvent}
    {k : DiaryEvent} {a m j : Nat}
    (haj : a ≤ j) (hjm : j < a+m) (hj : events j = some k) :
    0 < countEvents events k a m := by
  induction m with
  | zero => omega
  | succ m ih =>
    change 0 < countEvents events k a m + eventWeight (events (a+m)) k
    by_cases h : j = a+m
    · rw [← h,hj]
      simp [eventWeight]
    · have hp := ih (by omega)
      omega

theorem countEvents_two_of {events : Nat → Option DiaryEvent}
    {k : DiaryEvent} {a m i j : Nat}
    (hai : a ≤ i) (hij : i < j) (hjm : j < a+m)
    (hi : events i = some k) (hj : events j = some k) :
    2 ≤ countEvents events k a m := by
  induction m with
  | zero => omega
  | succ m ih =>
    change 2 ≤ countEvents events k a m + eventWeight (events (a+m)) k
    by_cases h : j = a+m
    · rw [← h,hj]
      have hp := countEvents_pos_of (m := m) hai (by omega : i < a+m) hi
      simp only [eventWeight,if_pos rfl]
      omega
    · have hp := ih (by omega)
      omega

theorem countEvents_unique_of_one {events : Nat → Option DiaryEvent}
    {k : DiaryEvent} {a m : Nat} (h : countEvents events k a m = 1) :
    ∃! j, a ≤ j ∧ j < a+m ∧ events j = some k := by
  obtain ⟨j,haj,hjm,hj⟩ := exists_event_of_pos_count (by omega :
    0 < countEvents events k a m)
  refine ⟨j,⟨haj,hjm,hj⟩,?_⟩
  intro i hi
  rcases lt_trichotomy i j with hlt | he | hlt
  · have hh := countEvents_two_of hi.1 hlt hjm hi.2.2 hj
    omega
  · exact he
  · have hh := countEvents_two_of haj hlt hi.2.1 hj hi.2.2
    omega

/-- For an interval whose leaf and split counts are those of one
source step, the relation-event count determines the exact number
of non-boring steps. The two relation kinds are grouped here. -/
theorem interval_nonboring_count (events : Nat → Option DiaryEvent)
    (source : Option DiaryEvent) (a m : Nat)
    (hL : countEvents events .leaf a m = eventWeight source .leaf)
    (hS : countEvents events .split a m = eventWeight source .split)
    (hR : (source = some .newPerp ∨ source = some .newPrec) →
      ∃! i, a ≤ i ∧ i < a+m ∧
        (events i = some .newPerp ∨ events i = some .newPrec))
    (hN : source ≠ some .newPerp ∧ source ≠ some .newPrec →
      ∀ i, a ≤ i → i < a+m →
        events i ≠ some .newPerp ∧ events i ≠ some .newPrec) :
    (source = none → ∀ i, a ≤ i → i < a+m → events i = none) ∧
    (source ≠ none → ∃! i, a ≤ i ∧ i < a+m ∧ events i ≠ none) := by
  classical
  have zeroL (h : source ≠ some .leaf) (i : Nat) (ha : a ≤ i)
      (hb : i < a+m) : events i ≠ some .leaf := by
    intro hi
    have hp := countEvents_pos_of ha hb hi
    rw [hL,eventWeight,if_neg h] at hp
    omega
  have zeroS (h : source ≠ some .split) (i : Nat) (ha : a ≤ i)
      (hb : i < a+m) : events i ≠ some .split := by
    intro hi
    have hp := countEvents_pos_of ha hb hi
    rw [hS,eventWeight,if_neg h] at hp
    omega
  have classify (i : Nat) (hi : events i ≠ none) :
      events i = some .leaf ∨ events i = some .split ∨
      events i = some .newPerp ∨ events i = some .newPrec := by
    cases he : events i with
    | none => exact False.elim (hi he)
    | some e => cases e <;> simp [he]
  constructor
  · intro hn i ha hb
    subst source
    by_contra hi
    rcases classify i hi with h | h | h | h
    · exact zeroL (by decide) i ha hb h
    · exact zeroS (by decide) i ha hb h
    · exact (hN (by decide) i ha hb).1 h
    · exact (hN (by decide) i ha hb).2 h
  · intro hn
    cases source with
    | none => exact False.elim (hn rfl)
    | some e =>
      cases e with
      | leaf =>
        have hc : countEvents events .leaf a m = 1 := by
          rw [hL]; simp [eventWeight]
        obtain ⟨j,hj,huniq⟩ := countEvents_unique_of_one hc
        refine ⟨j,⟨hj.1,hj.2.1,by rw [hj.2.2]; decide⟩,?_⟩
        intro i hi
        rcases classify i hi.2.2 with h | h | h | h
        · exact huniq i ⟨hi.1,hi.2.1,h⟩
        · exact False.elim (zeroS (by decide) i hi.1 hi.2.1 h)
        · exact False.elim ((hN (by decide) i hi.1 hi.2.1).1 h)
        · exact False.elim ((hN (by decide) i hi.1 hi.2.1).2 h)
      | split =>
        have hc : countEvents events .split a m = 1 := by
          rw [hS]; simp [eventWeight]
        obtain ⟨j,hj,huniq⟩ := countEvents_unique_of_one hc
        refine ⟨j,⟨hj.1,hj.2.1,by rw [hj.2.2]; decide⟩,?_⟩
        intro i hi
        rcases classify i hi.2.2 with h | h | h | h
        · exact False.elim (zeroL (by decide) i hi.1 hi.2.1 h)
        · exact huniq i ⟨hi.1,hi.2.1,h⟩
        · exact False.elim ((hN (by decide) i hi.1 hi.2.1).1 h)
        · exact False.elim ((hN (by decide) i hi.1 hi.2.1).2 h)
      | newPerp =>
        obtain ⟨j,hj,huniq⟩ := hR (Or.inl rfl)
        refine ⟨j,⟨hj.1,hj.2.1,?_⟩,?_⟩
        · rcases hj.2.2 with h | h <;> rw [h] <;> decide
        · intro i hi
          rcases classify i hi.2.2 with h | h | h | h
          · exact False.elim (zeroL (by decide) i hi.1 hi.2.1 h)
          · exact False.elim (zeroS (by decide) i hi.1 hi.2.1 h)
          · exact huniq i ⟨hi.1,hi.2.1,Or.inl h⟩
          · exact huniq i ⟨hi.1,hi.2.1,Or.inr h⟩
      | newPrec =>
        obtain ⟨j,hj,huniq⟩ := hR (Or.inr rfl)
        refine ⟨j,⟨hj.1,hj.2.1,?_⟩,?_⟩
        · rcases hj.2.2 with h | h <;> rw [h] <;> decide
        · intro i hi
          rcases classify i hi.2.2 with h | h | h | h
          · exact False.elim (zeroL (by decide) i hi.1 hi.2.1 h)
          · exact False.elim (zeroS (by decide) i hi.1 hi.2.1 h)
          · exact huniq i ⟨hi.1,hi.2.1,Or.inl h⟩
          · exact huniq i ⟨hi.1,hi.2.1,Or.inr h⟩

namespace RootedWord.Synchronised

variable {A : Set Word} [Finite A] [Nonempty A]
variable {l : Nat} (D : Synchronised A l)

/-- A selected interval has exactly one interesting level for a
non-boring source transition and none for a boring one. The theorem
uses the literal source and target trace hypotheses. -/
theorem selected_interesting_count (hl : ∀ a ∈ A, a.length = l)
    (S : Set (RootedWord A)) (hc : PairwiseCompatible (absolute '' S))
    (ha : PrefixAntichain (absolute '' S)) (ha' : PrefixAntichain (D.J '' S))
    (n : Nat) (source : Option DiaryEvent)
    (hs : traceStep (absolute '' S) (l+n) source)
    (events : Nat → Option DiaryEvent)
    (ht : ∀ i, D.N (3*n) ≤ i → i < D.N (3*(n+1)) →
      traceStep (D.J '' S) i (events i)) :
    (source = none → ∀ i, D.N (3*n) ≤ i → i < D.N (3*(n+1)) →
      ¬ Interesting (D.J '' S) i) ∧
    (source ≠ none → ∃! i, D.N (3*n) ≤ i ∧ i < D.N (3*(n+1)) ∧
      Interesting (D.J '' S) i) := by
  let a := D.N (3*n)
  let b := D.N (3*(n+1))
  have hab : a ≤ b := D.selectedCut_le (Nat.le_succ n)
  have he : a+(b-a) = b := by omega
  have hL := D.selected_leaf_count hl S ha ha' n source hs events ht
  have hS := D.selected_split_count hl S hc ha ha' n source hs events ht
  obtain ⟨hR,hN⟩ := D.selected_relation_count hl S hc ha ha' n source hs events ht
  change countEvents events .leaf a (b-a) = _ at hL
  change countEvents events .split a (b-a) = _ at hS
  have hh := interval_nonboring_count events source a (b-a) hL hS
    (by rw [he]; exact hR) (by rw [he]; exact hN)
  rw [he] at hh
  constructor
  · intro hs i hi hib
    exact fun h => (traceStep_interesting_iff (D.image_family_compatible S)
      (ht i hi hib)).mp h (hh.1 hs i hi hib)
  · intro hs
    obtain ⟨j,hj,huniq⟩ := hh.2 hs
    refine ⟨j,⟨hj.1,hj.2.1,(traceStep_interesting_iff
      (D.image_family_compatible S) (ht j hj.1 hj.2.1)).mpr hj.2.2⟩,?_⟩
    intro i hi
    exact huniq i ⟨hi.1,hi.2.1,(traceStep_interesting_iff
      (D.image_family_compatible S) (ht i hi.1 hi.2.1)).mp hi.2.2⟩

end RootedWord.Synchronised
end PosetDiariesFatTrees
