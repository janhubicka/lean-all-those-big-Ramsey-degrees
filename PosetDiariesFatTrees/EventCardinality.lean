import PosetDiariesFatTrees.BoringLevels

/-! Cardinality accounting for all four diary events and boring levels.
The leaf case uses actual antichain leaves, not a formal negative
cardinality increment. The interval balance is over natural numbers
and works also when the final level is empty. -/
namespace PosetDiariesFatTrees

theorem appendBy_injOn {B : Set Word} {n : Nat}
    (hB : ∀ u ∈ B, u.length = n) (f : Word → Letter) :
    Set.InjOn (fun u : Word => u ++ [f u]) B := by
  intro u hu v hv he
  exact (List.append_inj he ((hB u hu).trans (hB v hv).symm)).1

theorem appendBy_ncard {B : Set Word} {n : Nat}
    (hB : ∀ u ∈ B, u.length = n) (f : Word → Letter) :
    (appendBy B f).ncard = B.ncard :=
  (appendBy_injOn hB f).ncard_image

theorem leafEvent_card {S : Set Word} {n : Nat}
    (h : leafEvent (level S n) (level S (n+1))) :
    (level S (n+1)).ncard + 1 = (level S n).ncard := by
  obtain ⟨w,hw,_,he⟩ := h
  rw [he,appendBy_ncard (fun u hu => hu.1.2)]
  exact Set.ncard_sdiff_singleton_add_one hw (Set.toFinite _)

theorem splitEvent_card {S : Set Word} {n : Nat}
    (h : splitEvent (level S n) (level S (n+1))) :
    (level S (n+1)).ncard = (level S n).ncard + 1 := by
  classical
  obtain ⟨w,hw,he⟩ := h
  let B := level S n \ {w}
  let C := appendBy B (splitLetter w)
  have hB (u : Word) (hu : u ∈ B) : u.length = n := hu.1.2
  have hCB : C.ncard = B.ncard := appendBy_ncard hB _
  have hBw : B.ncard + 1 = (level S n).ncard :=
    Set.ncard_sdiff_singleton_add_one hw (Set.toFinite _)
  have hn (c : Letter) : w ++ [c] ∉ C := by
    rintro ⟨u,hu,heq⟩
    have hlen := (hB u hu).trans hw.2.symm
    have h' := (List.append_inj heq hlen).1
    exact hu.2 (Set.mem_singleton_iff.mpr h')
  have hne : w ++ [1 : Letter] ≠ w ++ [2 : Letter] := by
    intro h
    have heq := (List.append_inj h (rfl : w.length = w.length)).2
    exact (by decide : (1 : Letter) ≠ 2) (List.singleton_inj.mp heq)
  have hC : C.Finite := ((Set.toFinite (level S n)).subset Set.sdiff_subset).image _
  have hpair : Disjoint C ({w ++ [1],w ++ [2]} : Set Word) := by
    rw [Set.disjoint_left]
    intro u hu hv
    rcases Set.mem_insert_iff.mp hv with heq | heq
    · subst u
      exact hn 1 hu
    · have h' : u = w ++ [2] := Set.mem_singleton_iff.mp heq
      subst u
      exact hn 2 hu
  rw [he]
  change (C ∪ {w ++ [1],w ++ [2]}).ncard = _
  rw [Set.ncard_union_eq hpair hC ((Set.finite_singleton _).insert _),
    Set.ncard_pair hne,hCB]
  omega

theorem newPerpEvent_card {S : Set Word} {n : Nat}
    (h : newPerpEvent (level S n) (level S (n+1))) :
    (level S (n+1)).ncard = (level S n).ncard := by
  obtain ⟨v,hv,w,hw,_,_,_,he⟩ := h
  rw [he,appendBy_ncard (fun u hu => hu.2)]

theorem newPrecEvent_card {S : Set Word} {n : Nat}
    (h : newPrecEvent (level S n) (level S (n+1))) :
    (level S (n+1)).ncard = (level S n).ncard := by
  obtain ⟨v,hv,w,hw,_,_,_,_,he⟩ := h
  rw [he,appendBy_ncard (fun u hu => hu.2)]

theorem boring_card {S : Set Word} {n : Nat} (h : ¬ Interesting S n) :
    (level S (n+1)).ncard = (level S n).ncard := by
  classical
  have he : Nonempty (LevelIso (level S n) (level S (n+1))) := by
    by_contra hn
    exact h (Or.inl hn)
  obtain ⟨e⟩ := he
  exact (Set.ncard_congr' e.equiv).symm

def PrefixAntichain (S : Set Word) : Prop :=
  ∀ u ∈ S, ∀ v ∈ S, u <+: v → u = v

/-- An actual prefix at a level is a leaf iff it has no child,
for an antichain of leaves. -/
theorem leaf_iff_no_child {S : Set Word} (ha : PrefixAntichain S)
    {n : Nat} {u : Word} (hu : u ∈ level S n) :
    u ∈ S ↔ ¬ ∃ v ∈ level S (n+1), u <+: v := by
  constructor
  · intro h
    rintro ⟨v,⟨⟨w,hw,hvw⟩,hv⟩,huv⟩
    have he := ha u h w hw (huv.trans hvw)
    have h₁ := hvw.length_le
    have h₂ := congrArg List.length he
    have h₃ := hu.2
    omega
  · intro h
    obtain ⟨⟨w,hw,huw⟩,hlen⟩ := hu
    have hle := huw.length_le
    by_cases hn : w.length ≤ n
    · have he := huw.eq_of_length_le (by omega)
      rwa [he]
    · exfalso
      refine h ⟨w.take (n+1),⟨⟨w,hw,List.take_prefix _ _⟩,
        by simp [show n+1 ≤ w.length by omega]⟩,?_⟩
      apply List.prefix_of_prefix_length_le huw (List.take_prefix _ _)
      simp [hlen,show n+1 ≤ w.length by omega]

theorem appendBy_has_child {S : Set Word} {n : Nat} {B : Set Word}
    (f : Word → Letter) (h : appendBy B f ⊆ level S (n+1))
    {u : Word} (hu : u ∈ B) :
    ∃ v ∈ level S (n+1), u <+: v :=
  ⟨u ++ [f u],h ⟨u,hu,rfl⟩,List.prefix_append _ _⟩

/-- The omitted vertex of a leaf event is exactly the unique actual
leaf at that level. -/
theorem leafEvent_unique_leaf {S : Set Word} (ha : PrefixAntichain S)
    {n : Nat} (h : leafEvent (level S n) (level S (n+1))) :
    ∃ w, {u | u ∈ S ∧ u.length = n} = {w} := by
  obtain ⟨w,hw,_,he⟩ := h
  have hno : ¬ ∃ v ∈ level S (n+1), w <+: v := by
    rintro ⟨v,hv,hwp⟩
    rw [he] at hv
    obtain ⟨u,hu,rfl⟩ := hv
    have h' := List.prefix_of_prefix_length_le hwp (List.prefix_append _ _)
      (by rw [hw.2,hu.1.2])
    have hwu := h'.eq_of_length (hw.2.trans hu.1.2.symm)
    exact hu.2 (Set.mem_singleton_iff.mpr hwu.symm)
  have hwS := (leaf_iff_no_child ha hw).mpr hno
  refine ⟨w,?_⟩
  ext u
  constructor
  · rintro ⟨hu,hlen⟩
    by_cases hn : u = w
    · exact Set.mem_singleton_iff.mpr hn
    · have huL : u ∈ level S n := ⟨⟨u,hu,List.prefix_rfl⟩,hlen⟩
      have hu' : u ∈ level S n \ {w} := ⟨huL,fun he => hn (Set.mem_singleton_iff.mp he)⟩
      have hno' := (leaf_iff_no_child ha huL).mp hu
      apply False.elim
      exact hno' (appendBy_has_child (fun _ => 1) (by rw [he]; exact Set.Subset.rfl) hu')
  · intro hu
    have he' := Set.mem_singleton_iff.mp hu
    subst u
    exact ⟨hwS,hw.2⟩

theorem no_leaf_of_appendBy {S : Set Word} (ha : PrefixAntichain S)
    {n : Nat} (f : Word → Letter) (h : appendBy (level S n) f ⊆ level S (n+1)) :
    ¬ ∃ w ∈ S, w.length = n := by
  rintro ⟨w,hw,hlen⟩
  have hwL : w ∈ level S n := ⟨⟨w,hw,List.prefix_rfl⟩,hlen⟩
  exact (leaf_iff_no_child ha hwL).mp hw (appendBy_has_child f h hwL)

theorem splitEvent_no_leaf {S : Set Word} (ha : PrefixAntichain S)
    {n : Nat} (h : splitEvent (level S n) (level S (n+1))) :
    ¬ ∃ w ∈ S, w.length = n := by
  obtain ⟨w,hw,he⟩ := h
  rintro ⟨u,hu,hlen⟩
  have huL : u ∈ level S n := ⟨⟨u,hu,List.prefix_rfl⟩,hlen⟩
  apply (leaf_iff_no_child ha huL).mp hu
  by_cases h' : u = w
  · subst u
    refine ⟨w ++ [1],?_ ,List.prefix_append _ _⟩
    rw [he]
    exact Or.inr (by simp)
  · have hu' : u ∈ level S n \ {w} := ⟨huL,fun he => h' (Set.mem_singleton_iff.mp he)⟩
    exact appendBy_has_child (splitLetter w) (by rw [he]; exact Set.subset_union_left) hu'

/-- A trace step: none denotes an uninteresting level, and some e
denotes the literal diary transition e. -/
def traceStep (S : Set Word) (n : Nat) : Option DiaryEvent → Prop
  | none => ¬ Interesting S n
  | some e => e.holds (level S n) (level S (n+1))

def eventWeight (e : Option DiaryEvent) (k : DiaryEvent) : Nat :=
  if e = some k then 1 else 0

theorem traceStep_card {S : Set Word} {n : Nat} {e : Option DiaryEvent}
    (h : traceStep S n e) :
    (level S (n+1)).ncard + eventWeight e .leaf =
      (level S n).ncard + eventWeight e .split := by
  cases e with
  | none => simpa [traceStep,eventWeight] using boring_card (show ¬ Interesting S n from h)
  | some e =>
    cases e with
    | leaf => simpa [eventWeight] using leafEvent_card (show leafEvent _ _ from h)
    | split => simpa [eventWeight] using splitEvent_card (show splitEvent _ _ from h)
    | newPerp => simpa [eventWeight] using newPerpEvent_card (show newPerpEvent _ _ from h)
    | newPrec => simpa [eventWeight] using newPrecEvent_card (show newPrecEvent _ _ from h)

theorem traceStep_leaf_iff {S : Set Word} (ha : PrefixAntichain S)
    {n : Nat} {e : Option DiaryEvent} (h : traceStep S n e) :
    e = some .leaf ↔ ∃ w ∈ S, w.length = n := by
  cases e with
  | none =>
    have hn : ¬ ∃ w ∈ S, w.length = n := fun he => h (Or.inr (Or.inr he))
    simp [hn]
  | some e =>
    cases e with
    | leaf =>
      obtain ⟨w,hw⟩ := leafEvent_unique_leaf ha (show leafEvent _ _ from h)
      have hw' : w ∈ {u | u ∈ S ∧ u.length = n} := by rw [hw]; simp
      exact ⟨fun _ => ⟨w,hw'.1,hw'.2⟩,fun _ => rfl⟩
    | split =>
      have hn := splitEvent_no_leaf ha (show splitEvent _ _ from h)
      simp [hn]
    | newPerp =>
      obtain ⟨v,hv,w,hw,_,_,_,he⟩ := (show newPerpEvent _ _ from h)
      have hn := no_leaf_of_appendBy ha (perpLetter v w) (by rw [he]; exact Set.Subset.rfl)
      simp [hn]
    | newPrec =>
      obtain ⟨v,hv,w,hw,_,_,_,_,he⟩ := (show newPrecEvent _ _ from h)
      have hn := no_leaf_of_appendBy ha (precLetter v w) (by rw [he]; exact Set.Subset.rfl)
      simp [hn]

def countEvents (events : Nat → Option DiaryEvent) (e : DiaryEvent) (a : Nat) : Nat → Nat
  | 0 => 0
  | m+1 => countEvents events e a m + eventWeight (events (a+m)) e

/-- Exact balance on [a,a+m), retaining the cardinality of the final
prefix level and the number of leaves deleted on the left. -/
theorem interval_card_balance (S : Set Word) (events : Nat → Option DiaryEvent)
    (a m : Nat) (h : ∀ n, a ≤ n → n < a+m → traceStep S n (events n)) :
    (level S (a+m)).ncard + countEvents events .leaf a m =
      (level S a).ncard + countEvents events .split a m := by
  induction m with
  | zero => simp [countEvents]
  | succ m ih =>
    have he := traceStep_card (h (a+m) (by omega) (by omega))
    have hb := ih (fun n hn hn' => h n hn (by omega))
    change (level S (a+m+1)).ncard + (countEvents events .leaf a m +
      eventWeight (events (a+m)) .leaf) =
        (level S a).ncard + (countEvents events .split a m +
          eventWeight (events (a+m)) .split)
    omega

end PosetDiariesFatTrees
