import PosetDiariesFatTrees.EventPairEffects
import PosetDiariesFatTrees.EventCardinality

/-! Complete the local no-new-relation statements and the interval
criterion. A pair that resolves between the endpoints must resolve at
a new-relation event. Together with RelationEvents this gives both
directions of the accounting, including intervals containing leaves. -/
namespace PosetDiariesFatTrees

theorem resolved_comm (u v : Word) : Resolved u v ↔ Resolved v u := by
  unfold Resolved
  tauto

theorem wordDelta_take_of_min_le (u v : Word) {k : Nat}
    (hk : min u.length v.length ≤ k) :
    wordDelta (u.take k) (v.take k) = wordDelta u v := by
  apply Nat.le_antisymm (wordDelta_take_le _ _ _)
  rw [← wordDelta_take_common u v rfl]
  exact wordDelta_prefix_le (take_prefix_mono u hk) (take_prefix_mono v hk)

theorem resolved_take_of_min_le (u v : Word) {k : Nat}
    (hk : min u.length v.length ≤ k) :
    Resolved (u.take k) (v.take k) ↔ Resolved u v := by
  have hk' : min v.length u.length ≤ k := by rwa [min_comm]
  simp only [Resolved,wordDelta_take_of_min_le u v hk,
    wordDelta_take_of_min_le v u hk']

/-- Leaves already ending before the left boundary cannot contribute
a newly resolved pair. -/
theorem newlyResolved_long {S : Set Word} {a b : Nat}
    (hab : a ≤ b) {p : Word × Word} (hp : p ∈ newlyResolvedPairs S a b) :
    a < p.1.length ∧ a < p.2.length := by
  obtain ⟨_,_,_,hn,hr⟩ := hp
  have h : a < min p.1.length p.2.length := by
    by_contra! h
    exact hn ((resolved_take_of_min_le _ _ h).mpr
      ((resolved_take_of_min_le _ _ (h.trans hab)).mp hr))
  exact ⟨lt_of_lt_of_le h (min_le_left _ _),lt_of_lt_of_le h (min_le_right _ _)⟩

def SplitLabel (w x : Word) (a : Letter) : Prop :=
  (x = w ∧ (a = 1 ∨ a = 2)) ∨
    (x ≠ w ∧ a = splitLetter w x)

theorem splitLabel_letters {w x : Word} {a : Letter} (h : SplitLabel w x a) :
    a = 1 ∨ a = 2 := by
  classical
  rcases h with ⟨_,h⟩ | ⟨_,rfl⟩
  · exact h
  · unfold splitLetter
    split_ifs <;> simp

theorem splitLabel_two {w x : Word} {a : Letter} (h : SplitLabel w x a)
    (ha : a = 2) : ¬ lexLT x w := by
  classical
  rcases h with ⟨rfl,_⟩ | ⟨_,he⟩
  · exact fun h' => lexLT_ne h' rfl
  · intro h'
    rw [he,splitLetter,if_pos h'] at ha
    exact (by decide : (1 : Letter) ≠ 2) ha

theorem splitLabel_one {w x : Word} {a : Letter} (h : SplitLabel w x a)
    (ha : a = 1) : ¬ lexLT w x := by
  classical
  rcases h with ⟨rfl,_⟩ | ⟨_,he⟩
  · exact fun h' => lexLT_ne h' rfl
  · intro h'
    rw [he,splitLetter,if_neg (lexLT_asymm h')] at ha
    exact (by decide : (2 : Letter) ≠ 1) ha

theorem splitLabel_mono {w x y : Word} {a b : Letter}
    (hxy : lexLT x y) (ha : SplitLabel w x a) (hb : SplitLabel w y b) :
    a.val ≤ b.val := by
  rcases splitLabel_letters ha with ha' | ha' <;>
    rcases splitLabel_letters hb with hb' | hb'
  · simp [ha',hb']
  · norm_num [ha',hb']
  · have hx := splitLabel_two ha ha'
    have hy := splitLabel_one hb hb'
    exfalso
    rcases lexLT_trichotomy x w with h | h | h
    · exact hx h
    · rw [h] at hxy
      exact hy hxy
    · exact hy (lexLT_trans h hxy)
  · simp [ha',hb']

theorem splitLabel_no_new {w x y : Word} {a b : Letter}
    (hlen : x.length = y.length)
    (hc : (lexLT x y → compatible x y) ∧ (lexLT y x → compatible y x))
    (ha : SplitLabel w x a) (hb : SplitLabel w y b)
    (hn : ¬ Resolved x y) :
    ¬ Resolved (x ++ [a]) (y ++ [b]) := by
  classical
  rcases lexLT_trichotomy x y with h | h | h
  · have hr : ¬ related x y :=
      fun h' => hn ((resolved_iff_related_distinct hlen h (hc.1 h)).mpr h')
    intro hnew
    rcases (resolved_append_unrelated_iff hlen h (hc.1 h) hr a b).mp hnew with hi | hi
    · exact (not_lt_of_ge (splitLabel_mono h ha hb)) hi
    · rcases splitLabel_letters ha with he | he
      · exact (by decide : (0 : Letter) ≠ 1) (hi.1.symm.trans he)
      · exact (by decide : (0 : Letter) ≠ 2) (hi.1.symm.trans he)
  · subst y
    unfold Resolved
    rw [wordDelta_append_letter rfl,wordDelta_append_letter rfl,wordDelta_self]
    rcases splitLabel_letters ha with h | h <;>
      rcases splitLabel_letters hb with h' | h' <;>
      simp [h,h']
  · have hr : ¬ related y x := fun h' =>
      hn ((resolved_comm y x).mp
        ((resolved_iff_related_distinct hlen.symm h (hc.2 h)).mpr h'))
    intro hnew
    have hnew' := (resolved_comm _ _).mp hnew
    rcases (resolved_append_unrelated_iff hlen.symm h (hc.2 h) hr b a).mp hnew' with hi | hi
    · exact (not_lt_of_ge (splitLabel_mono h hb ha)) hi
    · rcases splitLabel_letters hb with he | he
      · exact (by decide : (0 : Letter) ≠ 1) (hi.1.symm.trans he)
      · exact (by decide : (0 : Letter) ≠ 2) (hi.1.symm.trans he)

theorem split_child_data {S : Set Word} {n : Nat} {w : Word}
    (hw : w ∈ level S n)
    (he : level S (n+1) =
      appendBy (level S n \ {w}) (splitLetter w) ∪ {w ++ [1],w ++ [2]})
    (x : level S (n+1)) :
    ∃ a : Letter, SplitLabel w (x.val.take n) a ∧ x.val = x.val.take n ++ [a] := by
  have hsub : level S (n+1) ⊆ appendBy (level S n \\ {w}) (splitLetter w) ∪ {w ++ [1],w ++ [2]} := he.le
  have hx := hsub x.property
  rcases hx with hx | hx
  · obtain ⟨u,hu,heq⟩ := hx
    have ht : x.val.take n = u := by
      rw [← heq,← hu.1.2,List.take_append_of_le_length le_rfl,List.take_of_length_le le_rfl]
    refine ⟨splitLetter w u,?_,?_⟩
    · rw [ht]
      exact Or.inr ⟨fun h => hu.2 (Set.mem_singleton_iff.mpr h),rfl⟩
    · rw [ht]
      exact heq.symm
  · rcases Set.mem_insert_iff.mp hx with hx | hx
    · have ht : x.val.take n = w := by
        rw [hx,← hw.2,List.take_append_of_le_length le_rfl,List.take_of_length_le le_rfl]
      refine ⟨1,?_,?_⟩
      · rw [ht]
        exact Or.inl ⟨rfl,Or.inl rfl⟩
      · rw [ht]
        exact hx
    · have hx' : x.val = w ++ [2] := Set.mem_singleton_iff.mp hx
      have ht : x.val.take n = w := by
        rw [hx',← hw.2,List.take_append_of_le_length le_rfl,List.take_of_length_le le_rfl]
      refine ⟨2,?_,?_⟩
      · rw [ht]
        exact Or.inl ⟨rfl,Or.inr rfl⟩
      · rw [ht]
        exact hx'

theorem splitEvent_no_new {S : Set Word} (hc : PairwiseCompatible S) {n : Nat}
    (h : splitEvent (level S n) (level S (n+1))) (x y : level S (n+1)) :
    Resolved x.val y.val → Resolved (x.val.take n) (y.val.take n) := by
  classical
  obtain ⟨w,hw,he⟩ := h
  obtain ⟨a,ha,hxa⟩ := split_child_data hw he x
  obtain ⟨b,hb,hyb⟩ := split_child_data hw he y
  let p := levelParent S n x
  let q := levelParent S n y
  have hpq := p.property.2.trans q.property.2.symm
  have hcompat : (lexLT p.val q.val → compatible p.val q.val) ∧
      (lexLT q.val p.val → compatible q.val p.val) :=
    ⟨compatible_level hc n _ p.property _ q.property,
      compatible_level hc n _ q.property _ p.property⟩
  intro hr
  by_contra hn
  have he' : Resolved (x.val.take n ++ [a]) (y.val.take n ++ [b]) := by
    exact hxa ▸ (hyb ▸ hr)
  exact (splitLabel_no_new hpq hcompat ha hb hn) he'

theorem leaf_child_eq {S : Set Word} {n : Nat} {w : Word}
    (he : level S (n+1) = appendBy (level S n \ {w}) (fun _ => 1))
    (x : level S (n+1)) :
    x.val = x.val.take n ++ [1] := by
  have hsub : level S (n+1) ⊆ appendBy (level S n \\ {w}) (fun _ => 1) := he.le
  obtain ⟨u,hu,heq⟩ := hsub x.property
  have ht : x.val.take n = u := by
    rw [← heq,← hu.1.2,List.take_append_of_le_length le_rfl,List.take_of_length_le le_rfl]
  rw [ht]
  exact heq.symm

theorem leafEvent_no_new {S : Set Word} {n : Nat}
    (h : leafEvent (level S n) (level S (n+1))) (x y : level S (n+1)) :
    Resolved x.val y.val → Resolved (x.val.take n) (y.val.take n) := by
  obtain ⟨w,hw,_,he⟩ := h
  intro h'
  have hlen : (x.val.take n).length = (y.val.take n).length := by
    simp [x.property.2,y.property.2]
  have hr : Resolved (x.val.take n ++ [1]) (y.val.take n ++ [1]) :=
    leaf_child_eq he x ▸ (leaf_child_eq he y ▸ h')
  simpa [Resolved,wordDelta_append_letter hlen,
    wordDelta_append_letter hlen.symm] using hr

theorem traceStep_no_new {S : Set Word} (hc : PairwiseCompatible S)
    {n : Nat} {e : Option DiaryEvent} (h : traceStep S n e)
    (hn : e ≠ some .newPerp) (hn' : e ≠ some .newPrec)
    (x y : level S (n+1)) :
    Resolved x.val y.val → Resolved (x.val.take n) (y.val.take n) := by
  cases e with
  | none =>
    intro hr
    have h1 := boring_level_distance hc (show ¬ Interesting S n from h) x y
    have h2 := boring_level_distance hc (show ¬ Interesting S n from h) y x
    simpa only [Resolved,h1,h2] using hr
  | some e =>
    cases e with
    | leaf => exact leafEvent_no_new h x y
    | split => exact splitEvent_no_new hc h x y
    | newPerp => exact False.elim (hn rfl)
    | newPrec => exact False.elim (hn' rfl)

theorem terminal_prefix {S : Set Word} {b : Nat} {u : Word}
    (hu : u ∈ terminalWords S b) : u ∈ prefixClosure S := by
  rcases hu with h | h
  · exact h.1
  · exact ⟨u,h.1,List.prefix_rfl⟩

theorem prefix_level_of_terminal {S : Set Word} {b k : Nat} {u : Word}
    (hu : u ∈ terminalWords S b) (hk : k ≤ u.length) :
    u.take k ∈ level S k := by
  obtain ⟨v,hv,hp⟩ := terminal_prefix hu
  exact ⟨⟨v,hv,(List.take_prefix _ _).trans hp⟩,by simp [hk]⟩

/-- A newly resolved terminal pair detects an actual relation event.
In particular it cannot be caused by a split, a leaf, or a boring
transition. -/
theorem newlyResolved_detects_event {S : Set Word} (hc : PairwiseCompatible S)
    (events : Nat → Option DiaryEvent) {a b : Nat} (hab : a ≤ b)
    (htrace : ∀ n, a ≤ n → n < b → traceStep S n (events n))
    {p : Word × Word} (hp : p ∈ newlyResolvedPairs S a b) :
    ∃ n, a ≤ n ∧ n < b ∧
      (events n = some .newPerp ∨ events n = some .newPrec) ∧
      ¬ Resolved (p.1.take n) (p.2.take n) ∧
      Resolved (p.1.take (n+1)) (p.2.take (n+1)) := by
  classical
  obtain ⟨hu,hv,_,hn,hr⟩ := hp
  let h : ∃ k : Nat, a ≤ k ∧ Resolved (p.1.take k) (p.2.take k) := ⟨b,hab,hr⟩
  let k := Nat.find h
  have hk : a ≤ k ∧ Resolved (p.1.take k) (p.2.take k) := Nat.find_spec h
  have hkb : k ≤ b := Nat.find_min' h ⟨hab,hr⟩
  have hak : a < k := by
    by_contra! he
    have e : a = k := by omega
    rw [← e] at hk
    exact hn hk.2
  let n := k-1
  have hkn : n+1 = k := by dsimp [n]; omega
  have han : a ≤ n := by dsimp [n]; omega
  have hnb : n < b := by omega
  have hbefore : ¬ Resolved (p.1.take n) (p.2.take n) :=
    fun he => Nat.find_min h (show n < k by omega) ⟨han,he⟩
  have hafter : Resolved (p.1.take (n+1)) (p.2.take (n+1)) := by
    rw [hkn]
    exact hk.2
  have hlong : n < min p.1.length p.2.length := by
    by_contra! he
    exact hbefore ((resolved_take_of_min_le _ _ he).mpr
      ((resolved_take_of_min_le _ _ (show min p.1.length p.2.length ≤ n+1 by omega)).mp hafter))
  let x : level S (n+1) := ⟨p.1.take (n+1),prefix_level_of_terminal hu
    (by have h' := lt_of_lt_of_le hlong (min_le_left _ _); omega)⟩
  let y : level S (n+1) := ⟨p.2.take (n+1),prefix_level_of_terminal hv
    (by have h' := lt_of_lt_of_le hlong (min_le_right _ _); omega)⟩
  refine ⟨n,han,hnb,?_,hbefore,hafter⟩
  by_contra! hnone
  have he := traceStep_no_new hc (htrace n han hnb) hnone.1 hnone.2 x y hafter
  change Resolved ((p.1.take (n+1)).take n) ((p.2.take (n+1)).take n) at he
  rw [List.take_take,List.take_take,Nat.min_eq_left (Nat.le_succ _)] at he
  exact hbefore he

end PosetDiariesFatTrees
