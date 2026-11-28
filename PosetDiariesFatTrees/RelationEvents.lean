import PosetDiariesFatTrees.BoringLevels
import PosetDiariesFatTrees.WordDeltaAppend

/-! Account for relation events along arbitrary finite intervals of a
prefix tree. We retain terminal branches, including leaves that end
inside the interval. Resolved pairs of these branches can only increase.
Every new relation event adds a previously unresolved terminal pair.
This does not assume that intermediate levels have constant size. -/
namespace PosetDiariesFatTrees

/-- Strictly related, or coordinatewise incomparable, on equal-length
compatible words. Unlike related, equality is NOT resolved. The
distance formulation is meaningful also for unequal lengths. -/
def Resolved (u v : Word) : Prop :=
  wordDelta u v = 2 ∨ wordDelta v u = 2 ∨
    (0 < wordDelta u v ∧ 0 < wordDelta v u)

theorem wordDelta_prefix_le {u v U V : Word} (hu : u <+: U) (hv : v <+: V) :
    wordDelta u v ≤ wordDelta U V := by
  unfold wordDelta
  apply Finset.sup_le_iff.mpr
  intro i hi
  have hm := Finset.mem_range.mp hi
  have hiu : i < u.length := lt_of_lt_of_le hm (min_le_left _ _)
  have hiv : i < v.length := lt_of_lt_of_le hm (min_le_right _ _)
  rw [coord_prefix hu hiu,coord_prefix hv hiv]
  exact wordDelta_coordinate
    (lt_of_lt_of_le hiu hu.length_le) (lt_of_lt_of_le hiv hv.length_le)

theorem resolved_prefix_mono {u v U V : Word} (hu : u <+: U) (hv : v <+: V) :
    Resolved u v → Resolved U V := by
  have h := wordDelta_prefix_le hu hv
  have h' := wordDelta_prefix_le hv hu
  have hb := wordDelta_le_two U V
  have hb' := wordDelta_le_two V U
  unfold Resolved
  omega

theorem take_prefix_mono (w : Word) {a b : Nat} (h : a ≤ b) :
    w.take a <+: w.take b := by
  apply List.prefix_of_prefix_length_le (List.take_prefix _ _) (List.take_prefix _ _)
  simp only [List.length_take]
  exact min_le_min_right _ h

theorem resolved_take_mono (u v : Word) {a b : Nat} (h : a ≤ b) :
    Resolved (u.take a) (v.take a) → Resolved (u.take b) (v.take b) :=
  resolved_prefix_mono (take_prefix_mono u h) (take_prefix_mono v h)

theorem unrelated_distances {u v : Word} (hlen : u.length = v.length)
    (hlex : lexLT u v) (hc : compatible u v) (hn : ¬ related u v) :
    wordDelta u v = 1 ∧ wordDelta v u = 0 := by
  have hprec : ¬ wordPrec u v := fun h => hn (Or.inl (Or.inr h))
  have hnot : ¬ perp u v := fun h => hn (Or.inr (Or.inr h))
  have hcoord : coordLE u v := by
    by_contra hc'
    have hvu : coordLE v u := by
      by_contra hc''
      exact hnot ⟨hc',hc''⟩
    rcases coordLE_lex_or_eq hvu with he | he
    · exact lexLT_ne hlex he.symm
    · exact lexLT_asymm hlex he
  have hz := (coordLE_iff_wordDelta hlen).mp hcoord
  have hb := wordDelta_le_two u v
  have h2 : wordDelta u v ≠ 2 :=
    fun he => hprec ((compatible_prec_iff_wordDelta hc).mpr he)
  have h0 : wordDelta u v ≠ 0 := by
    intro he
    exact lexLT_ne hlex (equal_of_zero_distances hlen he hz)
  omega

theorem resolved_iff_related_distinct {u v : Word} (hlen : u.length = v.length)
    (hlex : lexLT u v) (hc : compatible u v) :
    Resolved u v ↔ related u v := by
  constructor
  · intro h
    by_contra hn
    obtain ⟨h1,h0⟩ := unrelated_distances hlen hlex hc hn
    simp [Resolved,h1,h0] at h
  · intro h
    rcases h with h | h | h
    · rcases h with he | hp
      · exact False.elim (lexLT_ne hlex he)
      · exact Or.inl ((compatible_prec_iff_wordDelta hc).mp hp)
    · rcases h with he | hp
      · exact False.elim (lexLT_ne hlex he.symm)
      · exact False.elim (compatible_not_reverse_prec hc hp)
    · have h0 : wordDelta v u ≠ 0 :=
        fun he => h.1 ((coordLE_iff_wordDelta hlen).mpr he)
      have h1 : wordDelta u v ≠ 0 :=
        fun he => h.2 ((coordLE_iff_wordDelta hlen.symm).mpr he)
      exact Or.inr (Or.inr ⟨Nat.pos_of_ne_zero h1,Nat.pos_of_ne_zero h0⟩)

/-- The two specified parents of a new relation event acquire a
resolved pair of distinct children. -/
theorem new_relation_children {S : Set Word} (hc : PairwiseCompatible S)
    (n : Nat)
    (h : newPerpEvent (level S n) (level S (n+1)) ∨
      newPrecEvent (level S n) (level S (n+1))) :
    ∃ x ∈ level S (n+1), ∃ y ∈ level S (n+1),
      lexLT x y ∧ ¬ Resolved (x.take n) (y.take n) ∧ Resolved x y := by
  classical
  rcases h with h | h
  · obtain ⟨u,hu,v,hv,hlex,hn,_,he⟩ := h
    have hlen := hu.2.trans hv.2.symm
    have hcmp := compatible_level hc n u hu v hv hlex
    obtain ⟨hd,hr⟩ := unrelated_distances hlen hlex hcmp hn
    have huu : ¬ lexLT u u := fun h => lexLT_ne h rfl
    have hvv : ¬ lexLT v v := fun h => lexLT_ne h rfl
    have hvu : ¬ lexLT v u := lexLT_asymm hlex
    have hne := lexLT_ne hlex
    have hlu : perpLetter u v u = 2 := by
      simp [perpLetter,huu,hne]
    have hlv : perpLetter u v v = 1 := by
      simp [perpLetter]
    let x := u ++ [2]
    let y := v ++ [1]
    have hx : x ∈ level S (n+1) := by
      rw [he]
      exact ⟨u,hu,by simp [x,hlu]⟩
    have hy : y ∈ level S (n+1) := by
      rw [he]
      exact ⟨v,hv,by simp [y,hlv]⟩
    refine ⟨x,hx,y,hy,lexLT_extend_prefix hlen hlex
      (List.prefix_append _ _) (List.prefix_append _ _),?_,?_⟩
    · change ¬ Resolved ((u ++ [2]).take n) ((v ++ [1]).take n)
      have htx : (u ++ [2]).take n = u := by
        rw [← hu.2,List.take_append_of_le_length le_rfl,List.take_of_length_le le_rfl]
      have hty : (v ++ [1]).take n = v := by
        rw [← hv.2,List.take_append_of_le_length le_rfl,List.take_of_length_le le_rfl]
      rw [htx,hty]
      simp [Resolved,hd,hr]
    · change Resolved (u ++ [2]) (v ++ [1])
      rw [Resolved,wordDelta_append_letter hlen,wordDelta_append_letter hlen.symm,hd,hr]
      norm_num
  · obtain ⟨u,hu,v,hv,hlex,hn,_,_,he⟩ := h
    have hlen := hu.2.trans hv.2.symm
    have hcmp := compatible_level hc n u hu v hv hlex
    obtain ⟨hd,hr⟩ := unrelated_distances hlen hlex hcmp hn
    have huu : ¬ lexLT u u := fun h => lexLT_ne h rfl
    have hvv : ¬ lexLT v v := fun h => lexLT_ne h rfl
    have hvu : ¬ lexLT v u := lexLT_asymm hlex
    have hne := lexLT_ne hlex
    have hlu : precLetter u v u = 0 := by
      simp [precLetter,huu,hvu]
    have hlv : precLetter u v v = 2 := by
      simp [precLetter,hvv,hvu,hne.symm]
    let x := u ++ [0]
    let y := v ++ [2]
    have hx : x ∈ level S (n+1) := by
      rw [he]
      exact ⟨u,hu,by simp [x,hlu]⟩
    have hy : y ∈ level S (n+1) := by
      rw [he]
      exact ⟨v,hv,by simp [y,hlv]⟩
    refine ⟨x,hx,y,hy,lexLT_extend_prefix hlen hlex
      (List.prefix_append _ _) (List.prefix_append _ _),?_,?_⟩
    · change ¬ Resolved ((u ++ [0]).take n) ((v ++ [2]).take n)
      have htx : (u ++ [0]).take n = u := by
        rw [← hu.2,List.take_append_of_le_length le_rfl,List.take_of_length_le le_rfl]
      have hty : (v ++ [2]).take n = v := by
        rw [← hv.2,List.take_append_of_le_length le_rfl,List.take_of_length_le le_rfl]
      rw [htx,hty]
      simp [Resolved,hd,hr]
    · change Resolved (u ++ [0]) (v ++ [2])
      rw [Resolved,wordDelta_append_letter hlen,wordDelta_append_letter hlen.symm,hd,hr]
      norm_num

/-- At the right boundary b, keep the entire level and all leaves
ending before b. These terminal words allow tracking pairs even
through a leaf event. -/
def terminalWords (S : Set Word) (b : Nat) : Set Word :=
  level S b ∪ {w | w ∈ S ∧ w.length < b}

theorem terminal_extension {S : Set Word} {n b : Nat}
    (hnb : n ≤ b) {u : Word} (hu : u ∈ level S n) :
    ∃ w ∈ terminalWords S b, u <+: w := by
  obtain ⟨⟨v,hv,hp⟩,hlen⟩ := hu
  by_cases hb : b ≤ v.length
  · refine ⟨v.take b,Or.inl ⟨⟨v,hv,List.take_prefix _ _⟩,by simp [hb]⟩,?_⟩
    apply List.prefix_of_prefix_length_le hp (List.take_prefix _ _)
    simp [hlen,hb,hnb]
  · exact ⟨v,Or.inr ⟨hv,by omega⟩,hp⟩

def RelationAt (S : Set Word) (n : Nat) : Prop :=
  newPerpEvent (level S n) (level S (n+1)) ∨
    newPrecEvent (level S n) (level S (n+1))

/-- Every relation event in an interval has a terminal pair resolving
at that event. The pair is ordered lexicographically, so switching
orientations cannot create a second count of the same pair. -/
theorem terminal_resolution_witness {S : Set Word} (hc : PairwiseCompatible S)
    {n b : Nat} (hnb : n < b) (h : RelationAt S n) :
    ∃ u ∈ terminalWords S b, ∃ v ∈ terminalWords S b, lexLT u v ∧
      ¬ Resolved (u.take n) (v.take n) ∧ Resolved (u.take (n+1)) (v.take (n+1)) := by
  obtain ⟨x,hx,y,hy,hlex,hn,hr⟩ := new_relation_children hc n h
  obtain ⟨u,hu,hxu⟩ := terminal_extension (by omega : n+1 ≤ b) hx
  obtain ⟨v,hv,hyv⟩ := terminal_extension (by omega : n+1 ≤ b) hy
  have hxu' := List.prefix_iff_eq_take.mp hxu
  have hyv' := List.prefix_iff_eq_take.mp hyv
  rw [hx.2] at hxu'
  rw [hy.2] at hyv'
  refine ⟨u,hu,v,hv,lexLT_extend_prefix (hx.2.trans hy.2.symm) hlex hxu hyv,?_,?_⟩
  · rw [hxu',hyv',List.take_take,List.take_take,
      Nat.min_eq_left (Nat.le_succ _)] at hn
    exact hn
  · rwa [hxu',hyv'] at hr

def newlyResolvedPairs (S : Set Word) (a b : Nat) : Set (Word × Word) :=
  {p | p.1 ∈ terminalWords S b ∧ p.2 ∈ terminalWords S b ∧
    lexLT p.1 p.2 ∧ ¬ Resolved (p.1.take a) (p.2.take a) ∧
    Resolved (p.1.take b) (p.2.take b)}

theorem event_newlyResolved {S : Set Word} (hc : PairwiseCompatible S)
    {a n b : Nat} (ha : a ≤ n) (hb : n < b) (h : RelationAt S n) :
    ∃ p ∈ newlyResolvedPairs S a b,
      ¬ Resolved (p.1.take n) (p.2.take n) ∧
        Resolved (p.1.take (n+1)) (p.2.take (n+1)) := by
  obtain ⟨u,hu,v,hv,hlex,hn,hr⟩ := terminal_resolution_witness hc hb h
  refine ⟨(u,v),⟨hu,hv,hlex,?_ ,resolved_take_mono u v (by omega : n+1 ≤ b) hr⟩,hn,hr⟩
  exact fun he => hn (resolved_take_mono u v ha he)

/-- Zero new pairs excludes every intervening relation event, even
if a split or a leaf occurs in the interval. -/
theorem no_relation_of_empty_newlyResolved {S : Set Word} (hc : PairwiseCompatible S)
    {a b : Nat} (h : newlyResolvedPairs S a b = ∅) :
    ∀ n, a ≤ n → n < b → ¬ RelationAt S n := by
  intro n ha hb hn
  obtain ⟨p,hp,_⟩ := event_newlyResolved hc ha hb hn
  rw [h] at hp
  exact False.elim hp

/-- At most one newly resolved terminal pair allows at most one
relation event. This is independent of cardinality accounting. -/
theorem relation_unique_of_subsingleton_newlyResolved {S : Set Word}
    (hc : PairwiseCompatible S) {a b : Nat}
    (h : (newlyResolvedPairs S a b).Subsingleton) :
    ∀ n m, a ≤ n → n < b → a ≤ m → m < b →
      RelationAt S n → RelationAt S m → n = m := by
  intro n m hn hnb hm hmb hrel hrel'
  obtain ⟨p,hp,hnp,hyp⟩ := event_newlyResolved hc hn hnb hrel
  obtain ⟨q,hq,hnq,hyq⟩ := event_newlyResolved hc hm hmb hrel'
  have he := h hp hq
  subst q
  rcases lt_trichotomy n m with hlt | he | hlt
  · exact False.elim (hnq (resolved_take_mono p.1 p.2 (by omega : n+1 ≤ m) hyp))
  · exact he
  · exact False.elim (hnp (resolved_take_mono p.1 p.2 (by omega : m+1 ≤ n) hyq))

end PosetDiariesFatTrees
