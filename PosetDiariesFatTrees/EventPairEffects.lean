import PosetDiariesFatTrees.RelationEvents

/-! Local pair effects of the explicit diary transition formulas.
The crucial uniqueness assertion is checked using the conditions
on the old level, not assumed from a cardinality count. -/
namespace PosetDiariesFatTrees

theorem coord_of_lex_not_perp {u v : Word} (h : lexLT u v)
    (hn : ¬ perp u v) : coordLE u v := by
  by_contra h'
  have hr : coordLE v u := by
    by_contra hr
    exact hn ⟨h',hr⟩
  rcases coordLE_lex_or_eq hr with he | he
  · exact lexLT_ne h he.symm
  · exact lexLT_asymm h he

theorem not_perp_flip {u v : Word} (h : ¬ perp u v) : ¬ perp v u :=
  fun h' => h ⟨h'.2,h'.1⟩

theorem unrelated_coord {u v : Word} (h : lexLT u v)
    (hn : ¬ related u v) : coordLE u v :=
  coord_of_lex_not_perp h (fun h' => hn (Or.inr (Or.inr h')))

theorem unrelated_not_prec {u v : Word} (h : ¬ related u v) :
    ¬ wordPrec u v := fun hp => h (Or.inl (Or.inr hp))

theorem resolved_append_unrelated_iff {u v : Word}
    (hlen : u.length = v.length) (hlex : lexLT u v)
    (hc : compatible u v) (hn : ¬ related u v) (a b : Letter) :
    Resolved (u ++ [a]) (v ++ [b]) ↔ b.val < a.val ∨ (a = 0 ∧ b = 2) := by
  obtain ⟨h1,h0⟩ := unrelated_distances hlen hlex hc hn
  unfold Resolved
  rw [wordDelta_append_letter hlen,wordDelta_append_letter hlen.symm,h1,h0]
  fin_cases a <;> fin_cases b <;> decide

/-- An inversion introduced by the new-perp formula can occur on an
old unrelated ordered pair only at its two designated vertices. -/
theorem perpLetter_new_pair_of_coord {B : Set Word} {v w x y : Word}
    (hv : v ∈ B) (hw : w ∈ B) (hx : x ∈ B) (hy : y ∈ B)
    (hvw : lexLT v w)
    (hmid : ∀ u ∈ B, lexLT v u → lexLT u w → perp u v ∨ perp u w)
    (hxy : lexLT x y) (hcoord : coordLE x y)
    (hnew : (perpLetter v w y).val < (perpLetter v w x).val) :
    x = v ∧ y = w := by
  classical
  let P (z : Word) : Prop :=
    lexLT z v ∨ (lexLT v z ∧ lexLT z w ∧ perp z v) ∨ z = w
  change (if P y then (1 : Letter) else 2).val <
    (if P x then (1 : Letter) else 2).val at hnew
  have hp : ¬ P x ∧ P y := by
    by_cases h1 : P x <;> by_cases h2 : P y
    · norm_num [h1,h2] at hnew
    · norm_num [h1,h2] at hnew
    · exact ⟨h1,h2⟩
    · norm_num [h1,h2] at hnew
  have hnx : ¬ (lexLT x v ∨ (lexLT v x ∧ lexLT x w ∧ perp x v) ∨ x = w) := hp.1
  rcases hp.2 with hyv | ⟨hvy,hyw,hperp⟩ | he
  · exact False.elim (hnx (Or.inl (lexLT_trans hxy hyv)))
  · rcases lexLT_trichotomy x v with hxv | he | hvx
    · exact False.elim (hnx (Or.inl hxv))
    · subst x
      exact False.elim (hperp.2 hcoord)
    · have hxw := lexLT_trans hxy hyw
      have hnp : ¬ perp x v := fun hp' =>
        hnx (Or.inr (Or.inl ⟨hvx,hxw,hp'⟩))
      have hvc := coord_of_lex_not_perp hvx (not_perp_flip hnp)
      exact False.elim (hperp.2 (coordLE_trans hvc hcoord))
  · subst y
    rcases lexLT_trichotomy x v with hxv | he | hvx
    · exact False.elim (hnx (Or.inl hxv))
    · exact ⟨he,rfl⟩
    · rcases hmid x hx hvx hxy with h1 | h2
      · exact False.elim (hnx (Or.inr (Or.inl ⟨hvx,hxy,h1⟩)))
      · exact False.elim (h2.1 hcoord)

theorem perpLetter_new_pair {B : Set Word} {v w x y : Word}
    (hv : v ∈ B) (hw : w ∈ B) (hx : x ∈ B) (hy : y ∈ B)
    (hvw : lexLT v w)
    (hmid : ∀ u ∈ B, lexLT v u → lexLT u w → perp u v ∨ perp u w)
    (hxy : lexLT x y) (hn : ¬ related x y)
    (hnew : (perpLetter v w y).val < (perpLetter v w x).val) :
    x = v ∧ y = w := by
  exact perpLetter_new_pair_of_coord hv hw hx hy hvw hmid hxy (unrelated_coord hxy hn) hnew

/-- Separate the three letter cases in the new-prec formula. -/
def precMiddle (v w z : Word) : Prop :=
  (lexLT z v ∧ perp z v) ∨ (lexLT v z ∧ lexLT z w) ∨
    (lexLT w z ∧ perp w z)

def precLeft (v z : Word) : Prop := lexLT z v ∨ z = v

theorem precLetter_one_iff (v w z : Word) :
    precLetter v w z = 1 ↔ precMiddle v w z := by
  classical
  unfold precLetter precMiddle
  split_ifs <;> simp_all

theorem precLetter_zero_iff (v w z : Word) :
    precLetter v w z = 0 ↔ ¬ precMiddle v w z ∧ precLeft v z := by
  classical
  unfold precLetter precMiddle precLeft
  split_ifs <;> simp_all

theorem precLetter_two_iff (v w z : Word) :
    precLetter v w z = 2 ↔ ¬ precMiddle v w z ∧ ¬ precLeft v z := by
  classical
  unfold precLetter precMiddle precLeft
  split_ifs <;> simp_all

theorem left_of_lt_left {x y v : Word} (hxy : lexLT x y) (hy : precLeft v y) :
    lexLT x v := by
  rcases hy with h | h
  · exact lexLT_trans hxy h
  · rwa [h] at hxy

theorem right_of_not_left {v x : Word} (h : ¬ precLeft v x) : lexLT v x := by
  rcases lexLT_trichotomy x v with h' | h' | h'
  · exact False.elim (h (Or.inl h'))
  · exact False.elim (h (Or.inr h'))
  · exact h'

theorem no_middle_right {v w x : Word} (h : ¬ precMiddle v w x)
    (hvx : lexLT v x) : x = w ∨ lexLT w x := by
  rcases lexLT_trichotomy x w with h' | h' | h'
  · exact False.elim (h (Or.inr (Or.inl ⟨hvx,h'⟩)))
  · exact Or.inl h'
  · exact Or.inr h'

/-- The new-prec labels do not introduce an inversion on a pair which
was previously coordinatewise ordered. -/
theorem precLetter_monotone_pair {v w x y : Word}
    (hvw : lexLT v w) (hxy : lexLT x y) (hcoord : coordLE x y) :
    (precLetter v w x).val ≤ (precLetter v w y).val := by
  classical
  by_contra! h
  have hc :
      (precLetter v w x = 1 ∧ precLetter v w y = 0) ∨
      (precLetter v w x = 2 ∧ precLetter v w y = 0) ∨
      (precLetter v w x = 2 ∧ precLetter v w y = 1) := by
    generalize hx : precLetter v w x = c at h ⊢
    generalize hy : precLetter v w y = d at h ⊢
    fin_cases c <;> fin_cases d <;> norm_num at h
    all_goals decide
  rcases hc with ⟨hx,hy⟩ | ⟨hx,hy⟩ | ⟨hx,hy⟩
  · have hm := (precLetter_one_iff v w x).mp hx
    obtain ⟨hn,hl⟩ := (precLetter_zero_iff v w y).mp hy
    have hxv := left_of_lt_left hxy hl
    have hxp : perp x v := by
      rcases hm with h' | h' | h'
      · exact h'.2
      · exact False.elim (lexLT_asymm hxv h'.1)
      · exact False.elim (lexLT_asymm (lexLT_trans hxv hvw) h'.1)
    have hyv : coordLE y v := by
      rcases hl with hyv | he
      · exact coord_of_lex_not_perp hyv (fun h' => hn (Or.inl ⟨hyv,h'⟩))
      · rw [he]
        exact coordLE_refl _
    exact hxp.1 (coordLE_trans hcoord hyv)
  · obtain ⟨_,hn⟩ := (precLetter_two_iff v w x).mp hx
    obtain ⟨_,hl⟩ := (precLetter_zero_iff v w y).mp hy
    exact hn (Or.inl (left_of_lt_left hxy hl))
  · obtain ⟨hn,hl⟩ := (precLetter_two_iff v w x).mp hx
    have hm := (precLetter_one_iff v w y).mp hy
    have hvx := right_of_not_left hl
    have hvy := lexLT_trans hvx hxy
    have hxw := no_middle_right hn hvx
    have hwy : lexLT w y := by
      rcases hxw with he | ht
      · rwa [he] at hxy
      · exact lexLT_trans ht hxy
    have hyp : perp w y := by
      rcases hm with h' | h' | h'
      · exact False.elim (lexLT_asymm hvy h'.1)
      · exact False.elim (lexLT_asymm hwy h'.2)
      · exact h'.2
    have hwx : coordLE w x := by
      rcases hxw with he | ht
      · rw [he]
        exact coordLE_refl _
      · exact coord_of_lex_not_perp ht (fun h' => hn (Or.inr (Or.inr ⟨ht,h'⟩)))
    exact hyp.1 (coordLE_trans hwx hcoord)

/-- An extreme pair of new-prec letters on an old unrelated pair
identifies the designated endpoints. The two side conditions of
the diary event are used exactly here. -/
theorem precLetter_new_pair {B : Set Word} {v w x y : Word}
    (hx : x ∈ B) (hy : y ∈ B) (hvw : lexLT v w)
    (hleft : ∀ u ∈ B, lexLT u v → wordLE u w ∨ perp u v)
    (hright : ∀ u ∈ B, lexLT w u → wordLE v u ∨ perp w u)
    (hn : ¬ related x y)
    (h0 : precLetter v w x = 0) (h2 : precLetter v w y = 2) :
    x = v ∧ y = w := by
  obtain ⟨hnx,hxl⟩ := (precLetter_zero_iff v w x).mp h0
  obtain ⟨hny,hyl⟩ := (precLetter_two_iff v w y).mp h2
  have hvy := right_of_not_left hyl
  have hyw := no_middle_right hny hvy
  have hwy : coordLE w y := by
    rcases hyw with he | ht
    · rw [← he]
      exact coordLE_refl _
    · exact coord_of_lex_not_perp ht (fun hp => hny (Or.inr (Or.inr ⟨ht,hp⟩)))
  have hxv : x = v := by
    rcases hxl with ht | he
    · exfalso
      rcases hleft x hx ht with h | h
      · rcases h with he | hp
        · exact lexLT_ne (lexLT_trans ht hvw) he
        · exact unrelated_not_prec hn (wordPrec_coordLE_trans hp hwy)
      · exact hnx (Or.inl ⟨ht,h⟩)
    · exact he
  refine ⟨hxv,?_⟩
  rcases hyw with he | ht
  · exact he
  · subst x
    rcases hright y hy ht with h | h
    · exact False.elim (hn (Or.inl h))
    · exact False.elim (hny (Or.inr (Or.inr ⟨ht,h⟩)))

/-- Exact uniqueness of newly resolved pairs in a new-perp transition. -/
theorem newPerp_pair_unique {B : Set Word} {n : Nat} {v w x y : Word}
    (hlen : ∀ u ∈ B, u.length = n) (hc : PairwiseCompatible B)
    (hv : v ∈ B) (hw : w ∈ B) (hx : x ∈ B) (hy : y ∈ B)
    (hvw : lexLT v w)
    (hmid : ∀ u ∈ B, lexLT v u → lexLT u w → perp u v ∨ perp u w)
    (hxy : lexLT x y) (hn : ¬ related x y)
    (hnew : Resolved (x ++ [perpLetter v w x]) (y ++ [perpLetter v w y])) :
    x = v ∧ y = w := by
  have h := (resolved_append_unrelated_iff
    ((hlen x hx).trans (hlen y hy).symm) hxy (hc x hx y hy hxy) hn _ _).mp hnew
  rcases h with h | h
  · exact perpLetter_new_pair hv hw hx hy hvw hmid hxy hn h
  · unfold perpLetter at h
    split_ifs at h <;> simp_all

/-- Exact uniqueness of newly resolved pairs in a new-prec transition. -/
theorem newPrec_pair_unique {B : Set Word} {n : Nat} {v w x y : Word}
    (hlen : ∀ u ∈ B, u.length = n) (hc : PairwiseCompatible B)
    (hx : x ∈ B) (hy : y ∈ B) (hvw : lexLT v w)
    (hleft : ∀ u ∈ B, lexLT u v → wordLE u w ∨ perp u v)
    (hright : ∀ u ∈ B, lexLT w u → wordLE v u ∨ perp w u)
    (hxy : lexLT x y) (hn : ¬ related x y)
    (hnew : Resolved (x ++ [precLetter v w x]) (y ++ [precLetter v w y])) :
    x = v ∧ y = w := by
  have h := (resolved_append_unrelated_iff
    ((hlen x hx).trans (hlen y hy).symm) hxy (hc x hx y hy hxy) hn _ _).mp hnew
  rcases h with h | ⟨h0,h2⟩
  · exact False.elim ((not_lt_of_ge
      (precLetter_monotone_pair hvw hxy (unrelated_coord hxy hn))) h)
  · exact precLetter_new_pair hx hy hvw hleft hright hn h0 h2

end PosetDiariesFatTrees
