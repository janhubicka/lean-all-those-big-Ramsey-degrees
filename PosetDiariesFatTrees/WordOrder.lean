import PosetDiariesFatTrees.WordDistance
import Mathlib.Data.List.Basic

/-! The two word orders of the poset-diary paper. The prefix order is
List.IsPrefix; it is not the coded partial order. All witnesses explicitly
lie in the common length of the words. -/
namespace PosetDiariesFatTrees

abbrev Word := List Letter

def coord (u : Word) (i : Nat) : Nat :=
  ((u[i]?).getD (1 : Letter)).val

theorem coord_le_two (u : Word) (i : Nat) : coord u i ≤ 2 := by
  have h := ((u[i]?).getD (1 : Letter)).isLt
  unfold coord
  omega

@[simp] theorem coord_cons_zero (a : Letter) (u : Word) :
    coord (a :: u) 0 = a.val := rfl

@[simp] theorem coord_cons_succ (a : Letter) (u : Word) (i : Nat) :
    coord (a :: u) (i + 1) = coord u i := rfl

theorem coord_get (u : Word) (i : Nat) (hi : i < u.length) :
    coord u i = (u[i]'hi).val := by
  simp [coord, hi]

theorem coord_take (u : Word) {i k : Nat} (h : i < k) :
    coord (u.take k) i = coord u i := by
  unfold coord
  rw [List.getElem?_take_of_lt h]

def wordPrec (u v : Word) : Prop :=
  ∃ i : Nat, i < u.length ∧ i < v.length ∧
    coord u i = 0 ∧ coord v i = 2 ∧
    ∀ j : Nat, j < i → coord u j ≤ coord v j

def wordLE (u v : Word) : Prop := u = v ∨ wordPrec u v

theorem wordPrec_irrefl (u : Word) : ¬ wordPrec u u := by
  rintro ⟨i, _, _, h0, h2, _⟩
  omega

theorem wordPrec_trans {u v w : Word} (huv : wordPrec u v)
    (hvw : wordPrec v w) : wordPrec u w := by
  obtain ⟨i, hiu, hiv, hu0, hv2, hp⟩ := huv
  obtain ⟨j, hjv, hjw, hv0, hw2, hq⟩ := hvw
  by_cases hij : i < j
  · have hiw : i < w.length := by omega
    have hw := hq i hij
    have hbound := coord_le_two w i
    refine ⟨i, hiu, hiw, hu0, by omega, ?_⟩
    intro k hk
    exact (hp k hk).trans (hq k (by omega))
  · have hji : j < i := by
      by_contra! h
      have heq : i = j := by omega
      subst j
      omega
    have hju : j < u.length := by omega
    have hu := hp j hji
    refine ⟨j, hju, hjw, by omega, hw2, ?_⟩
    intro k hk
    exact (hp k (by omega)).trans (hq k hk)

theorem wordLE_refl (u : Word) : wordLE u u := Or.inl rfl

theorem wordLE_trans {u v w : Word} (h : wordLE u v) (k : wordLE v w) :
    wordLE u w := by
  rcases h with rfl | h
  · exact k
  rcases k with rfl | k
  · exact Or.inr h
  · exact Or.inr (wordPrec_trans h k)

theorem wordLE_antisymm {u v : Word} (h : wordLE u v) (k : wordLE v u) :
    u = v := by
  rcases h with h | h
  · exact h
  rcases k with k | k
  · exact k.symm
  · exact False.elim (wordPrec_irrefl u (wordPrec_trans h k))

/-- The separate partial order of coding words. -/
def codedWordOrder : PartialOrder Word where
  le := wordLE
  lt u v := wordLE u v ∧ ¬ wordLE v u
  lt_iff_le_not_ge _ _ := Iff.rfl
  le_refl := wordLE_refl
  le_trans := fun _ _ _ => wordLE_trans
  le_antisymm := fun _ _ => wordLE_antisymm

theorem wordPrec_take_right {u v : Word} {k : Nat}
    (hu : u.length ≤ k) (hv : k ≤ v.length) :
    wordPrec u v ↔ wordPrec u (v.take k) := by
  have hl : (v.take k).length = k := by simp [List.length_take, hv]
  constructor
  · rintro ⟨i, hiu, hiv, hu0, hv2, h⟩
    have hik : i < k := by omega
    refine ⟨i, hiu, by omega, hu0, ?_, ?_⟩
    · simpa [coord_take v hik] using hv2
    · intro j hj
      rw [coord_take v (show j < k by omega)]
      exact h j hj
  · rintro ⟨i, hiu, hik, hu0, hv2, h⟩
    have hik' : i < k := by omega
    refine ⟨i, hiu, by omega, hu0, ?_, ?_⟩
    · simpa [coord_take v hik'] using hv2
    · intro j hj
      have hjk : j < k := by omega
      simpa [coord_take v hjk] using h j hj

theorem wordPrec_take_left {u v : Word} {k : Nat}
    (hu : k ≤ u.length) (hv : v.length ≤ k) :
    wordPrec u v ↔ wordPrec (u.take k) v := by
  have hl : (u.take k).length = k := by simp [List.length_take, hu]
  constructor
  · rintro ⟨i, hiu, hiv, hu0, hv2, h⟩
    have hik : i < k := by omega
    refine ⟨i, by omega, hiv, ?_, hv2, ?_⟩
    · simpa [coord_take u hik] using hu0
    · intro j hj
      rw [coord_take u (show j < k by omega)]
      exact h j hj
  · rintro ⟨i, hik, hiv, hu0, hv2, h⟩
    have hik' : i < k := by omega
    refine ⟨i, by omega, hiv, ?_, hv2, ?_⟩
    · simpa [coord_take u hik'] using hu0
    · intro j hj
      have hjk : j < k := by omega
      simpa [coord_take u hjk] using h j hj

def coordLE (u v : Word) : Prop :=
  u.length = v.length ∧ ∀ i : Nat, i < u.length → coord u i ≤ coord v i

theorem coordLE_refl (u : Word) : coordLE u u := ⟨rfl, fun _ _ => le_rfl⟩

theorem coordLE_trans {u v w : Word} (h : coordLE u v) (k : coordLE v w) :
    coordLE u w :=
  ⟨h.1.trans k.1, fun i hi => (h.2 i hi).trans (k.2 i (by rw [← h.1]; exact hi))⟩

theorem coordLE_antisymm {u v : Word} (h : coordLE u v) (k : coordLE v u) :
    u = v := by
  apply List.ext_getElem h.1
  intro i hi hj
  apply Fin.ext
  rw [← coord_get u i hi, ← coord_get v i hj]
  exact Nat.le_antisymm (h.2 i hi) (k.2 i hj)

theorem wordPrec_coordLE_trans {u v w : Word} (h : wordPrec u v)
    (k : coordLE v w) : wordPrec u w := by
  obtain ⟨i, hiu, hiv, hu0, hv2, hp⟩ := h
  have hiw : i < w.length := by rw [← k.1]; exact hiv
  have hle := k.2 i hiv
  have hb := coord_le_two w i
  refine ⟨i, hiu, hiw, hu0, by omega, ?_⟩
  intro j hj
  exact (hp j hj).trans (k.2 j (by omega))

theorem coordLE_wordPrec_trans {u v w : Word} (h : coordLE u v)
    (k : wordPrec v w) : wordPrec u w := by
  obtain ⟨i, hiv, hiw, hv0, hw2, hp⟩ := k
  have hiu : i < u.length := by rw [h.1]; exact hiv
  have hle := h.2 i hiu
  refine ⟨i, hiu, hiw, by omega, hw2, ?_⟩
  intro j hj
  exact (h.2 j (by omega)).trans (hp j hj)

def lexLT (u v : Word) : Prop := List.Lex (fun a b : Letter => a.val < b.val) u v

theorem lexLT_of_witness {u v : Word} {i : Nat}
    (hu : i < u.length) (hv : i < v.length)
    (hlt : coord u i < coord v i)
    (hle : ∀ j : Nat, j < i → coord u j ≤ coord v j) : lexLT u v := by
  induction i generalizing u v with
  | zero =>
    cases u with
    | nil => simp at hu
    | cons a u =>
      cases v with
      | nil => simp at hv
      | cons b v =>
        exact List.Lex.rel (by simpa using hlt)
  | succ i ih =>
    cases u with
    | nil => simp at hu
    | cons a u =>
      cases v with
      | nil => simp at hv
      | cons b v =>
        have h0 : a.val ≤ b.val := by simpa using hle 0 (Nat.zero_lt_succ i)
        rcases lt_or_eq_of_le h0 with hab | hab
        · exact List.Lex.rel hab
        · have e : a = b := Fin.ext hab
          subst b
          apply List.Lex.cons
          apply ih (by simpa using hu) (by simpa using hv) (by simpa using hlt)
          intro j hj
          simpa using hle (j + 1) (by omega)

theorem wordPrec_lexLT {u v : Word} (h : wordPrec u v) : lexLT u v := by
  obtain ⟨i, hu, hv, h0, h2, hp⟩ := h
  exact lexLT_of_witness hu hv (by omega) hp

theorem coordLE_lex_or_eq {u v : Word} (h : coordLE u v) :
    u = v ∨ lexLT u v := by
  induction u generalizing v with
  | nil =>
    cases v with
    | nil => exact Or.inl rfl
    | cons b v => simp [coordLE] at h
  | cons a u ih =>
    cases v with
    | nil => simp [coordLE] at h
    | cons b v =>
      have hab : a.val ≤ b.val := by
        simpa using h.2 0 (by simp)
      rcases lt_or_eq_of_le hab with hab | hab
      · exact Or.inr (List.Lex.rel hab)
      · have he : a = b := Fin.ext hab
        subst b
        have ht : coordLE u v := by
          refine ⟨by simpa using h.1, ?_⟩
          intro i hi
          simpa using h.2 (i + 1) (by simp; omega)
        rcases ih ht with he | he
        · exact Or.inl (congrArg (List.cons a) he)
        · exact Or.inr (List.Lex.cons he)

def compatible (u v : Word) : Prop :=
  (∀ i : Nat, i < u.length → i < v.length →
    ¬ (coord u i = 2 ∧ coord v i = 0)) ∧
  (∀ i : Nat, i < u.length → i < v.length →
    coord u i = 0 → coord v i = 2 →
    ∀ j : Nat, j < u.length → j < v.length → coord u j ≤ coord v j)

def perp (u v : Word) : Prop := ¬ coordLE u v ∧ ¬ coordLE v u

def related (u v : Word) : Prop := wordLE u v ∨ wordLE v u ∨ perp u v

theorem compatible_prec_coordLE {u v : Word} (hlen : u.length = v.length)
    (hc : compatible u v) (hp : wordPrec u v) : coordLE u v := by
  obtain ⟨i, hiu, hiv, hu0, hv2, _⟩ := hp
  refine ⟨hlen, ?_⟩
  intro j hj
  exact hc.2 i hiu hiv hu0 hv2 j hj (by rw [← hlen]; exact hj)

theorem compatible_not_reverse_prec {u v : Word} (hc : compatible u v) :
    ¬ wordPrec v u := by
  rintro ⟨i, hiv, hiu, hv0, hu2, _⟩
  exact hc.1 i hiu hiv ⟨hu2, hv0⟩

end PosetDiariesFatTrees
