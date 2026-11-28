import PosetDiariesFatTrees.WordOrder

/-! Coordinate calculations shared by synchronisation and the bounding-word
construction for rooted amalgamation. -/
namespace PosetDiariesFatTrees

@[simp] theorem wordPrec_nil_left (u : Word) : ¬ wordPrec [] u := by
  rintro ⟨i, hi, _⟩
  simp at hi

@[simp] theorem wordPrec_nil_right (u : Word) : ¬ wordPrec u [] := by
  rintro ⟨i, _, hi, _⟩
  simp at hi

theorem wordPrec_cons_iff (a b : Letter) (u v : Word) :
    wordPrec (a :: u) (b :: v) ↔
      (a.val = 0 ∧ b.val = 2) ∨ (a.val ≤ b.val ∧ wordPrec u v) := by
  constructor
  · rintro ⟨i, hiu, hiv, h0, h2, hp⟩
    cases i with
    | zero => exact Or.inl ⟨by simpa using h0, by simpa using h2⟩
    | succ i =>
      refine Or.inr ⟨?_, i, ?_, ?_, ?_, ?_, ?_⟩
      · simpa using hp 0 (Nat.zero_lt_succ i)
      · simpa using hiu
      · simpa using hiv
      · simpa using h0
      · simpa using h2
      · intro j hj
        simpa using hp (j + 1) (by omega)
  · rintro (⟨h0, h2⟩ | ⟨hle, i, hiu, hiv, h0, h2, hp⟩)
    · exact ⟨0, by simp, by simp, by simpa using h0, by simpa using h2,
        fun j hj => by omega⟩
    · refine ⟨i+1, by simpa using hiu, by simpa using hiv,
        by simpa using h0, by simpa using h2, ?_⟩
      intro j hj
      cases j with
      | zero => simpa using hle
      | succ j => simpa using hp j (by omega)

theorem coordLE_cons_iff (a b : Letter) (u v : Word) :
    coordLE (a :: u) (b :: v) ↔ a.val ≤ b.val ∧ coordLE u v := by
  constructor
  · intro h
    refine ⟨?_, ⟨by simpa using h.1, ?_⟩⟩
    · simpa using h.2 0 (by simp)
    · intro i hi
      simpa using h.2 (i+1) (by simp; omega)
  · rintro ⟨h, h'⟩
    refine ⟨by simpa using h'.1, ?_⟩
    intro i hi
    cases i with
    | zero => simpa using h
    | succ i => simpa using h'.2 i (by simpa using hi)

theorem wordPrec_append_iff {a b : Word} (hlen : a.length = b.length) (u v : Word) :
    wordPrec (a ++ u) (b ++ v) ↔
      wordPrec a b ∨ (coordLE a b ∧ wordPrec u v) := by
  induction a generalizing b with
  | nil =>
    cases b with
    | nil => simp [coordLE]
    | cons b bs => simp at hlen
  | cons a as ih =>
    cases b with
    | nil => simp at hlen
    | cons b bs =>
      have hlen' : as.length = bs.length := by simpa using hlen
      simp only [List.cons_append, wordPrec_cons_iff, coordLE_cons_iff,
        ih hlen']
      tauto

theorem wordPrec_common_prefix (p u v : Word) :
    wordPrec (p ++ u) (p ++ v) ↔ wordPrec u v := by
  rw [wordPrec_append_iff rfl]
  simp [wordPrec_irrefl, coordLE_refl]

/-- P(p): replace each c by R L c. -/
def blocks : Word → Word
  | [] => []
  | a :: u => 2 :: 0 :: a :: blocks u

/-- The extra neutral block is essential for comparisons of unequal lengths. -/
def framed (p : Word) : Word := blocks p ++ [2,0,1]

@[simp] theorem framed_nil : framed [] = [2,0,1] := rfl

@[simp] theorem framed_cons (a : Letter) (p : Word) :
    framed (a :: p) = 2 :: 0 :: a :: framed p := rfl

@[simp] theorem blocks_length (p : Word) : (blocks p).length = 3 * p.length := by
  induction p with
  | nil => rfl
  | cons a p ih => simp [blocks, ih]; omega

theorem framed_prec_iff (p q : Word) : wordPrec (framed p) (framed q) ↔ wordPrec p q := by
  induction p generalizing q with
  | nil =>
    cases q <;> simp [wordPrec_cons_iff] <;> norm_num
  | cons a p ih =>
    cases q with
    | nil => simp [wordPrec_cons_iff] <;> norm_num
    | cons b q =>
      simp [wordPrec_cons_iff, ih q]

theorem rooted_framed_prec_iff {a b : Word} (hlen : a.length = b.length)
    (p q : Word) :
    wordPrec (a ++ framed p) (b ++ framed q) ↔ wordPrec (a ++ p) (b ++ q) := by
  rw [wordPrec_append_iff hlen, wordPrec_append_iff hlen, framed_prec_iff]

def lowerBound (b p : Word) : Word := b ++ blocks p ++ [0]
def upperBound (b p : Word) : Word := b ++ blocks p ++ [2,2]

theorem block_sandwich (b p t : Word) :
    wordPrec (lowerBound b p) (b ++ blocks p ++ (2 :: 0 :: t)) ∧
    wordPrec (b ++ blocks p ++ (2 :: 0 :: t)) (upperBound b p) := by
  unfold lowerBound upperBound
  constructor
  · apply (wordPrec_common_prefix (b ++ blocks p) _ _).mpr
    norm_num [wordPrec_cons_iff]
  · apply (wordPrec_common_prefix (b ++ blocks p) _ _).mpr
    norm_num [wordPrec_cons_iff]

/-- The abstract order-theoretic part of the sandwich argument. -/
theorem sandwich_incomparable {P : Type*} [PartialOrder P] {l z u y : P}
    (hl : l < z) (hu : z < u) (hyl : ¬ y < l) (hly : ¬ l < y)
    (hyu : ¬ y < u) (huy : ¬ u < y) : ¬ y < z ∧ ¬ z < y := by
  exact ⟨fun h => hyu (lt_trans h hu), fun h => hly (lt_trans hl h)⟩

end PosetDiariesFatTrees
