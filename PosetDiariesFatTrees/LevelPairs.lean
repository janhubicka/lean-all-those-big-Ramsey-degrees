import PosetDiariesFatTrees.AppendDistance

/-! The compatible ordered pair of ternary words is determined by its two
directed distances. Here order and compatibility are stated coordinatewise
on a fixed level; the connection to the list-word interface is separate. -/
namespace PosetDiariesFatTrees

def levelCoordLE {n : Nat} (u v : LevelWord n) : Prop :=
  ∀ i, (u i).val ≤ (v i).val

def levelPrec {n : Nat} (u v : LevelWord n) : Prop :=
  ∃ i : Fin n, (u i).val = 0 ∧ (v i).val = 2 ∧
    ∀ j : Fin n, j.val < i.val → (u j).val ≤ (v j).val

def levelCompatible {n : Nat} (u v : LevelWord n) : Prop :=
  (∀ i, ¬ ((u i).val = 2 ∧ (v i).val = 0)) ∧
  (∀ i, (u i).val = 0 → (v i).val = 2 → levelCoordLE u v)

theorem delta_eq_two_iff {n : Nat} (u v : LevelWord n) :
    delta u v = 2 ↔ ∃ i, (u i).val = 0 ∧ (v i).val = 2 := by
  classical
  constructor
  · intro h
    by_contra! hnone
    have hb : delta u v ≤ 1 := by
      unfold delta
      apply Finset.sup_le_iff.mpr
      intro i _
      have hu := (u i).isLt
      have hv := (v i).isLt
      have hn := hnone i
      omega
    omega
  · rintro ⟨i, hu, hv⟩
    have h := coordinate_le_delta u v i
    have hb := delta_le_two u v
    omega

theorem levelCoordLE_iff_delta {n : Nat} (u v : LevelWord n) :
    levelCoordLE u v ↔ delta v u = 0 :=
  (delta_zero_iff v u).symm

theorem levelCompatible_iff_delta {n : Nat} (u v : LevelWord n) :
    levelCompatible u v ↔
      delta v u ≤ 1 ∧ (delta u v = 2 → delta v u = 0) := by
  constructor
  · rintro ⟨hr, hf⟩
    refine ⟨?_, ?_⟩
    · have hb := delta_le_two v u
      by_contra! hn
      have he : delta v u = 2 := by omega
      obtain ⟨i, hi, hj⟩ := (delta_eq_two_iff v u).mp he
      exact hr i ⟨hj, hi⟩
    · intro hd
      obtain ⟨i, hi, hj⟩ := (delta_eq_two_iff u v).mp hd
      exact (levelCoordLE_iff_delta u v).mp (hf i hi hj)
  · rintro ⟨hr, hf⟩
    refine ⟨?_, ?_⟩
    · rintro i ⟨hi, hj⟩
      have he := (delta_eq_two_iff v u).mpr ⟨i, hj, hi⟩
      omega
    · intro i hi hj
      exact (levelCoordLE_iff_delta u v).mpr
        (hf ((delta_eq_two_iff u v).mpr ⟨i, hi, hj⟩))

theorem levelPrec_iff_delta {n : Nat} {u v : LevelWord n}
    (hc : levelCompatible u v) : levelPrec u v ↔ delta u v = 2 := by
  constructor
  · rintro ⟨i, hi, hj, _⟩
    exact (delta_eq_two_iff u v).mpr ⟨i, hi, hj⟩
  · intro hd
    obtain ⟨i, hi, hj⟩ := (delta_eq_two_iff u v).mp hd
    exact ⟨i, hi, hj, fun j _ => hc.2 i hi hj j⟩

theorem levelCompatible_not_reverse {n : Nat} {u v : LevelWord n}
    (hc : levelCompatible u v) : ¬ levelPrec v u := by
  rintro ⟨i, hi, hj, _⟩
  exact hc.1 i ⟨hj, hi⟩

theorem delta_both_zero {n : Nat} {u v : LevelWord n}
    (h : delta u v = 0) (k : delta v u = 0) : u = v := by
  funext i
  apply Fin.ext
  exact Nat.le_antisymm ((delta_zero_iff v u).mp k i)
    ((delta_zero_iff u v).mp h i)

/-- A distinct compatible pair in lexicographic order has exactly the three
possible distance pairs of Lemma 3.2. The hypothesis excluding the reverse
coordinate order follows from lex order and distinctness. -/
theorem compatible_pair_cases {n : Nat} {u v : LevelWord n}
    (hc : levelCompatible u v) (hrev : ¬ levelCoordLE v u) :
    (delta u v = 2 ∧ delta v u = 0) ∨
    (delta u v = 1 ∧ delta v u = 0) ∨
    (delta u v = 1 ∧ delta v u = 1) := by
  obtain ⟨h₁, h₂⟩ := (levelCompatible_iff_delta u v).mp hc
  have h₃ := delta_le_two u v
  have h₄ : delta u v ≠ 0 := fun h =>
    hrev ((levelCoordLE_iff_delta v u).mpr h)
  by_cases h : delta u v = 2
  · exact Or.inl ⟨h, h₂ h⟩
  · have h5 : delta u v = 1 := by omega
    by_cases k : delta v u = 0
    · exact Or.inr (Or.inl ⟨h5, k⟩)
    · exact Or.inr (Or.inr ⟨h5, by omega⟩)

/-- The two directed distances determine and are determined by the two
coordinate-order relations and the forward strict coded order on compatible
pairs. The reverse strict order is impossible in this orientation. -/
theorem compatible_pair_invariants {n m : Nat}
    {u v : LevelWord n} {u' v' : LevelWord m}
    (hc : levelCompatible u v) (hc' : levelCompatible u' v') :
    (delta u v = delta u' v' ∧ delta v u = delta v' u') ↔
      ((levelCoordLE u v ↔ levelCoordLE u' v') ∧
       (levelCoordLE v u ↔ levelCoordLE v' u') ∧
       (levelPrec u v ↔ levelPrec u' v')) := by
  simp only [levelCoordLE_iff_delta, levelPrec_iff_delta hc, levelPrec_iff_delta hc']
  constructor
  · rintro ⟨h, k⟩
    rw [h, k]
    exact ⟨Iff.rfl, Iff.rfl, Iff.rfl⟩
  · rintro ⟨h, k, j⟩
    have hb := delta_le_two u v
    have hb' := delta_le_two u' v'
    have hr := ((levelCompatible_iff_delta u v).mp hc).1
    have hr' := ((levelCompatible_iff_delta u' v').mp hc').1
    constructor
    · by_cases hz : delta u v = 0
      · have hh := k.mp hz
        omega
      · by_cases ht : delta u v = 2
        · have hh := j.mp ht
          omega
        · have hz' : delta u' v' ≠ 0 := fun e => hz (k.mpr e)
          have ht' : delta u' v' ≠ 2 := fun e => ht (j.mpr e)
          omega
    · by_cases hz : delta v u = 0
      · have hh := h.mp hz
        omega
      · have hz' : delta v' u' ≠ 0 := fun e => hz (h.mpr e)
        omega

/-- Pairwise version of the boring-extension characterisation. The append
preserves the old lex order of distinct words automatically; the other
level structure relations are exactly the invariants in this statement. -/
theorem boring_pair_iff {n : Nat} {u v : LevelWord n}
    (hc : levelCompatible u v) (a b : Letter) :
    (b.val ≤ a.val + delta u v ∧ a.val ≤ b.val + delta v u) ↔
      (levelCompatible (Fin.snoc (α := fun _ => Letter) u a) (Fin.snoc (α := fun _ => Letter) v b) ∧
       (levelCoordLE u v ↔ levelCoordLE (Fin.snoc (α := fun _ => Letter) u a) (Fin.snoc (α := fun _ => Letter) v b)) ∧
       (levelCoordLE v u ↔ levelCoordLE (Fin.snoc (α := fun _ => Letter) v b) (Fin.snoc (α := fun _ => Letter) u a)) ∧
       (levelPrec u v ↔ levelPrec (Fin.snoc (α := fun _ => Letter) u a) (Fin.snoc (α := fun _ => Letter) v b))) := by
  constructor
  · rintro ⟨h, k⟩
    have hd := (delta_snoc_eq_iff u v a b).mpr h
    have hr := (delta_snoc_eq_iff v u b a).mpr k
    have hc' : levelCompatible (Fin.snoc (α := fun _ => Letter) u a) (Fin.snoc (α := fun _ => Letter) v b) := by
      apply (levelCompatible_iff_delta _ _).mpr
      rw [hd, hr]
      exact (levelCompatible_iff_delta u v).mp hc
    exact ⟨hc', (compatible_pair_invariants hc hc').mp ⟨hd.symm, hr.symm⟩⟩
  · rintro ⟨hc', h⟩
    obtain ⟨hd, hr⟩ := (compatible_pair_invariants hc hc').mpr h
    exact ⟨(delta_snoc_eq_iff u v a b).mp hd.symm,
      (delta_snoc_eq_iff v u b a).mp hr.symm⟩

end PosetDiariesFatTrees
