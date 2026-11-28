import PosetDiariesFatTrees.LevelPairs
import PosetDiariesFatTrees.WordOrder

/-! The finite-coordinate and list representations express the same
relations. In particular the append-distance lemma applies to diary levels. -/
namespace PosetDiariesFatTrees

theorem coord_ofFn {n : Nat} (u : LevelWord n) (i : Nat) (hi : i < n) :
    coord (List.ofFn u) i = (u ⟨i, hi⟩).val := by
  simp [coord, List.getElem?_ofFn, hi]

theorem coordLE_ofFn_iff {n : Nat} (u v : LevelWord n) :
    coordLE (List.ofFn u) (List.ofFn v) ↔ levelCoordLE u v := by
  constructor
  · intro h i
    have hi := i.isLt
    have he := h.2 i.val (by simpa using hi)
    rw [coord_ofFn u i.val hi, coord_ofFn v i.val hi] at he
    exact he
  · intro h
    refine ⟨by simp, ?_⟩
    intro i hi
    have hin : i < n := by simpa using hi
    rw [coord_ofFn u i hin, coord_ofFn v i hin]
    exact h ⟨i, hin⟩

theorem wordPrec_ofFn_iff {n : Nat} (u v : LevelWord n) :
    wordPrec (List.ofFn u) (List.ofFn v) ↔ levelPrec u v := by
  constructor
  · rintro ⟨i, hi, hj, h0, h2, hp⟩
    have hin : i < n := by simpa using hi
    refine ⟨⟨i, hin⟩, ?_, ?_, ?_⟩
    · simpa [coord_ofFn u i hin] using h0
    · simpa [coord_ofFn v i hin] using h2
    · intro j hj
      have h := hp j.val hj
      rw [coord_ofFn u j.val j.isLt, coord_ofFn v j.val j.isLt] at h
      exact h
  · rintro ⟨i, h0, h2, hp⟩
    refine ⟨i.val, by simpa using i.isLt, by simpa using i.isLt, ?_, ?_, ?_⟩
    · simpa [coord_ofFn u i.val i.isLt] using h0
    · simpa [coord_ofFn v i.val i.isLt] using h2
    · intro j hj
      have hjn : j < n := lt_trans hj i.isLt
      rw [coord_ofFn u j hjn, coord_ofFn v j hjn]
      exact hp ⟨j,hjn⟩ hj

theorem compatible_ofFn_iff {n : Nat} (u v : LevelWord n) :
    compatible (List.ofFn u) (List.ofFn v) ↔ levelCompatible u v := by
  constructor
  · intro h
    refine ⟨?_, ?_⟩
    · intro i hi
      have hc := h.1 i.val (by simpa using i.isLt) (by simpa using i.isLt)
      apply hc
      simpa [coord_ofFn u i.val i.isLt, coord_ofFn v i.val i.isLt] using hi
    · intro i h0 h2 j
      have hc := h.2 i.val (by simpa using i.isLt) (by simpa using i.isLt)
        (by simpa [coord_ofFn u i.val i.isLt] using h0)
        (by simpa [coord_ofFn v i.val i.isLt] using h2)
        j.val (by simpa using j.isLt) (by simpa using j.isLt)
      simpa [coord_ofFn u j.val j.isLt, coord_ofFn v j.val j.isLt] using hc
  · intro h
    refine ⟨?_, ?_⟩
    · intro i hi hj hp
      have hin : i < n := by simpa using hi
      apply h.1 ⟨i,hin⟩
      simpa [coord_ofFn u i hin, coord_ofFn v i hin] using hp
    · intro i hi hj h0 h2 j hj₁ hj₂
      have hin : i < n := by simpa using hi
      have hjn : j < n := by simpa using hj₁
      rw [coord_ofFn u j hjn, coord_ofFn v j hjn]
      apply h.2 ⟨i,hin⟩
      · simpa [coord_ofFn u i hin] using h0
      · simpa [coord_ofFn v i hin] using h2

theorem ofFn_snoc {n : Nat} (u : LevelWord n) (a : Letter) :
    List.ofFn (Fin.snoc (α := fun _ => Letter) u a) = List.ofFn u ++ [a] := by
  rw [List.ofFn_succ_last]
  simp

/-- The pairwise boring-extension equivalence expressed in the actual word
relations, rather than only in the auxiliary finite-coordinate representation. -/
theorem boring_word_pair_iff {n : Nat} {u v : LevelWord n}
    (hc : compatible (List.ofFn u) (List.ofFn v)) (a b : Letter) :
    (b.val ≤ a.val + delta u v ∧ a.val ≤ b.val + delta v u) ↔
      (compatible (List.ofFn u ++ [a]) (List.ofFn v ++ [b]) ∧
       (coordLE (List.ofFn u) (List.ofFn v) ↔
         coordLE (List.ofFn u ++ [a]) (List.ofFn v ++ [b])) ∧
       (coordLE (List.ofFn v) (List.ofFn u) ↔
         coordLE (List.ofFn v ++ [b]) (List.ofFn u ++ [a])) ∧
       (wordPrec (List.ofFn u) (List.ofFn v) ↔
         wordPrec (List.ofFn u ++ [a]) (List.ofFn v ++ [b]))) := by
  simp only [← ofFn_snoc, compatible_ofFn_iff, coordLE_ofFn_iff, wordPrec_ofFn_iff]
  exact boring_pair_iff ((compatible_ofFn_iff u v).mp hc) a b

end PosetDiariesFatTrees
