import PosetDiariesFatTrees.CompressionDistance

/-! Compatibility of pairs and their common prefixes. -/
namespace PosetDiariesFatTrees

theorem compatible_self (u : Word) : compatible u u := by
  apply (compatible_iff_wordDelta _ _).mpr
  rw [wordDelta_self]
  decide

theorem compatiblePair_symm {u v : Word} :
    CompatiblePair u v ↔ CompatiblePair v u :=
  and_comm

theorem compatiblePair_of_eq {u v : Word} (h : u = v) : CompatiblePair u v := by
  subst v
  exact ⟨fun _ => compatible_self _,fun _ => compatible_self _⟩

/-- The pairwise compatibility of all equal-length prefixes implies
the compatibility of words even when their lengths differ. -/
theorem compatible_of_commonCut {u v : Word} (hl : lexLT u v)
    (h : CompatiblePair (u.take (min u.length v.length)) (v.take (min u.length v.length))) :
    compatible u v := by
  let k := min u.length v.length
  have hp : u.take k <+: u := List.take_prefix _ _
  have hq : v.take k <+: v := List.take_prefix _ _
  have hlen : (u.take k).length = (v.take k).length := by
    simp [k,Nat.min_assoc,Nat.min_left_comm,Nat.min_comm]
  have hc : compatible (u.take k) (v.take k) := by
    by_cases he : u.take k = v.take k
    · rw [he]
      exact compatible_self _
    · exact h.1 (lexLT_reflect_prefix hlen he hl hp hq)
  apply (compatible_iff_wordDelta _ _).mpr
  rw [← wordDelta_take_common u v (rfl : k = min u.length v.length),
    ← wordDelta_take_common v u (show k = min v.length u.length from min_comm _ _)]
  exact (compatible_iff_wordDelta _ _).mp hc

theorem family_compatible_of_levels {S : Set Word}
    (h : ∀ n, PairwiseCompatible (level S n)) : PairwiseCompatible S := by
  intro u hu v hv hl
  apply compatible_of_commonCut hl
  let k := min u.length v.length
  have hU := prefix_level_of_leaf hu (min_le_left u.length v.length)
  have hV := prefix_level_of_leaf hv (min_le_right u.length v.length)
  exact ⟨h k _ hU _ hV,h k _ hV _ hU⟩

end PosetDiariesFatTrees
