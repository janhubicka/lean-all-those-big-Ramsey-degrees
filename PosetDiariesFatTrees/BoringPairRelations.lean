import PosetDiariesFatTrees.CompatibilityBasics
import PosetDiariesFatTrees.ShapeMaps
import PosetDiariesFatTrees.StepRigidity

/-! Pairwise consequences of a boring level. -/
namespace PosetDiariesFatTrees

theorem compatiblePair_of_family {S : Set Word} (hc : PairwiseCompatible S)
    {u v : Word} (hu : u ∈ S) (hv : v ∈ S) : CompatiblePair u v :=
  ⟨hc _ hu _ hv,hc _ hv _ hu⟩

theorem compatiblePair_common_prefix {u v U V : Word}
    (h : CompatiblePair U V) (hlen : u.length = v.length)
    (hu : u <+: U) (hv : v <+: V) : CompatiblePair u v :=
  ⟨fun hl => compatible_prefix (h.1 (lexLT_extend_prefix hlen hl hu hv)) hu hv,
   fun hl => compatible_prefix (h.2 (lexLT_extend_prefix hlen.symm hl hv hu)) hv hu⟩

theorem relativeShape_equal_lengths (S : Set Word) (l : Nat)
    {u v : Word} (h : u.length = v.length) :
    (relativeShape S l u).length = (relativeShape S l v).length := by
  rw [relativeShape_retained,relativeShape_retained,List.length_map,List.length_map,h]

theorem boring_pair_preserved {S : Set Word} {n : Nat}
    (hb : ¬ Interesting S n) (x y : level S (n+1)) :
    (lexLT x.val y.val ↔ lexLT (x.val.take n) (y.val.take n)) ∧
    (CompatiblePair x.val y.val ↔ CompatiblePair (x.val.take n) (y.val.take n)) := by
  classical
  have hn : ¬ ∃ w ∈ S, w.length = n := fun h => hb (Or.inr (Or.inr h))
  have hiso : Nonempty (LevelIso (level S n) (level S (n+1))) := by
    by_contra h
    exact hb (Or.inl h)
  obtain ⟨e⟩ := hiso
  have hx := boring_parent_eq e hn x
  have hy := boring_parent_eq e hn y
  have hl := e.symm.lex_iff x y
  change lexLT x.val y.val ↔ lexLT (e.equiv.symm x).val (e.equiv.symm y).val at hl
  rw [← hx,← hy] at hl
  refine ⟨hl,?_⟩
  constructor
  · intro hc
    exact compatiblePair_common_prefix hc
      ((levelParent S n x).property.2.trans (levelParent S n y).property.2.symm)
      (List.take_prefix _ _) (List.take_prefix _ _)
  · intro hc
    by_contra h
    exact hb (Or.inr (Or.inl ⟨x.val,x.property,y.val,y.property,h,hc⟩))

theorem boring_pair_distance {S : Set Word} {n : Nat}
    (hb : ¬ Interesting S n) (x y : level S (n+1))
    (hc : CompatiblePair (x.val.take n) (y.val.take n)) :
    wordDelta x.val y.val = wordDelta (x.val.take n) (y.val.take n) := by
  classical
  have hn : ¬ ∃ w ∈ S, w.length = n := fun h => hb (Or.inr (Or.inr h))
  have hiso : Nonempty (LevelIso (level S n) (level S (n+1))) := by
    by_contra h
    exact hb (Or.inl h)
  obtain ⟨e⟩ := hiso
  have hx := boring_parent_eq e hn x
  have hy := boring_parent_eq e hn y
  have hc' := (boring_pair_preserved hb x y).2.mpr hc
  have hc'' : CompatiblePair (e.equiv.symm x).val (e.equiv.symm y).val := by
    rw [← hx,← hy]
    exact hc
  have he := e.symm.distance_pair (fun _ h => h.2) (fun _ h => h.2) x y hc' hc''
  change wordDelta (e.equiv.symm x).val (e.equiv.symm y).val = wordDelta x.val y.val at he
  rw [← hx,← hy] at he
  exact he.symm

theorem lexLT_snoc_iff_same (w : Word) (a b : Letter) :
    lexLT (w ++ [a]) (w ++ [b]) ↔ a.val < b.val := by
  refine ⟨?_,lexLT_snoc_same⟩
  intro hl
  by_contra! hn
  rcases lt_or_eq_of_le hn with h | h
  · exact lexLT_asymm hl (lexLT_snoc_same h)
  · have he : a = b := Fin.ext h.symm
    exact lexLT_ne hl (by rw [he])

end PosetDiariesFatTrees
