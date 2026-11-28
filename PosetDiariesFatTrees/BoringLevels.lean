import PosetDiariesFatTrees.InterestingTransport
import Mathlib.Data.Set.Card

/-! The converse direction of the boring-level criterion.
At a level with no leaf, the parent map is surjective. If consecutive
level structures are isomorphic, finiteness makes that parent map
bijective. The uniqueness of an increasing bijection identifies it
with the inverse of the given isomorphism. On compatible levels the
relations recover the two directed distances. -/
namespace PosetDiariesFatTrees

theorem lexLT_trans {u v w : Word} (h : lexLT u v) (h' : lexLT v w) :
    lexLT u w :=
  List.lex_trans (fun hab hbc => Nat.lt_trans hab hbc) h h'

instance finiteWordLevel (S : Set Word) (n : Nat) : Finite (level S n) := by
  let f : level S n → (Fin n → Letter) := fun u i => letterAt u.val i.val
  apply Finite.of_injective f
  intro u v h
  apply Subtype.ext
  apply List.ext_getElem (u.property.2.trans v.property.2.symm)
  intro i hi hj
  have hin : i < n := by rw [← u.property.2]; exact hi
  have he := congrFun h (⟨i,hin⟩ : Fin n)
  change letterAt u.val i = letterAt v.val i at he
  rwa [letterAt_get _ _ hi,letterAt_get _ _ hj] at he

/-- Finite strict linear orders have no nontrivial increasing
permutations, stated directly for the lex relation on a word subset. -/
theorem lex_permutation_eq_id {B : Set Word} [Finite B] (e : B ≃ B)
    (he : ∀ x y : B, lexLT x.val y.val ↔ lexLT (e x).val (e y).val) :
    ∀ x : B, e x = x := by
  classical
  let L (x : B) : Set B := {y | lexLT y.val x.val}
  have hrank (x : B) : (L (e x)).ncard = (L x).ncard := by
    have him : e '' L x = L (e x) := by
      ext y
      constructor
      · rintro ⟨z,hz,rfl⟩
        exact (he z x).mp hz
      · intro hy
        refine ⟨e.symm y,?_ ,e.apply_symm_apply y⟩
        apply (he (e.symm y) x).mpr
        change lexLT y.val (e x).val at hy
        simpa only [Equiv.apply_symm_apply] using hy
    rw [← him, Set.ncard_image_of_injective _ e.injective]
  have hstrict (x y : B) (hxy : lexLT x.val y.val) :
      (L x).ncard < (L y).ncard := by
    have hs : L x ⊆ L y := fun z hz => lexLT_trans hz hxy
    have hn : L x ≠ L y := by
      intro hh
      have hx : x ∈ L y := hxy
      rw [← hh] at hx
      exact lexLT_ne hx rfl
    exact Set.ncard_lt_ncard (lt_of_le_of_ne hs hn) (Set.toFinite _)
  intro x
  have hr := hrank x
  rcases lexLT_trichotomy (e x).val x.val with h | h | h
  · have ht := hstrict (e x) x h
    omega
  · exact Subtype.ext h
  · have ht := hstrict x (e x) h
    omega

/-- A level isomorphism between compatible equal-length sets preserves
the directed distance. Both orders, not just the coded order, matter. -/
theorem LevelIso.distance_pair {B C : Set Word} {n m : Nat}
    (e : LevelIso B C) (hB : ∀ u ∈ B, u.length = n)
    (hC : ∀ u ∈ C, u.length = m)
    (x y : B) (cB : CompatiblePair x.val y.val)
    (cC : CompatiblePair (e.equiv x).val (e.equiv y).val) :
    wordDelta (e.equiv x).val (e.equiv y).val = wordDelta x.val y.val := by
  have hl := (hB x.val x.property).trans (hB y.val y.property).symm
  have hl' := (hC (e.equiv x).val (e.equiv x).property).trans
    (hC (e.equiv y).val (e.equiv y).property).symm
  have h0 : wordDelta x.val y.val = 0 ↔
      wordDelta (e.equiv x).val (e.equiv y).val = 0 :=
    (coordLE_iff_wordDelta hl.symm).symm.trans
      ((e.coord_iff y x).trans (coordLE_iff_wordDelta hl'.symm))
  rcases lexLT_trichotomy x.val y.val with h | h | h
  · have hc := cB.1 h
    have hc' := cC.1 ((e.lex_iff x y).mp h)
    have h2 : wordDelta x.val y.val = 2 ↔
        wordDelta (e.equiv x).val (e.equiv y).val = 2 :=
      (compatible_prec_iff_wordDelta hc).symm.trans
        ((e.prec_iff x y).trans (compatible_prec_iff_wordDelta hc'))
    have hb := wordDelta_le_two x.val y.val
    have hb' := wordDelta_le_two (e.equiv x).val (e.equiv y).val
    by_cases hz : wordDelta x.val y.val = 0
    · rw [hz,h0.mp hz]
    · by_cases ht : wordDelta x.val y.val = 2
      · rw [ht,h2.mp ht]
      · have hz' := fun h' => hz (h0.mpr h')
        have ht' := fun h' => ht (h2.mpr h')
        omega
  · have he : x = y := Subtype.ext h
    subst y
    rw [wordDelta_self,wordDelta_self]
  · have hc := cB.2 h
    have hc' := cC.2 ((e.lex_iff y x).mp h)
    have hb := ((compatible_iff_wordDelta _ _).mp hc).1
    have hb' := ((compatible_iff_wordDelta _ _).mp hc').1
    by_cases hz : wordDelta x.val y.val = 0
    · rw [hz,h0.mp hz]
    · have hz' := fun h' => hz (h0.mpr h')
      omega

theorem LevelIso.distance {B C : Set Word} {n m : Nat}
    (e : LevelIso B C) (hB : ∀ u ∈ B, u.length = n)
    (hC : ∀ u ∈ C, u.length = m)
    (cB : PairwiseCompatible B) (cC : PairwiseCompatible C)
    (x y : B) :
    wordDelta (e.equiv x).val (e.equiv y).val = wordDelta x.val y.val :=
  e.distance_pair hB hC x y
    ⟨cB _ x.property _ y.property,cB _ y.property _ x.property⟩
    ⟨cC _ (e.equiv x).property _ (e.equiv y).property,
      cC _ (e.equiv y).property _ (e.equiv x).property⟩

/-- The natural parent map on prefix levels. -/
def levelParent (S : Set Word) (n : Nat) : level S (n+1) → level S n :=
  fun v => ⟨v.val.take n, by
    obtain ⟨⟨w,hw,hp⟩,hv⟩ := v.property
    exact ⟨⟨w,hw,(List.take_prefix _ _).trans hp⟩,by simp [hv]⟩⟩

theorem levelParent_surjective {S : Set Word} {n : Nat}
    (hleaf : ¬ ∃ w ∈ S, w.length = n) :
    Function.Surjective (levelParent S n) := by
  intro u
  obtain ⟨⟨w,hw,hp⟩,hu⟩ := u.property
  have hlen := hp.length_le
  have hwlen : n < w.length := by
    by_contra! h
    exact hleaf ⟨w,hw,by omega⟩
  let v : level S (n+1) := ⟨w.take (n+1),
    ⟨⟨w,hw,List.take_prefix _ _⟩,by simp [show n+1 ≤ w.length by omega]⟩⟩
  refine ⟨v,Subtype.ext ?_⟩
  change (w.take (n+1)).take n = u.val
  rw [List.take_take, Nat.min_eq_left (Nat.le_succ _)]
  have he := List.prefix_iff_eq_take.mp hp
  rw [hu] at he
  exact he.symm

/-- At a boring level the natural truncation is the given level
isomorphism's inverse. This statement holds even for empty levels. -/
theorem boring_parent_eq {S : Set Word} {n : Nat}
    (e : LevelIso (level S n) (level S (n+1)))
    (hleaf : ¬ ∃ w ∈ S, w.length = n) :
    ∀ x : level S (n+1), levelParent S n x = e.equiv.symm x := by
  classical
  let p := levelParent S n
  have hs : Function.Surjective p := levelParent_surjective hleaf
  have hi : Function.Injective p :=
    (Finite.injective_iff_surjective_of_equiv e.equiv.symm).mpr hs
  let E : level S (n+1) ≃ level S n := Equiv.ofBijective p ⟨hi,hs⟩
  have hlex (x y : level S (n+1)) :
      lexLT x.val y.val ↔ lexLT (p x).val (p y).val := by
    have hlen : (p x).val.length = (p y).val.length :=
      (p x).property.2.trans (p y).property.2.symm
    have hpx : (p x).val <+: x.val := List.take_prefix _ _
    have hpy : (p y).val <+: y.val := List.take_prefix _ _
    refine ⟨?_,fun hh => lexLT_extend_prefix hlen hh hpx hpy⟩
    intro hh
    apply lexLT_reflect_prefix hlen _ hh hpx hpy
    intro h
    exact lexLT_ne hh (congrArg Subtype.val (hi (Subtype.ext h)))
  let Q := e.equiv.trans E
  have hQ (x y : level S n) :
      lexLT x.val y.val ↔ lexLT (Q x).val (Q y).val :=
    (e.lex_iff x y).trans (hlex (e.equiv x) (e.equiv y))
  intro x
  have he := lex_permutation_eq_id Q hQ (e.equiv.symm x)
  change p (e.equiv (e.equiv.symm x)) = e.equiv.symm x at he
  rwa [Equiv.apply_symm_apply] at he

theorem boring_level_distance {S : Set Word} (hc : PairwiseCompatible S)
    {n : Nat} (hb : ¬ Interesting S n) (x y : level S (n+1)) :
    wordDelta x.val y.val = wordDelta (x.val.take n) (y.val.take n) := by
  classical
  have h := not_or.mp (fun h => hb ((interesting_iff_of_compatible hc n).mpr h))
  obtain ⟨e⟩ := Classical.not_not.mp h.1
  have he := LevelIso.distance e.symm
    (fun u hu => hu.2) (fun u hu => hu.2)
    (compatible_level hc (n+1)) (compatible_level hc n) x y
  have hx := boring_parent_eq e h.2 x
  have hy := boring_parent_eq e h.2 y
  change wordDelta (e.equiv.symm x).val (e.equiv.symm y).val =
    wordDelta x.val y.val at he
  rw [← hx,← hy] at he
  exact he.symm

end PosetDiariesFatTrees
