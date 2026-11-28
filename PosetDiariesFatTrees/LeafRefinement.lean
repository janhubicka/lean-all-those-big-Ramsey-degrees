import PosetDiariesFatTrees.RefinementTermination

/-! The leaf-removal part of the doubled-code refinement. At a
leaf level remove exactly its image and append X to all other
images, before performing the finite refinement of the next
source level. This fixes the precise type-complete cut. -/
namespace PosetDiariesFatTrees.LevelRefinement

theorem parent_range_without_leaf {S : Set Word} (ha : PrefixAntichain S)
    (n : Nat) (w : level S n) (hw : w.val ∈ S)
    (hunique : ∀ u ∈ S, u.length = n → u = w.val) :
    Set.range (levelParent S n) = {v : level S n | v ≠ w} := by
  ext v
  constructor
  · rintro ⟨x,rfl⟩
    intro he
    have hp : (levelParent S n x).val <+: x.val := List.take_prefix _ _
    rw [he] at hp
    exact ((leaf_iff_no_child ha w.property).mp hw) ⟨x.val,x.property,hp⟩
  · intro hne
    have hnot : v.val ∉ S := fun h => hne (Subtype.ext (hunique _ h v.property.2))
    have hsome : ∃ u ∈ level S (n+1), v.val <+: u := by
      by_contra h'
      exact hnot ((leaf_iff_no_child ha v.property).mpr h')
    obtain ⟨u,hu,hp⟩ := hsome
    refine ⟨⟨u,hu⟩,Subtype.ext ?_⟩
    change u.take n = v.val
    have h := List.prefix_iff_eq_take.mp hp
    rw [v.property.2] at h
    exact h.symm

theorem leaf_parentState_range {S : Set Word} (ha : PrefixAntichain S)
    (n h : Nat) (g : level S n → Word) (hg : Function.Injective g)
    (hlen : ∀ u, (g u).length = h)
    (hlex : ∀ u v : level S n, lexLT u.val v.val → lexLT (g u) (g v))
    (hdist : ∀ u v : level S n, wordDelta (g u) (g v) = wordDelta u.val v.val)
    (w : level S n) (hw : w.val ∈ S)
    (hunique : ∀ u ∈ S, u.length = n → u = w.val)
    (hrel : ∀ u : level S n, u ≠ w → related (g w) (g u)) :
    ∃ f : State (level S (n+1)),
      f.height = h+1 ∧
      leafEvent (Set.range g) (Set.range f.map) ∧
      (∀ x, f.map x = g (levelParent S n x) ++ [1]) := by
  let g' (u : level S n) := g u ++ [1]
  have hl (u : level S n) : (g' u).length = h+1 := by simp [g',hlen]
  have hlex' (u v : level S n) (h : lexLT u.val v.val) :
      lexLT (g' u) (g' v) :=
    lexLT_extend_prefix ((hlen u).trans (hlen v).symm) (hlex u v h)
      (List.prefix_append _ _) (List.prefix_append _ _)
  have hd (u v : level S n) : wordDelta (g' u) (g' v) = wordDelta u.val v.val := by
    unfold g'
    rw [wordDelta_append_letter ((hlen u).trans (hlen v).symm),hdist]
    simp
  let f := parentState S n (h+1) g' hl hlex' hd
  refine ⟨f,rfl,⟨g w,⟨w,rfl⟩,?_,?_⟩,fun _ => rfl⟩
  · rintro u ⟨v,rfl⟩ hne
    exact hrel v (fun he => hne (congrArg g he))
  · ext z
    constructor
    · rintro ⟨x,rfl⟩
      let v := levelParent S n x
      have hv : v ∈ Set.range (levelParent S n) := ⟨x,rfl⟩
      rw [parent_range_without_leaf ha n w hw hunique] at hv
      exact ⟨g v,⟨⟨v,rfl⟩,fun he => hv (hg he)⟩,rfl⟩
    · rintro ⟨u,⟨⟨v,rfl⟩,hne⟩,rfl⟩
      have hv : v ∈ Set.range (levelParent S n) := by
        rw [parent_range_without_leaf ha n w hw hunique]
        exact fun he => hne (congrArg g he)
      obtain ⟨x,hx⟩ := hv
      exact ⟨x,by change g (levelParent S n x) ++ [1] = g v ++ [1]; rw [hx]⟩

/-- After the explicit leaf step the remaining finite refinement
has only splitting and relation events. In particular the
intermediate level immediately after the leaf is never absorbed
into a later refinement step. -/
theorem refine_after_leaf {S : Set Word} (ha : PrefixAntichain S)
    (hc : PairwiseCompatible S) (n h : Nat)
    (g : level S n → Word) (hg : Function.Injective g)
    (hlen : ∀ u, (g u).length = h)
    (hlex : ∀ u v : level S n, lexLT u.val v.val → lexLT (g u) (g v))
    (hdist : ∀ u v : level S n, wordDelta (g u) (g v) = wordDelta u.val v.val)
    (w : level S n) (hw : w.val ∈ S)
    (hunique : ∀ u ∈ S, u.length = n → u = w.val)
    (hrel : ∀ u : level S n, u ≠ w → related (g w) (g u)) :
    ∃ f k : State (level S (n+1)),
      f.height = h+1 ∧ leafEvent (Set.range g) (Set.range f.map) ∧
      Path f k ∧ Complete k ∧
      (∀ x, g (levelParent S n x) <+: k.map x) := by
  obtain ⟨f,hf,hleaf,hmap⟩ := leaf_parentState_range ha n h g hg hlen hlex hdist w hw hunique hrel
  obtain ⟨k,hpath,hcomplete⟩ := finite_refinement f
    (fun u v => u.property.2.trans v.property.2.symm) (compatible_level hc (n+1))
  refine ⟨f,k,hf,hleaf,hpath,hcomplete,?_⟩
  intro x
  have hp : g (levelParent S n x) <+: f.map x := by
    rw [hmap x]
    exact List.prefix_append _ _
  exact hp.trans (hpath.prefixes x)

end PosetDiariesFatTrees.LevelRefinement
