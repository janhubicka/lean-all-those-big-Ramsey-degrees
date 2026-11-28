import PosetDiariesFatTrees.RefinementRelations

/-! Termination of the finite diary refinement. Its output is a
literal finite path of diary events and an isomorphism of the
target level with the final level. The same construction works
after deleting a leaf from the preceding source level. -/
namespace PosetDiariesFatTrees.LevelRefinement

variable {B : Set Word} [Finite B]

def Complete (f : State B) : Prop :=
  Function.Injective f.map ∧
    (∀ x y, ¬ MissingPerp f x y) ∧ (∀ x y, ¬ MissingPrec f x y)

theorem complete_or_step (f : State B)
    (hlen : ∀ x y : B, x.val.length = y.val.length)
    (hc : PairwiseCompatible B) : Complete f ∨ ∃ g : State B, Step f g := by
  classical
  by_cases hf : Function.Injective f.map
  · by_cases hp : ∃ x y, MissingPerp f x y
    · exact Or.inr (perp_step f hf hlen hc hp)
    · have hcomp : ∀ x y, ¬ MissingPerp f x y := by
        intro x y h
        exact hp ⟨x,y,h⟩
      by_cases hq : ∃ x y, MissingPrec f x y
      · exact Or.inr (prec_step f hf hlen hc hcomp hq)
      · exact Or.inl ⟨hf,hcomp,fun x y h => hq ⟨x,y,h⟩⟩
  · exact Or.inr (split_step f hlen hf)

noncomputable def State.levelIso (f : State B) (hc : PairwiseCompatible B)
    (h : Complete f) : LevelIso B (Set.range f.map) where
  equiv := Equiv.ofInjective f.map h.1
  lex_iff x y := ⟨f.lex_strict h.1,f.lex_reflect⟩
  prec_iff x y := ⟨fun hp => by
    by_contra hn
    exact h.2.2 x y ⟨hp,hn⟩,
    f.prec_reflect hc⟩
  coord_iff x y := ⟨f.coord_preserve,coord_complete f h.1 h.2.1⟩

inductive Path : State B → State B → Prop
  | nil (f : State B) : Path f f
  | cons {f g k : State B} : Step f g → Path g k → Path f k

theorem Path.prefixes {f g : State B} (p : Path f g) (x : B) :
    f.map x <+: g.map x := by
  induction p with
  | nil => exact List.prefix_rfl
  | cons h _ ih => exact (h.prefixes x).trans ih

theorem Path.height_le {f g : State B} (p : Path f g) :
    f.height ≤ g.height := by
  induction p with
  | nil => exact le_rfl
  | cons h _ ih =>
    have he := h.next_height
    omega

/-- The target-score deficit strictly decreases at each step, and
all scores are bounded by the fixed finite target score. -/
theorem finite_refinement (f : State B)
    (hlen : ∀ x y : B, x.val.length = y.val.length)
    (hc : PairwiseCompatible B) :
    ∃ g : State B, Path f g ∧ Complete g := by
  classical
  have h (n : Nat) : ∀ f : State B, targetScore B-f.score = n →
      ∃ g : State B, Path f g ∧ Complete g := by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro f he
      rcases complete_or_step f hlen hc with hcomplete | ⟨g,hstep⟩
      · exact ⟨f,Path.nil f,hcomplete⟩
      · have hscore := hstep.progress
        have hbound := g.score_le
        have hlt : targetScore B-g.score < n := by omega
        obtain ⟨k,hpath,hcomplete⟩ := ih _ hlt g rfl
        exact ⟨k,Path.cons hstep hpath,hcomplete⟩
  exact h _ f rfl

/-- The initial state for refining one source level to its successor
level is the image of the natural parent map. This theorem needs
only the preceding level isometry; it does not assume injectivity
of the parent map. -/
def parentState (S : Set Word) (n h : Nat)
    (g : level S n → Word)
    (hlen : ∀ u, (g u).length = h)
    (hlex : ∀ u v : level S n, lexLT u.val v.val → lexLT (g u) (g v))
    (hdist : ∀ u v : level S n, wordDelta (g u) (g v) = wordDelta u.val v.val) :
    State (level S (n+1)) where
  height := h
  map x := g (levelParent S n x)
  length_eq x := hlen _
  lex_weak x y hxy := by
    let a := levelParent S n x
    let b := levelParent S n y
    by_cases he : a.val = b.val
    · exact Or.inl (congrArg g (Subtype.ext he))
    · exact Or.inr (hlex a b (lexLT_reflect_prefix
        (a.property.2.trans b.property.2.symm) he hxy
        (List.take_prefix _ _) (List.take_prefix _ _)))
  bound x y := by
    rw [hdist]
    exact wordDelta_prefix_le (List.take_prefix _ _) (List.take_prefix _ _)

/-- Refine a consecutive level using an explicit event path. Any
leaf removal must occur before invoking this theorem. -/
theorem refine_next_level (S : Set Word) (hc : PairwiseCompatible S)
    (n h : Nat) (g : level S n → Word)
    (hlen : ∀ u, (g u).length = h)
    (hlex : ∀ u v : level S n, lexLT u.val v.val → lexLT (g u) (g v))
    (hdist : ∀ u v : level S n, wordDelta (g u) (g v) = wordDelta u.val v.val) :
    ∃ f : State (level S (n+1)),
      Path (parentState S n h g hlen hlex hdist) f ∧
      Complete f ∧
      (∀ x, g (levelParent S n x) <+: f.map x) := by
  obtain ⟨f,hpath,hcomplete⟩ := finite_refinement
    (parentState S n h g hlen hlex hdist)
    (fun x y => x.property.2.trans y.property.2.symm)
    (compatible_level hc (n+1))
  exact ⟨f,hpath,hcomplete,fun x => hpath.prefixes x⟩

end PosetDiariesFatTrees.LevelRefinement
