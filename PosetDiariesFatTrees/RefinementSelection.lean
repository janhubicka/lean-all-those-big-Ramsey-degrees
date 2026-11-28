import PosetDiariesFatTrees.EventPairEffects

/-! Finite level refinement, after splitting. The map is a weak
lexicographic embedding bounded by the target directed distances.
Resolve all missing perpendicularities before strict comparisons.
This isolates the two extremal-pair arguments from the iteration. -/
namespace PosetDiariesFatTrees.LevelRefinement

variable {B : Set Word} [Finite B]

structure State (B : Set Word) where
  height : Nat
  map : B → Word
  length_eq : ∀ x, (map x).length = height
  lex_weak : ∀ x y : B, lexLT x.val y.val → map x = map y ∨ lexLT (map x) (map y)
  bound : ∀ x y : B, wordDelta (map x) (map y) ≤ wordDelta x.val y.val

theorem State.lex_strict (f : State B) (hf : Function.Injective f.map)
    {x y : B} (h : lexLT x.val y.val) : lexLT (f.map x) (f.map y) := by
  rcases f.lex_weak x y h with he | hl
  · exact False.elim (lexLT_ne h (congrArg (fun z : B => z.val) (hf he)))
  · exact hl

theorem State.lex_reflect (f : State B) {x y : B}
    (h : lexLT (f.map x) (f.map y)) : lexLT x.val y.val := by
  rcases lexLT_trichotomy x.val y.val with hl | he | hr
  · exact hl
  · have e : x = y := Subtype.ext he
    subst y
    exact False.elim (lexLT_ne h rfl)
  · rcases f.lex_weak y x hr with he | he
    · exact False.elim (lexLT_ne h he.symm)
    · exact False.elim (lexLT_asymm h he)

theorem State.compatible_pair (f : State B) (hc : PairwiseCompatible B)
    {x y : B} (h : lexLT (f.map x) (f.map y)) :
    compatible (f.map x) (f.map y) := by
  obtain ⟨h₁,h₂⟩ := (compatible_iff_wordDelta _ _).mp
    (hc _ x.property _ y.property (f.lex_reflect h))
  have hxy := f.bound x y
  have hyx := f.bound y x
  have hmax := wordDelta_le_two x.val y.val
  apply (compatible_iff_wordDelta _ _).mpr
  refine ⟨hyx.trans h₁,?_⟩
  intro he
  rw [he] at hxy
  have hzero := h₂ (by omega)
  omega

theorem State.compatible_image (f : State B) (hc : PairwiseCompatible B) :
    PairwiseCompatible (Set.range f.map) := by
  rintro _ ⟨x,rfl⟩ _ ⟨y,rfl⟩ h
  exact f.compatible_pair hc h

theorem State.prec_reflect (f : State B) {x y : B}
    (hc : PairwiseCompatible B) (h : wordPrec (f.map x) (f.map y)) :
    wordPrec x.val y.val := by
  have hl := wordPrec_lexLT h
  have hc' := f.compatible_pair hc hl
  have he := (compatible_prec_iff_wordDelta hc').mp h
  have hb := f.bound x y
  have hm := wordDelta_le_two x.val y.val
  exact (compatible_prec_iff_wordDelta
    (hc _ x.property _ y.property (f.lex_reflect hl))).mpr (by omega)

noncomputable def rank (x : B) : Nat :=
  {y : B | lexLT y.val x.val}.ncard

theorem rank_le (x : B) : rank x ≤ Nat.card B := by
  have h := Set.ncard_le_ncard (Set.subset_univ {y : B | lexLT y.val x.val})
  simpa only [rank,Set.ncard_univ] using h

theorem rank_lt {x y : B} (h : lexLT x.val y.val) : rank x < rank y := by
  classical
  let U : Set B := {z | lexLT z.val x.val}
  let V : Set B := {z | lexLT z.val y.val}
  have hx : x ∉ U := fun h => lexLT_ne h rfl
  have hsub : insert x U ⊆ V := by
    intro z hz
    rcases Set.mem_insert_iff.mp hz with rfl | hz
    · exact h
    · exact lexLT_trans hz h
  have hh := Set.ncard_le_ncard hsub
  rw [Set.ncard_insert_of_notMem hx] at hh
  change rank x+1 ≤ rank y at hh
  omega

noncomputable def gap (x y : B) : Nat := rank y-rank x

theorem gap_le (x y : B) : gap x y ≤ Nat.card B :=
  (Nat.sub_le _ _).trans (rank_le y)

theorem gap_split {x z y : B} (hx : lexLT x.val z.val) (hy : lexLT z.val y.val) :
    gap x z < gap x y ∧ gap z y < gap x y := by
  have h₁ := rank_lt hx
  have h₂ := rank_lt hy
  unfold gap
  omega

def MissingPerp (f : State B) (x y : B) : Prop :=
  lexLT x.val y.val ∧ perp x.val y.val ∧ ¬ perp (f.map x) (f.map y)

def MissingPrec (f : State B) (x y : B) : Prop :=
  wordPrec x.val y.val ∧ ¬ wordPrec (f.map x) (f.map y)

theorem least_missing_perp (f : State B) (h : ∃ x y, MissingPerp f x y) :
    ∃ x y, MissingPerp f x y ∧
      ∀ u v, MissingPerp f u v → gap x y ≤ gap u v := by
  classical
  let p (k : Nat) := ∃ x y : B, MissingPerp f x y ∧ gap x y = k
  have hp : ∃ k, p k := by
    obtain ⟨x,y,hxy⟩ := h
    exact ⟨gap x y,x,y,hxy,rfl⟩
  obtain ⟨x,y,hxy,he⟩ := Nat.find_spec hp
  refine ⟨x,y,hxy,?_⟩
  intro u v huv
  rw [he]
  exact Nat.find_min' hp (show p (gap u v) from ⟨u,v,huv,rfl⟩)

theorem greatest_missing_prec (f : State B) (h : ∃ x y, MissingPrec f x y) :
    ∃ x y, MissingPrec f x y ∧
      ∀ u v, MissingPrec f u v → gap u v ≤ gap x y := by
  classical
  let p (k : Nat) := ∃ x y : B, MissingPrec f x y ∧ Nat.card B-gap x y = k
  have hp : ∃ k, p k := by
    obtain ⟨x,y,hxy⟩ := h
    exact ⟨_,x,y,hxy,rfl⟩
  obtain ⟨x,y,hxy,he⟩ := Nat.find_spec hp
  refine ⟨x,y,hxy,?_⟩
  intro u v huv
  have hmin := Nat.find_min' hp (show p (Nat.card B-gap u v) from ⟨u,v,huv,rfl⟩)
  rw [← he] at hmin
  have h₁ := gap_le x y
  have h₂ := gap_le u v
  omega

theorem least_missing_perp_side (f : State B)
    {x y : B} (hxy : MissingPerp f x y)
    (hmin : ∀ u v, MissingPerp f u v → gap x y ≤ gap u v)
    (z : B) (hxz : lexLT (f.map x) (f.map z))
    (hzy : lexLT (f.map z) (f.map y)) :
    perp (f.map z) (f.map x) ∨ perp (f.map z) (f.map y) := by
  by_contra! h
  have hxz' := f.lex_reflect hxz
  have hzy' := f.lex_reflect hzy
  have hg := gap_split hxz' hzy'
  have h₁ : ¬ perp x.val z.val := by
    intro hp
    have hm : MissingPerp f x z := ⟨hxz',hp,not_perp_flip h.1⟩
    have hh := hmin x z hm
    omega
  have h₂ : ¬ perp z.val y.val := by
    intro hp
    have hm : MissingPerp f z y := ⟨hzy',hp,h.2⟩
    have hh := hmin z y hm
    omega
  exact hxy.2.1.1 (coordLE_trans (coord_of_lex_not_perp hxz' h₁)
    (coord_of_lex_not_perp hzy' h₂))

theorem coord_complete (f : State B) (hf : Function.Injective f.map)
    (hcomplete : ∀ x y, ¬ MissingPerp f x y)
    {x y : B} (h : coordLE (f.map x) (f.map y)) : coordLE x.val y.val := by
  rcases coordLE_lex_or_eq h with he | hl
  · have he' := hf he
    rw [he']
    exact coordLE_refl _
  · have ht := f.lex_reflect hl
    apply coord_of_lex_not_perp ht
    intro hp
    exact hcomplete x y ⟨ht,hp,fun hh => hh.1 h⟩

theorem greatest_missing_prec_side (f : State B) (hf : Function.Injective f.map)
    (hcomplete : ∀ x y, ¬ MissingPerp f x y)
    {x y : B} (hxy : MissingPrec f x y)
    (hmax : ∀ u v, MissingPrec f u v → gap u v ≤ gap x y) :
    (∀ z : B, lexLT (f.map z) (f.map x) →
      wordLE (f.map z) (f.map y) ∨ perp (f.map z) (f.map x)) ∧
    (∀ z : B, lexLT (f.map y) (f.map z) →
      wordLE (f.map x) (f.map z) ∨ perp (f.map y) (f.map z)) := by
  constructor
  · intro z hz
    by_cases hp : perp (f.map z) (f.map x)
    · exact Or.inr hp
    · left
      have ht := coord_complete f hf hcomplete (coord_of_lex_not_perp hz hp)
      have hzy := coordLE_wordPrec_trans ht hxy.1
      by_contra hn
      have hm : MissingPrec f z y := ⟨hzy,fun h => hn (Or.inr h)⟩
      have hb := hmax z y hm
      have hg := (gap_split (f.lex_reflect hz) (wordPrec_lexLT hxy.1)).2
      omega
  · intro z hz
    by_cases hp : perp (f.map y) (f.map z)
    · exact Or.inr hp
    · left
      have ht := coord_complete f hf hcomplete (coord_of_lex_not_perp hz hp)
      have hxz := wordPrec_coordLE_trans hxy.1 ht
      by_contra hn
      have hm : MissingPrec f x z := ⟨hxz,fun h => hn (Or.inr h)⟩
      have hb := hmax x z hm
      have hg := (gap_split (wordPrec_lexLT hxy.1) (f.lex_reflect hz)).1
      omega

end PosetDiariesFatTrees.LevelRefinement
