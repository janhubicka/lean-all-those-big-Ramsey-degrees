import PosetDiariesFatTrees.RefinementSteps

/-! The two relation events preserve the target distance bounds.
After splitting, finish perpendicularities first; when adding a
strict comparison, the coordinatewise order is already exact. -/
namespace PosetDiariesFatTrees.LevelRefinement

variable {B : Set Word} [Finite B]

theorem State.coord_preserve (f : State B) {x y : B}
    (h : coordLE x.val y.val) : coordLE (f.map x) (f.map y) := by
  have hz := (coordLE_iff_wordDelta h.1).mp h
  apply (coordLE_iff_wordDelta ((f.length_eq x).trans (f.length_eq y).symm)).mpr
  have hb := f.bound y x
  omega

theorem missingPerp_unrelated (f : State B) (hf : Function.Injective f.map)
    (hc : PairwiseCompatible B) (hlen : ∀ x y : B, x.val.length = y.val.length)
    {x y : B} (h : MissingPerp f x y) :
    ¬ related (f.map x) (f.map y) := by
  have hl := f.lex_strict hf h.1
  intro hr
  rcases hr with h' | h' | hp
  · rcases h' with he | he
    · exact lexLT_ne hl he
    · have hp := f.prec_reflect hc he
      exact h.2.1.1 (compatible_prec_coordLE (hlen x y)
        (hc _ x.property _ y.property h.1) hp)
  · rcases h' with he | he
    · exact lexLT_ne hl he.symm
    · exact lexLT_asymm hl (wordPrec_lexLT he)
  · exact h.2.2 hp

theorem missingPrec_unrelated (f : State B) (hf : Function.Injective f.map)
    (hc : PairwiseCompatible B) (hlen : ∀ x y : B, x.val.length = y.val.length)
    {x y : B} (h : MissingPrec f x y) :
    ¬ related (f.map x) (f.map y) := by
  have hl := f.lex_strict hf (wordPrec_lexLT h.1)
  have hcoord := f.coord_preserve (compatible_prec_coordLE (hlen x y)
    (hc _ x.property _ y.property (wordPrec_lexLT h.1)) h.1)
  intro hr
  rcases hr with h' | h' | hp
  · rcases h' with he | he
    · exact lexLT_ne hl he
    · exact h.2 he
  · rcases h' with he | he
    · exact lexLT_ne hl he.symm
    · exact lexLT_asymm hl (wordPrec_lexLT he)
  · exact hp.1 hcoord

theorem all_pairs_of_ordered (c : B → Letter)
    (h : ∀ x y : B, lexLT x.val y.val →
      (c y).val-(c x).val ≤ wordDelta x.val y.val ∧
      (c x).val-(c y).val ≤ wordDelta y.val x.val) :
    ∀ x y : B, (c y).val-(c x).val ≤ wordDelta x.val y.val := by
  intro x y
  rcases lexLT_trichotomy x.val y.val with hl | he | hr
  · exact (h x y hl).1
  · have he' : x = y := Subtype.ext he
    subst y
    simp
  · exact (h y x hr).2

theorem perp_step (f : State B) (hf : Function.Injective f.map)
    (hlen : ∀ x y : B, x.val.length = y.val.length)
    (hc : PairwiseCompatible B) (hm : ∃ x y, MissingPerp f x y) :
    ∃ g : State B, Step f g := by
  classical
  obtain ⟨x,y,hxy,hmin⟩ := least_missing_perp f hm
  have hvw := f.lex_strict hf hxy.1
  have hnot := missingPerp_unrelated f hf hc hlen hxy
  let U := Set.range f.map
  have hv : f.map x ∈ U := ⟨x,rfl⟩
  have hw : f.map y ∈ U := ⟨y,rfl⟩
  have hmid (w : Word) (hw : w ∈ U) (h₁ : lexLT (f.map x) w)
      (h₂ : lexLT w (f.map y)) :
      perp w (f.map x) ∨ perp w (f.map y) := by
    obtain ⟨z,rfl⟩ := hw
    exact least_missing_perp_side f hxy hmin z h₁ h₂
  let c (u : B) := perpLetter (f.map x) (f.map y) (f.map u)
  have hletters (u : B) : c u = 1 ∨ c u = 2 := by
    unfold c perpLetter
    split_ifs <;> simp
  have hb := all_pairs_of_ordered c (by
    intro u v huv
    have huv' := f.lex_strict hf huv
    have hd := lex_distance_positive (hlen u v) huv
    have h₁ : (c v).val-(c u).val ≤ 1 := by
      rcases hletters u with h | h <;> rcases hletters v with h' | h' <;>
        rw [h,h'] <;> decide
    have h₂ : (c u).val-(c v).val ≤ 1 := by
      rcases hletters u with h | h <;> rcases hletters v with h' | h' <;>
        rw [h,h'] <;> decide
    refine ⟨by omega,?_⟩
    by_cases hz : wordDelta v.val u.val = 0
    · have hcoord := f.coord_preserve ((coordLE_iff_wordDelta (hlen u v)).mpr hz)
      by_contra! h
      have hlt : (c v).val < (c u).val := by omega
      obtain ⟨hu,hv'⟩ := perpLetter_new_pair_of_coord hv hw
        (show f.map u ∈ U from ⟨u,rfl⟩) (show f.map v ∈ U from ⟨v,rfl⟩)
        hvw hmid huv' hcoord hlt
      have heu := hf hu
      have hev := hf hv'
      rw [heu,hev] at hz
      exact hxy.2.1.1 ((coordLE_iff_wordDelta (hlen x y)).mpr hz)
    · omega)
  let hlex := fun (u v : B) (_ : lexLT u.val v.val) (he : f.map u = f.map v) =>
    le_of_eq (congrArg (fun a : B => (c a).val) (hf he))
  let g := f.extend c hb hlex
  have he : Set.range g.map = appendBy U (perpLetter (f.map x) (f.map y)) := by
    ext w
    constructor
    · rintro ⟨u,rfl⟩
      exact ⟨f.map u,⟨u,rfl⟩,rfl⟩
    · rintro ⟨u,⟨z,rfl⟩,rfl⟩
      exact ⟨z,rfl⟩
  have hc₁ : c x = 2 := by
    simp [c,perpLetter,show ¬ lexLT (f.map x) (f.map x) from fun h => lexLT_ne h rfl,
      lexLT_ne hvw]
  have hc₂ : c y = 1 := by simp [c,perpLetter]
  refine ⟨g,⟨rfl,fun _ => List.prefix_append _ _,
    ⟨.newPerp,f.map x,hv,f.map y,hw,hvw,hnot,hmid,he⟩,?_⟩⟩
  obtain ⟨_,hzero⟩ := unrelated_distances ((f.length_eq x).trans (f.length_eq y).symm)
    hvw (f.compatible_pair hc hvw) hnot
  apply extend_score f c hb hlex y x
  rw [hzero,hc₁,hc₂]
  decide

theorem precLabel_extremes {v w u z : Word}
    (hvw : lexLT v w)
    (hu : precLetter v w u = 0) (hz : precLetter v w z = 2) :
    coordLE u v ∧ coordLE w z := by
  obtain ⟨hun,hul⟩ := (precLetter_zero_iff v w u).mp hu
  obtain ⟨hzn,hzl⟩ := (precLetter_two_iff v w z).mp hz
  refine ⟨?_,?_⟩
  · rcases hul with h | he
    · exact coord_of_lex_not_perp h (fun hp => hun (Or.inl ⟨h,hp⟩))
    · rw [he]
      exact coordLE_refl _
  · rcases no_middle_right hzn (right_of_not_left hzl) with he | h
    · rw [← he]
      exact coordLE_refl _
    · exact coord_of_lex_not_perp h (fun hp => hzn (Or.inr (Or.inr ⟨h,hp⟩)))

theorem precLabel_no_reverse_extremes {v w u z : Word}
    (hvw : lexLT v w) (huz : lexLT u z)
    (hu : precLetter v w u = 2) (hz : precLetter v w z = 0) : False := by
  have hl := ((precLetter_zero_iff v w z).mp hz).2
  exact ((precLetter_two_iff v w u).mp hu).2 (Or.inl (left_of_lt_left huz hl))

theorem prec_step (f : State B) (hf : Function.Injective f.map)
    (hlen : ∀ x y : B, x.val.length = y.val.length)
    (hc : PairwiseCompatible B) (hcomplete : ∀ x y, ¬ MissingPerp f x y)
    (hm : ∃ x y, MissingPrec f x y) :
    ∃ g : State B, Step f g := by
  classical
  obtain ⟨x,y,hxy,hmax⟩ := greatest_missing_prec f hm
  have hvw := f.lex_strict hf (wordPrec_lexLT hxy.1)
  have hnot := missingPrec_unrelated f hf hc hlen hxy
  let U := Set.range f.map
  have hside := greatest_missing_prec_side f hf hcomplete hxy hmax
  have hleft (z : Word) (hz : z ∈ U) (h : lexLT z (f.map x)) :
      wordLE z (f.map y) ∨ perp z (f.map x) := by
    obtain ⟨u,rfl⟩ := hz
    exact hside.1 u h
  have hright (z : Word) (hz : z ∈ U) (h : lexLT (f.map y) z) :
      wordLE (f.map x) z ∨ perp (f.map y) z := by
    obtain ⟨u,rfl⟩ := hz
    exact hside.2 u h
  let c (u : B) := precLetter (f.map x) (f.map y) (f.map u)
  have hb := all_pairs_of_ordered c (by
    intro u v huv
    have huv' := f.lex_strict hf huv
    have hd := lex_distance_positive (hlen u v) huv
    have hmax₁ := (c u).isLt
    have hmax₂ := (c v).isLt
    constructor
    · by_cases h : (c v).val-(c u).val ≤ 1
      · omega
      · have hu : c u = 0 := Fin.ext (by omega)
        have hv : c v = 2 := Fin.ext (by omega)
        obtain ⟨hu',hv'⟩ := precLabel_extremes hvw hu hv
        have hux := coord_complete f hf hcomplete hu'
        have hyv := coord_complete f hf hcomplete hv'
        have hp := wordPrec_coordLE_trans (coordLE_wordPrec_trans hux hxy.1) hyv
        have hd' := (compatible_prec_iff_wordDelta
          (hc _ u.property _ v.property huv)).mp hp
        omega
    · have hle : (c u).val-(c v).val ≤ 1 := by
        by_contra! h
        have hu : c u = 2 := Fin.ext (by omega)
        have hv : c v = 0 := Fin.ext (by omega)
        exact precLabel_no_reverse_extremes hvw huv' hu hv
      by_cases hz : wordDelta v.val u.val = 0
      · have hcoord := f.coord_preserve ((coordLE_iff_wordDelta (hlen u v)).mpr hz)
        have hmono := precLetter_monotone_pair hvw huv' hcoord
        change (c u).val ≤ (c v).val at hmono
        omega
      · omega)
  let hlex := fun (u v : B) (_ : lexLT u.val v.val) (he : f.map u = f.map v) =>
    le_of_eq (congrArg (fun a : B => (c a).val) (hf he))
  let g := f.extend c hb hlex
  have he : Set.range g.map = appendBy U (precLetter (f.map x) (f.map y)) := by
    ext w
    constructor
    · rintro ⟨u,rfl⟩
      exact ⟨f.map u,⟨u,rfl⟩,rfl⟩
    · rintro ⟨u,⟨z,rfl⟩,rfl⟩
      exact ⟨z,rfl⟩
  have hc₁ : c x = 0 := by
    simp [c,precLetter,show ¬ lexLT (f.map x) (f.map x) from fun h => lexLT_ne h rfl,
      lexLT_asymm hvw]
  have hc₂ : c y = 2 := by
    simp [c,precLetter,show ¬ lexLT (f.map y) (f.map y) from fun h => lexLT_ne h rfl,
      lexLT_asymm hvw,(lexLT_ne hvw).symm]
  refine ⟨g,⟨rfl,fun _ => List.prefix_append _ _,
    ⟨.newPrec,f.map x,⟨x,rfl⟩,f.map y,⟨y,rfl⟩,hvw,hnot,hleft,hright,he⟩,?_⟩⟩
  obtain ⟨hone,_⟩ := unrelated_distances ((f.length_eq x).trans (f.length_eq y).symm)
    hvw (f.compatible_pair hc hvw) hnot
  apply extend_score f c hb hlex x y
  rw [hone,hc₁,hc₂]
  decide

end PosetDiariesFatTrees.LevelRefinement
