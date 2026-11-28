import PosetDiariesFatTrees.RefinementSelection
import PosetDiariesFatTrees.StepRigidity

/-! Each admissible step preserves the directed-distance bounds.
The sum of all ordered-pair distances strictly increases when a
missing comparison is added or a collision is split. Hence the
finite refinement terminates without a separate stopping axiom. -/
namespace PosetDiariesFatTrees.LevelRefinement

variable {B : Set Word} [Finite B]

theorem lex_distance_positive {u v : Word} (hlen : u.length = v.length)
    (hlex : lexLT u v) : 0 < wordDelta u v := by
  rcases lexLT_prefix_or_witness hlex with ⟨hp,hn⟩ | ⟨i,hi,hj,hlt,_⟩
  · exact False.elim (hn (hp.eq_of_length hlen))
  · have h := wordDelta_coordinate hi hj
    omega

def State.extend (f : State B) (c : B → Letter)
    (hc : ∀ x y : B, (c y).val-(c x).val ≤ wordDelta x.val y.val)
    (hlex : ∀ x y : B, lexLT x.val y.val → f.map x = f.map y → (c x).val ≤ (c y).val) :
    State B where
  height := f.height+1
  map x := f.map x ++ [c x]
  length_eq x := by simp [f.length_eq x]
  lex_weak x y h := by
    rcases f.lex_weak x y h with he | hl
    · rcases lt_or_eq_of_le (hlex x y h he) with ht | ht
      · right
        rw [he]
        exact lexLT_snoc_same ht
      · left
        rw [he,show c x = c y from Fin.ext ht]
    · exact Or.inr (lexLT_extend_prefix ((f.length_eq x).trans (f.length_eq y).symm)
        hl (List.prefix_append _ _) (List.prefix_append _ _))
  bound x y := by
    rw [wordDelta_append_letter ((f.length_eq x).trans (f.length_eq y).symm)]
    exact max_le (f.bound x y) (hc x y)

theorem State.extend_dist (f : State B) (c : B → Letter)
    (hc : ∀ x y : B, (c y).val-(c x).val ≤ wordDelta x.val y.val)
    (hlex : ∀ x y : B, lexLT x.val y.val → f.map x = f.map y → (c x).val ≤ (c y).val)
    (x y : B) :
    wordDelta ((f.extend c hc hlex).map x) ((f.extend c hc hlex).map y) =
      max (wordDelta (f.map x) (f.map y)) ((c y).val-(c x).val) :=
  wordDelta_append_letter ((f.length_eq x).trans (f.length_eq y).symm) _ _

theorem State.extend_injective (f : State B) (hf : Function.Injective f.map)
    (c : B → Letter) (hc) (hlex) : Function.Injective (f.extend c hc hlex).map := by
  intro x y h
  apply hf
  exact (List.append_inj h ((f.length_eq x).trans (f.length_eq y).symm)).1

noncomputable def State.score (f : State B) : Nat := by
  classical
  letI := Fintype.ofFinite B
  exact ∑ x : B × B, wordDelta (f.map x.1) (f.map x.2)

noncomputable def targetScore (B : Set Word) [Finite B] : Nat := by
  classical
  letI := Fintype.ofFinite B
  exact ∑ x : B × B, wordDelta x.1.val x.2.val

theorem State.score_le (f : State B) : f.score ≤ targetScore B := by
  classical
  unfold State.score targetScore
  exact Finset.sum_le_sum (fun x _ => f.bound x.1 x.2)

theorem State.score_lt (f g : State B)
    (h : ∀ x y : B, wordDelta (f.map x) (f.map y) ≤ wordDelta (g.map x) (g.map y))
    (x y : B) (hxy : wordDelta (f.map x) (f.map y) < wordDelta (g.map x) (g.map y)) :
    f.score < g.score := by
  classical
  letI := Fintype.ofFinite B
  unfold State.score
  exact Finset.sum_lt_sum (fun z _ => h z.1 z.2)
    ⟨(x,y),Finset.mem_univ _,hxy⟩

/-- An admissible finite step, including the literal event and
extension of each previously recorded prefix. -/
structure Step (f g : State B) : Prop where
  next_height : g.height = f.height+1
  prefixes : ∀ x, f.map x <+: g.map x
  event : ∃ k : DiaryEvent, k.holds (Set.range f.map) (Set.range g.map)
  progress : f.score < g.score

theorem State.extend_prefix (f : State B) (c : B → Letter) (hc) (hlex) (x : B) :
    f.map x <+: (f.extend c hc hlex).map x := List.prefix_append _ _

theorem extend_score (f : State B) (c : B → Letter) (hc) (hlex)
    (x y : B) (h : wordDelta (f.map x) (f.map y) < (c y).val-(c x).val) :
    f.score < (f.extend c hc hlex).score := by
  apply f.score_lt (f.extend c hc hlex) (x := x) (y := y)
  · intro u v
    rw [f.extend_dist c hc hlex]
    exact le_max_left _ _
  · rw [f.extend_dist c hc hlex]
    exact lt_of_lt_of_le h (le_max_right _ _)

/-- A lexicographic cut between two members of a nontrivial fibre
splits that fibre and no other. -/
theorem split_step (f : State B) (hlen : ∀ x y : B, x.val.length = y.val.length)
    (h : ¬ Function.Injective f.map) :
    ∃ g : State B, Step f g := by
  classical
  have hex : ∃ x y : B, lexLT x.val y.val ∧ f.map x = f.map y := by
    simp only [Function.Injective] at h
    push_neg at h
    obtain ⟨x,y,he,hne⟩ := h
    rcases lexLT_trichotomy x.val y.val with hl | hv | hr
    · exact ⟨x,y,hl,he⟩
    · exact False.elim (hne (Subtype.ext hv))
    · exact ⟨y,x,hr,he.symm⟩
  obtain ⟨x,y,hxy,he⟩ := hex
  let c (z : B) : Letter := if lexLT x.val z.val then 2 else 1
  have hmono (u v : B) (huv : lexLT u.val v.val) : (c u).val ≤ (c v).val := by
    by_cases hu : lexLT x.val u.val
    · simp [c,hu,lexLT_trans hu huv]
    · by_cases hv : lexLT x.val v.val <;> simp [c,hu,hv]
  have hbound (u v : B) : (c v).val-(c u).val ≤ wordDelta u.val v.val := by
    rcases lexLT_trichotomy u.val v.val with hl | he | hr
    · have hd := lex_distance_positive (hlen u v) hl
      have hb : (c v).val-(c u).val ≤ 1 := by
        by_cases h₁ : lexLT x.val u.val <;> by_cases h₂ : lexLT x.val v.val <;>
          simp [c,h₁,h₂]
      omega
    · have h' : u = v := Subtype.ext he
      subst v
      simp
    · have hh := hmono v u hr
      omega
  let g := f.extend c hbound (fun u v h _ => hmono u v h)
  have hc₁ : c x = 1 := by simp [c,show ¬ lexLT x.val x.val from fun h => lexLT_ne h rfl]
  have hc₂ : c y = 2 := by simp [c,hxy]
  have hsplit (z : B) (hz : f.map z ≠ f.map x) :
      c z = splitLetter (f.map x) (f.map z) := by
    rcases lexLT_trichotomy z.val x.val with hl | he' | hr
    · have hh := f.lex_weak z x hl
      have h' := hh.resolve_left hz
      simp [c,lexLT_asymm hl,splitLetter,h']
    · exact False.elim (hz (congrArg f.map (Subtype.ext he')))
    · have hh := (f.lex_weak x z hr).resolve_left (Ne.symm hz)
      simp [c,hr,splitLetter,lexLT_asymm hh]
  have hg : Set.range g.map = appendBy (Set.range f.map \ {f.map x})
      (splitLetter (f.map x)) ∪ {f.map x ++ [1],f.map x ++ [2]} := by
    ext w
    constructor
    · rintro ⟨z,rfl⟩
      by_cases hz : f.map z = f.map x
      · right
        change f.map z ++ [c z] ∈ ({f.map x ++ [1],f.map x ++ [2]} : Set Word)
        rw [hz]
        by_cases h' : lexLT x.val z.val <;> simp [c,h']
      · left
        exact ⟨f.map z,⟨⟨z,rfl⟩,hz⟩,by change _ = f.map z ++ [c z]; rw [hsplit z hz]⟩
    · rintro (⟨u,⟨⟨z,rfl⟩,hz⟩,rfl⟩ | hw)
      · exact ⟨z,by change f.map z ++ [c z] = _; rw [hsplit z hz]⟩
      · rcases hw with hw | hw
        · exact ⟨x,by change f.map x ++ [c x] = w; rwa [hc₁,← hw]⟩
        · exact ⟨y,by change f.map y ++ [c y] = w; rw [← he,hc₂]; exact hw.symm⟩
  refine ⟨g,⟨rfl,fun z => List.prefix_append _ _,⟨.split,f.map x,⟨x,rfl⟩,hg⟩,?_⟩⟩
  apply extend_score f c hbound _ x y
  rw [he,wordDelta_self,hc₁,hc₂]
  decide

end PosetDiariesFatTrees.LevelRefinement
