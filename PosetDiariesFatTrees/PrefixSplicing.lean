import PosetDiariesFatTrees.SynchronisedCompression
import PosetDiariesFatTrees.ShapeMaps

/-! Prefix splicing. All comparisons below the cut are determined by
the finite stem and the root level; all comparisons above it are
determined by the tail alone. No generic-poset hypothesis is used. -/
namespace PosetDiariesFatTrees

def belowCut (S : Set Word) (l : Nat) : Set Word :=
  {w | w ∈ S ∧ w.length < l}

def aboveCut (S : Set Word) (l : Nat) : Set Word :=
  {w | w ∈ S ∧ l ≤ w.length}

theorem cut_partition (S : Set Word) (l : Nat) :
    belowCut S l ∪ aboveCut S l = S := by
  ext w
  constructor
  · rintro (h | h) <;> exact h.1
  · intro hw
    by_cases h : w.length < l
    · exact Or.inl ⟨hw,h⟩
    · exact Or.inr ⟨hw,by omega⟩

theorem level_union (U V : Set Word) (k : Nat) :
    level (U ∪ V) k = level U k ∪ level V k := by
  ext w
  constructor
  · rintro ⟨⟨v,hv,hp⟩,hl⟩
    rcases hv with hv | hv
    · exact Or.inl ⟨⟨v,hv,hp⟩,hl⟩
    · exact Or.inr ⟨⟨v,hv,hp⟩,hl⟩
  · rintro (⟨⟨v,hv,hp⟩,hl⟩ | ⟨⟨v,hv,hp⟩,hl⟩)
    · exact ⟨⟨v,Or.inl hv,hp⟩,hl⟩
    · exact ⟨⟨v,Or.inr hv,hp⟩,hl⟩

theorem level_aboveCut (S : Set Word) {l k : Nat} (h : l ≤ k) :
    level (aboveCut S l) k = level S k := by
  ext w
  constructor
  · rintro ⟨⟨v,hv,hp⟩,hl⟩
    exact ⟨⟨v,hv.1,hp⟩,hl⟩
  · rintro ⟨⟨v,hv,hp⟩,hl⟩
    have hh := hp.length_le
    rw [hl] at hh
    exact ⟨⟨v,⟨hv,h.trans hh⟩,hp⟩,hl⟩

theorem level_short_empty {W : Set Word} {l k : Nat}
    (hW : ∀ w ∈ W, w.length < l) (hk : l ≤ k) :
    level W k = ∅ := by
  apply Set.eq_empty_iff_forall_notMem.mpr
  intro w hw
  obtain ⟨⟨v,hv,hp⟩,hl⟩ := hw
  have h := hp.length_le
  have h' := hW v hv
  omega

theorem level_splice_above {W T : Set Word} {l k : Nat}
    (hW : ∀ w ∈ W, w.length < l) (hk : l ≤ k) :
    level (W ∪ T) k = level T k := by
  rw [level_union,level_short_empty hW hk,Set.empty_union]

/-- Below the cut, the prefix closure of a long family is entirely
determined by its root level. -/
theorem level_from_roots {T : Set Word} {l k : Nat}
    (hT : ∀ w ∈ T, l ≤ w.length) (hk : k ≤ l) :
    level T k = level (level T l) k := by
  ext w
  constructor
  · rintro ⟨⟨v,hv,hp⟩,hl⟩
    have hvt : l ≤ v.length := hT v hv
    have ht : (v.take l).length = l := by simp [hvt]
    have hpre : w <+: v.take l :=
      List.prefix_of_prefix_length_le hp (List.take_prefix _ _) (by omega)
    exact ⟨⟨v.take l,⟨⟨v,hv,List.take_prefix _ _⟩,ht⟩,hpre⟩,hl⟩
  · rintro ⟨⟨u,⟨⟨v,hv,hp⟩,_⟩,hw⟩,hl⟩
    exact ⟨⟨v,hv,hw.trans hp⟩,hl⟩

theorem splice_level_below {W T U : Set Word} {l k : Nat}
    (hT : ∀ w ∈ T, l ≤ w.length) (hU : ∀ w ∈ U, l ≤ w.length)
    (hroot : level T l = level U l) (hk : k ≤ l) :
    level (W ∪ T) k = level (W ∪ U) k := by
  rw [level_union,level_union,level_from_roots hT hk,level_from_roots hU hk,hroot]

theorem interesting_congr_levels {S T : Set Word} {n : Nat}
    (h₀ : level S n = level T n) (h₁ : level S (n+1) = level T (n+1))
    (hleaf : (∃ w ∈ S, w.length = n) ↔ ∃ w ∈ T, w.length = n) :
    Interesting S n ↔ Interesting T n := by
  unfold Interesting
  rw [h₀,h₁,hleaf]

theorem splice_interesting_below {W T U : Set Word} {l k : Nat}
    (hT : ∀ w ∈ T, l ≤ w.length) (hU : ∀ w ∈ U, l ≤ w.length)
    (hroot : level T l = level U l) (hk : k < l) :
    Interesting (W ∪ T) k ↔ Interesting (W ∪ U) k := by
  apply interesting_congr_levels (splice_level_below hT hU hroot hk.le)
    (splice_level_below hT hU hroot (Nat.succ_le_of_lt hk))
  constructor
  · rintro ⟨w,hw,hl⟩
    rcases hw with hw | hw
    · exact ⟨w,Or.inl hw,hl⟩
    · have h := hT w hw
      omega
  · rintro ⟨w,hw,hl⟩
    rcases hw with hw | hw
    · exact ⟨w,Or.inl hw,hl⟩
    · have h := hU w hw
      omega

theorem splice_interesting_above {W T : Set Word} {l k : Nat}
    (hW : ∀ w ∈ W, w.length < l) (hk : l ≤ k) :
    Interesting (W ∪ T) k ↔ Interesting T k := by
  apply interesting_congr_levels (level_splice_above hW hk)
    (level_splice_above hW (hk.trans (Nat.le_succ k)))
  constructor
  · rintro ⟨w,hw,hl⟩
    rcases hw with hw | hw
    · have h := hW w hw
      omega
    · exact ⟨w,hw,hl⟩
  · rintro ⟨w,hw,hl⟩
    exact ⟨w,Or.inr hw,hl⟩

theorem relativeShape_congr {S T : Set Word} (l : Nat) (w : Word)
    (h : ∀ i, l ≤ i → i < w.length → (Interesting S i ↔ Interesting T i)) :
    relativeShape S l w = relativeShape T l w := by
  rw [relativeShape_retained,relativeShape_retained]
  have he : retained S l w.length = retained T l w.length := by
    apply sorted_eq_of_members (retained_pairwise _ _ _) (retained_pairwise _ _ _)
    intro i
    rw [mem_retained,mem_retained]
    by_cases hi : i < l
    · simp [hi]
    · constructor
      · rintro ⟨hi',hkeep⟩
        exact ⟨hi',Or.inr ((h i (by omega) hi').mp (hkeep.resolve_left hi))⟩
      · rintro ⟨hi',hkeep⟩
        exact ⟨hi',Or.inr ((h i (by omega) hi').mpr (hkeep.resolve_left hi))⟩
  rw [he]

theorem relativeShape_splice {W T : Set Word} {l : Nat} (w : Word)
    (hW : ∀ u ∈ W, u.length < l) :
    relativeShape (W ∪ T) l w = relativeShape T l w :=
  relativeShape_congr l w (fun _ hi _ => splice_interesting_above hW hi)

theorem shape_congr_below {S T : Set Word} {l : Nat} (w : Word)
    (hw : w.length ≤ l)
    (h : ∀ i < l, Interesting S i ↔ Interesting T i) :
    shape S w = shape T w :=
  relativeShape_congr 0 w (fun i _ hi => h i (lt_of_lt_of_le hi hw))

theorem relativeShape_take_root (S : Set Word) (l : Nat) (w : Word)
    (hw : l ≤ w.length) :
    (relativeShape S l w).take l = w.take l := by
  have hp := relativeShape_prefix (S := S) (l := l) (List.take_prefix l w)
  rw [relativeShape_root_prefix S l _ (by simp)] at hp
  have he := List.prefix_iff_eq_take.mp hp
  rw [show (w.take l).length = l by simp [hw]] at he
  exact he.symm

/-- Absolute compression is relative compression with its root
replaced by the compressed root. -/
theorem shape_split_root (S : Set Word) (l : Nat) (w : Word)
    (hw : l ≤ w.length) :
    shape S w = shape S (w.take l) ++ (relativeShape S l w).drop l := by
  classical
  have hstep : ∀ m, l+m ≤ w.length →
      shape S (w.take (l+m)) =
        shape S (w.take l) ++ (relativeShape S l (w.take (l+m))).drop l := by
    intro m
    induction m with
    | zero =>
      intro _
      rw [Nat.add_zero,relativeShape_root_prefix S l _ (by simp)]
      simp
    | succ m ih =>
      intro hm
      have hlt : l+m < w.length := by omega
      have hlen : (w.take (l+m)).length = l+m := by simp [hlt.le]
      have hpre : w.take l <+: relativeShape S l (w.take (l+m)) := by
        have hp := relativeShape_prefix (S := S) (l := l)
          (take_prefix_mono w (Nat.le_add_right l m))
        rwa [relativeShape_root_prefix S l _ (by simp)] at hp
      have hl : l ≤ (relativeShape S l (w.take (l+m))).length := by
        have h := hpre.length_le
        simpa [hw] using h
      have he := ih hlt.le
      rw [show l+(m+1)=l+m+1 by omega,take_succ_letter w hlt]
      change relativeShape S 0 (w.take (l+m) ++ [letterAt w (l+m)]) =
        shape S (w.take l) ++
          (relativeShape S l (w.take (l+m) ++ [letterAt w (l+m)])).drop l
      rw [relativeShape_append_letter,relativeShape_append_letter,hlen]
      by_cases hI : Interesting S (l+m)
      · simp only [Nat.not_lt_zero,false_or,if_pos hI,
          show ¬ l+m<l by omega, List.drop_append, Nat.sub_eq_zero_of_le hl,
          List.drop_zero]
        simpa only [shape,List.append_assoc] using
          congrArg (fun t : Word => t ++ [letterAt w (l+m)]) he
      · simpa [shape,hI,show ¬ l+m<l by omega] using he
  have he := hstep (w.length-l) (by omega)
  rwa [show l+(w.length-l)=w.length by omega,List.take_of_length_le le_rfl] at he

/-- Replacing a long tail by a root-preserving relative-shape image
does not alter any of the absolute shapes. The root condition is
stated as equality of actual root levels, not their cardinalities. -/
theorem splice_shape {W T U : Set Word} {l : Nat}
    (hW : ∀ w ∈ W, w.length < l)
    (hT : ∀ w ∈ T, l ≤ w.length) (hU : ∀ w ∈ U, l ≤ w.length)
    (hroot : level T l = level U l) :
    (∀ w ∈ W, shape (W ∪ T) w = shape (W ∪ U) w) ∧
      ∀ u ∈ T, ∀ v ∈ U, u.take l = v.take l →
        relativeShape T l u = relativeShape U l v →
        shape (W ∪ T) u = shape (W ∪ U) v := by
  have hbelow : ∀ k < l, Interesting (W ∪ T) k ↔ Interesting (W ∪ U) k :=
    fun k hk => splice_interesting_below hT hU hroot hk
  refine ⟨fun w hw => shape_congr_below w (hW w hw).le hbelow,?_⟩
  intro u hu v hv hp hr
  rw [shape_split_root _ l u (hT u hu),shape_split_root _ l v (hU v hv),
    relativeShape_splice u hW,relativeShape_splice v hW,hr,hp]
  rw [shape_congr_below (v.take l) (by simp) hbelow]

/-- Root equality for the image of a long tail follows directly from
the pointwise equality of the prefixes at the cut. -/
theorem image_roots_eq {T : Set Word} {l : Nat} (f : Word → Word)
    (hT : ∀ w ∈ T, l ≤ w.length) (hf : ∀ w ∈ T, l ≤ (f w).length)
    (hroot : ∀ w ∈ T, (f w).take l = w.take l) :
    level (f '' T) l = level T l := by
  ext a
  constructor
  · rintro ⟨⟨v,⟨u,hu,rfl⟩,hp⟩,ha⟩
    have he := List.prefix_iff_eq_take.mp hp
    rw [ha,hroot u hu] at he
    exact ⟨⟨u,hu,he.symm ▸ List.take_prefix l u⟩,ha⟩
  · rintro ⟨⟨u,hu,hp⟩,ha⟩
    have he := List.prefix_iff_eq_take.mp hp
    rw [ha,← hroot u hu] at he
    exact ⟨⟨f u,⟨u,hu,rfl⟩,he.symm ▸ List.take_prefix l (f u)⟩,ha⟩

end PosetDiariesFatTrees
