import PosetDiariesFatTrees.RestrictTrace
import PosetDiariesFatTrees.RefinementRelations

/-! Compatibility is a consequence of the four literal transitions.
No universal compatibility premise is part of the diary definition. -/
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

/-- Append compatibility criterion for an ordered pair of parents.
The only new obligations are the reverse extreme, and monotonicity
when either the old or new coordinate supplies a forward extreme. -/
theorem compatible_append_of_conditions {u v : Word} {a b : Letter}
    (hlen : u.length = v.length) (hc : compatible u v)
    (hr : a.val-b.val ≤ 1)
    (hmono : wordDelta u v = 2 → a.val ≤ b.val)
    (hnew : b.val-a.val = 2 → coordLE u v) :
    compatible (u ++ [a]) (v ++ [b]) := by
  obtain ⟨h₁,h₂⟩ := (compatible_iff_wordDelta _ _).mp hc
  rw [compatible_iff_wordDelta,wordDelta_append_letter hlen,
    wordDelta_append_letter hlen.symm]
  refine ⟨max_le h₁ hr,?_⟩
  intro h
  have hm : wordDelta u v = 2 ∨ b.val-a.val = 2 := by
    by_cases h' : wordDelta u v ≤ b.val-a.val
    · exact Or.inr (by rwa [max_eq_right h'] at h)
    · exact Or.inl (by rwa [max_eq_left (by omega)] at h)
  rcases hm with he | he
  · have hzero := h₂ he
    have hle := hmono he
    omega
  · have hzero := (coordLE_iff_wordDelta hlen).mp (hnew he)
    omega

theorem ordered_append_compatible {u v : Word} {a b : Letter}
    (hlen : u.length = v.length) (hc : compatible u v)
    (ha : a.val ≤ b.val) (hd : b.val-a.val ≤ 1) :
    compatible (u ++ [a]) (v ++ [b]) := by
  apply compatible_append_of_conditions hlen hc (by omega) (fun _ => ha)
  intro he
  omega

theorem appendBy_preserves_compatible {B : Set Word} {n : Nat}
    (hlen : ∀ u ∈ B, u.length = n) (hc : PairwiseCompatible B)
    (f : Word → Letter)
    (h : ∀ u ∈ B, ∀ v ∈ B, lexLT u v →
      compatible (u ++ [f u]) (v ++ [f v])) :
    PairwiseCompatible (appendBy B f) := by
  rintro _ ⟨u,hu,rfl⟩ _ ⟨v,hv,rfl⟩ hl
  have hne : u ≠ v := fun he => lexLT_ne hl (by rw [he])
  exact h u hu v hv (lexLT_reflect_prefix ((hlen u hu).trans (hlen v hv).symm)
    hne hl (List.prefix_append _ _) (List.prefix_append _ _))

theorem leafEvent_compatible {S : Set Word} {n : Nat}
    (hc : PairwiseCompatible (level S n))
    (h : leafEvent (level S n) (level S (n+1))) :
    PairwiseCompatible (level S (n+1)) := by
  obtain ⟨w,hw,_,he⟩ := h
  rw [he]
  apply appendBy_preserves_compatible (fun _ h => h.1.2)
    (compatible_mono_set Set.sdiff_subset hc)
  intro u hu v hv hl
  exact ordered_append_compatible (hu.1.2.trans hv.1.2.symm)
    (hc u hu.1 v hv.1 hl) (by decide) (by decide)

theorem splitEvent_compatible {S : Set Word} {n : Nat}
    (hc : PairwiseCompatible (level S n))
    (h : splitEvent (level S n) (level S (n+1))) :
    PairwiseCompatible (level S (n+1)) := by
  obtain ⟨w,hw,he⟩ := h
  intro u hu v hv hl
  let x : level S (n+1) := ⟨u,hu⟩
  let y : level S (n+1) := ⟨v,hv⟩
  let p := levelParent S n x
  let q := levelParent S n y
  obtain ⟨a,ha,ha'⟩ := split_child_data hw he x
  obtain ⟨b,hb,hb'⟩ := split_child_data hw he y
  change SplitLabel w p.val a at ha
  change SplitLabel w q.val b at hb
  change u = p.val ++ [a] at ha'
  change v = q.val ++ [b] at hb'
  rw [ha',hb']
  have hd : b.val-a.val ≤ 1 := by
    rcases splitLabel_letters ha with h | h <;>
      rcases splitLabel_letters hb with h' | h' <;> rw [h,h'] <;> decide
  by_cases hEq : p.val = q.val
  · have hh : lexLT (p.val ++ [a]) (p.val ++ [b]) := by rwa [ha',hb',← hEq] at hl
    have hlt : a.val < b.val := by
      by_contra! hn
      rcases lt_or_eq_of_le hn with hn | hn
      · exact lexLT_asymm hh (lexLT_snoc_same hn)
      · exact lexLT_ne hh (by rw [show a = b from Fin.ext hn.symm])
    rw [← hEq]
    exact ordered_append_compatible rfl (compatible_self _) hlt.le hd
  · have hp := lexLT_reflect_prefix (p.property.2.trans q.property.2.symm) hEq hl
      (show p.val <+: u from List.take_prefix _ _) (show q.val <+: v from List.take_prefix _ _)
    exact ordered_append_compatible (p.property.2.trans q.property.2.symm)
      (hc _ p.property _ q.property hp) (splitLabel_mono hp ha hb) hd

theorem newPerpEvent_compatible {S : Set Word} {n : Nat}
    (hc : PairwiseCompatible (level S n))
    (h : newPerpEvent (level S n) (level S (n+1))) :
    PairwiseCompatible (level S (n+1)) := by
  obtain ⟨v,hv,w,hw,hvw,hn,hmid,he⟩ := h
  rw [he]
  apply appendBy_preserves_compatible (fun _ h => h.2) hc
  intro x hx y hy hxy
  have hlen := hx.2.trans hy.2.symm
  have hcx := hc x hx y hy hxy
  let a := perpLetter v w x
  let b := perpLetter v w y
  have hlet (z : Word) : perpLetter v w z = 1 ∨ perpLetter v w z = 2 := by
    unfold perpLetter
    split_ifs <;> simp
  have hr : a.val-b.val ≤ 1 := by
    rcases hlet x with h | h <;> rcases hlet y with h' | h' <;>
      change (perpLetter v w x).val-(perpLetter v w y).val ≤ 1 <;> rw [h,h'] <;> decide
  have hd : b.val-a.val ≤ 1 := by
    rcases hlet x with h | h <;> rcases hlet y with h' | h' <;>
      change (perpLetter v w y).val-(perpLetter v w x).val ≤ 1 <;> rw [h,h'] <;> decide
  apply compatible_append_of_conditions hlen hcx hr _ (fun h => by omega)
  intro he
  by_contra! hinv
  have hp := (compatible_prec_iff_wordDelta hcx).mpr he
  have hcoord := compatible_prec_coordLE hlen hcx hp
  obtain ⟨h₁,h₂⟩ := perpLetter_new_pair_of_coord hv hw hx hy hvw hmid hxy hcoord hinv
  exact hn (Or.inl (Or.inr (by rwa [← h₁,← h₂])))

theorem newPrecEvent_compatible {S : Set Word} {n : Nat}
    (hc : PairwiseCompatible (level S n))
    (h : newPrecEvent (level S n) (level S (n+1))) :
    PairwiseCompatible (level S (n+1)) := by
  obtain ⟨v,hv,w,hw,hvw,hn,_,_,he⟩ := h
  rw [he]
  apply appendBy_preserves_compatible (fun _ h => h.2) hc
  intro x hx y hy hxy
  have hlen := hx.2.trans hy.2.symm
  have hcx := hc x hx y hy hxy
  let a := precLetter v w x
  let b := precLetter v w y
  have ha := a.isLt
  have hb := b.isLt
  have hr : a.val-b.val ≤ 1 := by
    by_contra! hh
    have ha' : a = 2 := Fin.ext (by omega)
    have hb' : b = 0 := Fin.ext (by omega)
    exact LevelRefinement.precLabel_no_reverse_extremes hvw hxy ha' hb'
  apply compatible_append_of_conditions hlen hcx hr
  · intro hh
    exact precLetter_monotone_pair hvw hxy
      (compatible_prec_coordLE hlen hcx ((compatible_prec_iff_wordDelta hcx).mpr hh))
  · intro hh
    have ha' : a = 0 := Fin.ext (by omega)
    have hb' : b = 2 := Fin.ext (by omega)
    obtain ⟨hl,hr⟩ := LevelRefinement.precLabel_extremes hvw ha' hb'
    exact coordLE_trans hl (coordLE_trans (unrelated_coord hvw hn) hr)

theorem diaryEvent_compatible {S : Set Word} {n : Nat}
    (hc : PairwiseCompatible (level S n)) {e : DiaryEvent}
    (he : e.holds (level S n) (level S (n+1))) :
    PairwiseCompatible (level S (n+1)) := by
  cases e with
  | leaf => exact leafEvent_compatible hc he
  | split => exact splitEvent_compatible hc he
  | newPerp => exact newPerpEvent_compatible hc he
  | newPrec => exact newPrecEvent_compatible hc he

theorem diary_level_compatible {S : Set Word} (hD : IsDiary S) (n : Nat) :
    PairwiseCompatible (level S n) := by
  induction n with
  | zero =>
    intro u hu v hv hl
    have hEq : u = v :=
      (List.length_eq_zero_iff.mp hu.2).trans (List.length_eq_zero_iff.mp hv.2).symm
    exact False.elim (lexLT_ne hl hEq)
  | succ n ih =>
    by_cases h : ∃ w ∈ S, n < w.length
    · obtain ⟨e,he,_⟩ := hD.2.2 n h
      exact diaryEvent_compatible ih he
    · intro u hu v hv _
      obtain ⟨⟨w,hw,hp⟩,hlen⟩ := hu
      have hh := hp.length_le
      exact False.elim (h ⟨w,hw,by omega⟩)

theorem diary_compatible {S : Set Word} (hD : IsDiary S) : PairwiseCompatible S :=
  family_compatible_of_levels (diary_level_compatible hD)

end PosetDiariesFatTrees
