import PosetDiariesFatTrees.BoringPairRelations

/-! Compression of arbitrary families: retain the level relations,
not a fictitious isometry on incompatible pairs. The two distances
are recovered from those relations only on compatible pairs. -/
namespace PosetDiariesFatTrees

theorem coord_append_iff {u v : Word} {a b : Letter}
    (hlen : u.length = v.length) :
    coordLE (u ++ [a]) (v ++ [b]) ↔ coordLE u v ∧ a.val ≤ b.val := by
  rw [coordLE_iff_wordDelta (by simp [hlen]),wordDelta_append_letter hlen.symm,
    coordLE_iff_wordDelta hlen]
  omega

theorem prec_append_iff {u v : Word} {a b : Letter}
    (hlen : u.length = v.length) :
    wordPrec (u ++ [a]) (v ++ [b]) ↔
      wordPrec u v ∨ (coordLE u v ∧ a.val = 0 ∧ b.val = 2) := by
  constructor
  · rintro ⟨i,hi,hj,h0,h2,hprev⟩
    by_cases hk : i < u.length
    · have hk' : i < v.length := by omega
      left
      refine ⟨i,hk,hk',?_,?_,?_⟩
      · rwa [coord_append_left _ _ hk] at h0
      · rwa [coord_append_left _ _ hk'] at h2
      · intro j hj'
        have h := hprev j hj'
        rwa [coord_append_left _ _ (by omega),coord_append_left _ _ (by omega)] at h
    · have he : i = u.length := by simp at hi; omega
      subst i
      have hle : v.length ≤ u.length := hlen.ge
      rw [coord_append_right _ _ le_rfl,Nat.sub_self] at h0
      rw [coord_append_right _ _ hle,show u.length-v.length=0 by omega] at h2
      change a.val = 0 at h0
      change b.val = 2 at h2
      right
      refine ⟨⟨hlen,?_⟩,h0,h2⟩
      intro j hj'
      have h := hprev j hj'
      rwa [coord_append_left _ _ hj',coord_append_left _ _ (by omega)] at h
  · rintro (⟨i,hi,hj,h0,h2,hprev⟩ | ⟨hc,h0,h2⟩)
    · refine ⟨i,by simp; omega,by simp; omega,?_,?_,?_⟩
      · rwa [coord_append_left _ _ hi]
      · rwa [coord_append_left _ _ hj]
      · intro j hj'
        rw [coord_append_left _ _ (by omega),coord_append_left _ _ (by omega)]
        exact hprev j hj'
    · refine ⟨u.length,by simp,by simp [← hlen],?_,?_,?_⟩
      · rw [coord_append_right _ _ le_rfl,Nat.sub_self]
        exact h0
      · rw [coord_append_right _ _ hlen.ge,show u.length-v.length=0 by omega]
        exact h2
      · intro j hj'
        rw [coord_append_left _ _ hj',coord_append_left _ _ (by omega)]
        exact hc.2 j hj'

/-- The relations of one ordered pair and their reverses. -/
structure PairRelations (u v U V : Word) : Prop where
  lex : lexLT u v ↔ lexLT U V
  revLex : lexLT v u ↔ lexLT V U
  prec : wordPrec u v ↔ wordPrec U V
  revPrec : wordPrec v u ↔ wordPrec V U
  coord : coordLE u v ↔ coordLE U V
  revCoord : coordLE v u ↔ coordLE V U
  compatible : CompatiblePair u v ↔ CompatiblePair U V

theorem PairRelations.symm {u v U V : Word} (h : PairRelations u v U V) :
    PairRelations U V u v :=
  ⟨h.lex.symm,h.revLex.symm,h.prec.symm,h.revPrec.symm,
    h.coord.symm,h.revCoord.symm,h.compatible.symm⟩

theorem PairRelations.trans {u v U V a b : Word}
    (h : PairRelations u v U V) (h' : PairRelations U V a b) :
    PairRelations u v a b :=
  ⟨h.lex.trans h'.lex,h.revLex.trans h'.revLex,h.prec.trans h'.prec,
    h.revPrec.trans h'.revPrec,h.coord.trans h'.coord,
    h.revCoord.trans h'.revCoord,h.compatible.trans h'.compatible⟩

theorem PairRelations.swap {u v U V : Word} (h : PairRelations u v U V) :
    PairRelations v u V U :=
  ⟨h.revLex,h.lex,h.revPrec,h.prec,h.revCoord,h.coord,
    compatiblePair_symm.trans (h.compatible.trans compatiblePair_symm)⟩

theorem PairRelations.eq_iff {u v U V : Word} (h : PairRelations u v U V) :
    u = v ↔ U = V := by
  refine ⟨?_,?_⟩
  · intro he
    rcases lexLT_trichotomy U V with hh | hh | hh
    · exact False.elim (lexLT_ne (h.lex.mpr hh) he)
    · exact hh
    · exact False.elim (lexLT_ne (h.revLex.mpr hh) he.symm)
  · intro he
    rcases lexLT_trichotomy u v with hh | hh | hh
    · exact False.elim (lexLT_ne (h.lex.mp hh) he)
    · exact hh
    · exact False.elim (lexLT_ne (h.revLex.mp hh) he.symm)

theorem PairRelations.distance {u v U V : Word}
    (h : PairRelations u v U V) (hlen : u.length = v.length)
    (hlen' : U.length = V.length) (hc : CompatiblePair u v) :
    wordDelta u v = wordDelta U V := by
  have hc' := h.compatible.mp hc
  have hz : wordDelta u v = 0 ↔ wordDelta U V = 0 :=
    ((coordLE_iff_wordDelta hlen.symm).symm.trans
      (h.revCoord.trans (coordLE_iff_wordDelta hlen'.symm)))
  rcases lexLT_trichotomy u v with hl | he | hl
  · have ht : wordDelta u v = 2 ↔ wordDelta U V = 2 :=
      ((compatible_prec_iff_wordDelta (hc.1 hl)).symm.trans
        (h.prec.trans (compatible_prec_iff_wordDelta (hc'.1 (h.lex.mp hl)))))
    have hb := wordDelta_le_two u v
    have hb' := wordDelta_le_two U V
    by_cases h0 : wordDelta u v = 0
    · rw [h0,hz.mp h0]
    · by_cases h2 : wordDelta u v = 2
      · rw [h2,ht.mp h2]
      · have h0' := fun hh => h0 (hz.mpr hh)
        have h2' := fun hh => h2 (ht.mpr hh)
        omega
  · have he' := h.eq_iff.mp he
    rw [he,he',wordDelta_self,wordDelta_self]
  · have hb := ((compatible_iff_wordDelta _ _).mp (hc.2 hl)).1
    have hb' := ((compatible_iff_wordDelta _ _).mp (hc'.2 (h.revLex.mp hl))).1
    by_cases h0 : wordDelta u v = 0
    · rw [h0,hz.mp h0]
    · have h0' := fun hh => h0 (hz.mpr hh)
      omega

theorem PairRelations.append_lex {u v U V : Word} {a b : Letter}
    (h : PairRelations u v U V) (hlen : u.length = v.length)
    (hlen' : U.length = V.length) :
    lexLT (u ++ [a]) (v ++ [b]) ↔ lexLT (U ++ [a]) (V ++ [b]) := by
  by_cases he : u = v
  · have he' := h.eq_iff.mp he
    rw [he,he',lexLT_snoc_iff_same,lexLT_snoc_iff_same]
  · have he' := fun hh => he (h.eq_iff.mpr hh)
    have H : lexLT (u ++ [a]) (v ++ [b]) ↔ lexLT u v :=
      ⟨fun hh => lexLT_reflect_prefix hlen he hh (List.prefix_append _ _) (List.prefix_append _ _),
        fun hh => lexLT_extend_prefix hlen hh (List.prefix_append _ _) (List.prefix_append _ _)⟩
    have H' : lexLT (U ++ [a]) (V ++ [b]) ↔ lexLT U V :=
      ⟨fun hh => lexLT_reflect_prefix hlen' he' hh (List.prefix_append _ _) (List.prefix_append _ _),
        fun hh => lexLT_extend_prefix hlen' hh (List.prefix_append _ _) (List.prefix_append _ _)⟩
    exact H.trans (h.lex.trans H'.symm)

theorem PairRelations.append {u v U V : Word} (a b : Letter)
    (h : PairRelations u v U V) (hlen : u.length = v.length)
    (hlen' : U.length = V.length) :
    PairRelations (u ++ [a]) (v ++ [b]) (U ++ [a]) (V ++ [b]) := by
  have hl := h.append_lex (a := a) (b := b) hlen hlen'
  have hl' := h.swap.append_lex (a := b) (b := a) hlen.symm hlen'.symm
  refine ⟨hl,hl',?_,?_,?_,?_,?_⟩
  · rw [prec_append_iff hlen,prec_append_iff hlen',h.prec,h.coord]
  · rw [prec_append_iff hlen.symm,prec_append_iff hlen'.symm,h.revPrec,h.revCoord]
  · rw [coord_append_iff hlen,coord_append_iff hlen',h.coord]
  · rw [coord_append_iff hlen.symm,coord_append_iff hlen'.symm,h.revCoord]
  · by_cases hc : CompatiblePair u v
    · have hd := h.distance hlen hlen' hc
      have hd' := h.swap.distance hlen.symm hlen'.symm (compatiblePair_symm.mp hc)
      have H : wordDelta (u ++ [a]) (v ++ [b]) =
          wordDelta (U ++ [a]) (V ++ [b]) := by
        rw [wordDelta_append_letter hlen,wordDelta_append_letter hlen',hd]
      have H' : wordDelta (v ++ [b]) (u ++ [a]) =
          wordDelta (V ++ [b]) (U ++ [a]) := by
        rw [wordDelta_append_letter hlen.symm,wordDelta_append_letter hlen'.symm,hd']
      unfold CompatiblePair
      rw [hl,hl',compatible_iff_wordDelta (u ++ [a]) (v ++ [b]),
        compatible_iff_wordDelta (v ++ [b]) (u ++ [a]),H,H',
        compatible_iff_wordDelta (U ++ [a]) (V ++ [b]),
        compatible_iff_wordDelta (V ++ [b]) (U ++ [a])]
    · have hc' := fun hh => hc (h.compatible.mpr hh)
      exact ⟨fun hh => False.elim (hc (compatiblePair_common_prefix hh hlen
          (List.prefix_append _ _) (List.prefix_append _ _))),
        fun hh => False.elim (hc' (compatiblePair_common_prefix hh hlen'
          (List.prefix_append _ _) (List.prefix_append _ _)))⟩

theorem boring_relations {S : Set Word} {n : Nat}
    (hb : ¬ Interesting S n) (x y : level S (n+1)) :
    PairRelations x.val y.val (x.val.take n) (y.val.take n) := by
  classical
  have hn : ¬ ∃ w ∈ S, w.length = n := fun h => hb (Or.inr (Or.inr h))
  have hiso : Nonempty (LevelIso (level S n) (level S (n+1))) := by
    by_contra h
    exact hb (Or.inl h)
  obtain ⟨e⟩ := hiso
  have hx := boring_parent_eq e hn x
  have hy := boring_parent_eq e hn y
  have hp := e.symm.prec_iff x y
  have hp' := e.symm.prec_iff y x
  have hc := e.symm.coord_iff x y
  have hc' := e.symm.coord_iff y x
  change wordPrec x.val y.val ↔ wordPrec (e.equiv.symm x).val (e.equiv.symm y).val at hp
  change wordPrec y.val x.val ↔ wordPrec (e.equiv.symm y).val (e.equiv.symm x).val at hp'
  change coordLE x.val y.val ↔ coordLE (e.equiv.symm x).val (e.equiv.symm y).val at hc
  change coordLE y.val x.val ↔ coordLE (e.equiv.symm y).val (e.equiv.symm x).val at hc'
  rw [← hx,← hy] at hp hp' hc hc'
  exact ⟨(boring_pair_preserved hb x y).1,(boring_pair_preserved hb y x).1,
    hp,hp',hc,hc',(boring_pair_preserved hb x y).2⟩

/-- All level relations of the common prefixes are preserved and
reflected, whether or not the family is compatible. -/
theorem compressed_relations_at_cut {S : Set Word} (l : Nat)
    {u v : Word} (hu : u ∈ S) (hv : v ∈ S)
    (k : Nat) (hku : k ≤ u.length) (hkv : k ≤ v.length) :
    PairRelations (u.take k) (v.take k)
      (relativeShape S l (u.take k)) (relativeShape S l (v.take k)) := by
  classical
  induction k with
  | zero =>
    have he : relativeShape S l [] = [] := by simp [relativeShape]
    simp only [List.take_zero,he]
    exact ⟨Iff.rfl,Iff.rfl,Iff.rfl,Iff.rfl,Iff.rfl,Iff.rfl,Iff.rfl⟩
  | succ k ih =>
    have hku' : k ≤ u.length := by omega
    have hkv' : k ≤ v.length := by omega
    have h := ih hku' hkv'
    have hul : (u.take k).length = k := by simp [hku']
    have hvl : (v.take k).length = k := by simp [hkv']
    have hlen := hul.trans hvl.symm
    have hclen := relativeShape_equal_lengths S l hlen
    by_cases hI : k < l ∨ Interesting S k
    · rw [take_succ_letter u (by omega),take_succ_letter v (by omega),
        relativeShape_append_letter,relativeShape_append_letter,hul,hvl,
        if_pos hI,if_pos hI]
      exact h.append _ _ hlen hclen
    · let x : level S (k+1) := ⟨u.take (k+1),prefix_level_of_leaf hu hku⟩
      let y : level S (k+1) := ⟨v.take (k+1),prefix_level_of_leaf hv hkv⟩
      have hb := boring_relations (fun hi => hI (Or.inr hi)) x y
      change PairRelations (u.take (k+1)) (v.take (k+1))
        ((u.take (k+1)).take k) ((v.take (k+1)).take k) at hb
      rw [List.take_take,List.take_take,Nat.min_eq_left (Nat.le_succ _)] at hb
      have he := hb.trans h
      rw [show relativeShape S l (u.take (k+1)) = relativeShape S l (u.take k) by
        rw [take_succ_letter u (by omega),relativeShape_append_letter,hul,if_neg hI],
        show relativeShape S l (v.take (k+1)) = relativeShape S l (v.take k) by
        rw [take_succ_letter v (by omega),relativeShape_append_letter,hvl,if_neg hI]]
      exact he

theorem compressed_level_relations {S : Set Word} (l n : Nat)
    {u v : Word} (hu : u ∈ level S n) (hv : v ∈ level S n) :
    PairRelations u v (relativeShape S l u) (relativeShape S l v) := by
  obtain ⟨⟨U,hU,huU⟩,hlen⟩ := hu
  obtain ⟨⟨V,hV,hvV⟩,hlen'⟩ := hv
  have he := List.prefix_iff_eq_take.mp huU
  have he' := List.prefix_iff_eq_take.mp hvV
  rw [hlen] at he
  rw [hlen'] at he'
  have h := compressed_relations_at_cut l hU hV n
    (by have h := huU.length_le; omega) (by have h := hvV.length_le; omega)
  rwa [← he,← he'] at h

end PosetDiariesFatTrees
