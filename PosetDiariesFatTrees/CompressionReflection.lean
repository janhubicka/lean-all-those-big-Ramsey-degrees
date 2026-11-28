import PosetDiariesFatTrees.DiaryCompatibility
import PosetDiariesFatTrees.ShapeMaps

/-! Compression reflects compatibility without presupposing it.
At a deleted level the parent map is a level isomorphism and a
compatible pair cannot first become incompatible. At a retained
level, both compressed words acquire their actual next letters. -/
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

/-- At a common prefix cut the orientation is preserved, without
any compatibility assumption on the family. -/
theorem compressed_lex_at_cut {S : Set Word} (l : Nat)
    {u v : Word} (hu : u ∈ S) (hv : v ∈ S)
    (k : Nat) (hku : k ≤ u.length) (hkv : k ≤ v.length) :
    lexLT (relativeShape S l (u.take k)) (relativeShape S l (v.take k)) ↔
      lexLT (u.take k) (v.take k) := by
  classical
  induction k with
  | zero => simp [relativeShape,lexLT]
  | succ k ih =>
    have hku' : k ≤ u.length := by omega
    have hkv' : k ≤ v.length := by omega
    have hul : (u.take k).length = k := by simp [hku']
    have hvl : (v.take k).length = k := by simp [hkv']
    have hlen := hul.trans hvl.symm
    have hclen := relativeShape_equal_lengths S l hlen
    have hi := ih hku' hkv'
    let a := letterAt u k
    let b := letterAt v k
    rw [take_succ_letter u (by omega),take_succ_letter v (by omega),
      relativeShape_append_letter,relativeShape_append_letter,hul,hvl]
    by_cases h : k < l ∨ Interesting S k
    · simp only [if_pos h]
      by_cases he : u.take k = v.take k
      · rw [he,lexLT_snoc_iff_same,lexLT_snoc_iff_same]
      · have he' : relativeShape S l (u.take k) ≠ relativeShape S l (v.take k) := by
          intro hEq
          exact he (RootedWord.compression_level_injOn S l k
            (prefix_level_of_leaf hu hku') (prefix_level_of_leaf hv hkv') hEq)
        have h₁ : lexLT (relativeShape S l (u.take k) ++ [a])
            (relativeShape S l (v.take k) ++ [b]) ↔
            lexLT (relativeShape S l (u.take k)) (relativeShape S l (v.take k)) :=
          ⟨fun h => lexLT_reflect_prefix hclen he' h (List.prefix_append _ _) (List.prefix_append _ _),
            fun h => lexLT_extend_prefix hclen h (List.prefix_append _ _) (List.prefix_append _ _)⟩
        have h₂ : lexLT (u.take k ++ [a]) (v.take k ++ [b]) ↔ lexLT (u.take k) (v.take k) :=
          ⟨fun h => lexLT_reflect_prefix hlen he h (List.prefix_append _ _) (List.prefix_append _ _),
            fun h => lexLT_extend_prefix hlen h (List.prefix_append _ _) (List.prefix_append _ _)⟩
        exact h₁.trans (hi.trans h₂.symm)
    · simp only [if_neg h]
      let x : level S (k+1) := ⟨u.take (k+1),prefix_level_of_leaf hu hku⟩
      let y : level S (k+1) := ⟨v.take (k+1),prefix_level_of_leaf hv hkv⟩
      have hh := (boring_pair_preserved (fun hi => h (Or.inr hi)) x y).1
      change lexLT (u.take (k+1)) (v.take (k+1)) ↔
        lexLT ((u.take (k+1)).take k) ((v.take (k+1)).take k) at hh
      rw [List.take_take,List.take_take,Nat.min_eq_left (Nat.le_succ _),
        take_succ_letter u (by omega),take_succ_letter v (by omega)] at hh
      exact hi.trans hh.symm

/-- Reflect compatibility and both distances up to any common
prefix, provided the compressed family is compatible. -/
theorem compressed_cut_reflect {S : Set Word} (hc : PairwiseCompatible (shapeType S))
    {u v : Word} (hu : u ∈ S) (hv : v ∈ S)
    (k : Nat) (hku : k ≤ u.length) (hkv : k ≤ v.length) :
    CompatiblePair (u.take k) (v.take k) ∧
      wordDelta (shape S (u.take k)) (shape S (v.take k)) = wordDelta (u.take k) (v.take k) ∧
      wordDelta (shape S (v.take k)) (shape S (u.take k)) = wordDelta (v.take k) (u.take k) := by
  classical
  induction k with
  | zero =>
    simp [shape,relativeShape,CompatiblePair,lexLT]
  | succ k ih =>
    have hku' : k ≤ u.length := by omega
    have hkv' : k ≤ v.length := by omega
    obtain ⟨hc₀,hd,hr⟩ := ih hku' hkv'
    have hul : (u.take k).length = k := by simp [hku']
    have hvl : (v.take k).length = k := by simp [hkv']
    have hlen := hul.trans hvl.symm
    have hclen := relativeShape_equal_lengths S 0 hlen
    let x : level S (k+1) := ⟨u.take (k+1),prefix_level_of_leaf hu hku⟩
    let y : level S (k+1) := ⟨v.take (k+1),prefix_level_of_leaf hv hkv⟩
    by_cases hI : Interesting S k
    · have h₁ :
          wordDelta (shape S (u.take (k+1))) (shape S (v.take (k+1))) =
            wordDelta (u.take (k+1)) (v.take (k+1)) := by
        unfold shape at hd ⊢
        rw [take_succ_letter u (by omega),take_succ_letter v (by omega),
          relativeShape_append_letter,relativeShape_append_letter,hul,hvl,
          if_pos (Or.inr hI),if_pos (Or.inr hI),
          wordDelta_append_letter hclen,wordDelta_append_letter hlen,hd]
      have h₂ :
          wordDelta (shape S (v.take (k+1))) (shape S (u.take (k+1))) =
            wordDelta (v.take (k+1)) (u.take (k+1)) := by
        unfold shape at hr ⊢
        rw [take_succ_letter v (by omega),take_succ_letter u (by omega),
          relativeShape_append_letter,relativeShape_append_letter,hvl,hul,
          if_pos (Or.inr hI),if_pos (Or.inr hI),
          wordDelta_append_letter hclen.symm,wordDelta_append_letter hlen.symm,hr]
      have hC : CompatiblePair (shape S (u.take (k+1))) (shape S (v.take (k+1))) :=
        compatiblePair_common_prefix
          (compatiblePair_of_family hc ⟨u,hu,rfl⟩ ⟨v,hv,rfl⟩)
          (relativeShape_equal_lengths S 0 (x.property.2.trans y.property.2.symm))
          (relativeShape_prefix (List.take_prefix _ _)) (relativeShape_prefix (List.take_prefix _ _))
      refine ⟨⟨?_,?_⟩,h₁,h₂⟩
      · intro hl
        have hc' := hC.1 ((compressed_lex_at_cut 0 hu hv (k+1) hku hkv).mpr hl)
        rw [compatible_iff_wordDelta,h₁,h₂] at hc'
        exact (compatible_iff_wordDelta _ _).mpr hc'
      · intro hl
        have hc' := hC.2 ((compressed_lex_at_cut 0 hv hu (k+1) hkv hku).mpr hl)
        rw [compatible_iff_wordDelta,h₁,h₂] at hc'
        exact (compatible_iff_wordDelta _ _).mpr hc'
    · have htakeU : x.val.take k = u.take k := by simp [x,List.take_take,Nat.min_eq_left (Nat.le_succ _)]
      have htakeV : y.val.take k = v.take k := by simp [y,List.take_take,Nat.min_eq_left (Nat.le_succ _)]
      have hc' : CompatiblePair (x.val.take k) (y.val.take k) := by rw [htakeU,htakeV]; exact hc₀
      have hD := boring_pair_distance hI x y hc'
      have hR := boring_pair_distance hI y x (compatiblePair_symm.mp hc')
      rw [htakeU,htakeV] at hD hR
      refine ⟨(boring_pair_preserved hI x y).2.mpr hc',?_ ,?_⟩
      · unfold shape at hd ⊢
        rw [take_succ_letter u (by omega),take_succ_letter v (by omega),
          relativeShape_append_letter,relativeShape_append_letter,hul,hvl,
          if_neg (by simpa using hI : ¬ (k < 0 ∨ Interesting S k)),
          if_neg (by simpa using hI : ¬ (k < 0 ∨ Interesting S k)),hd,
          ← take_succ_letter u (by omega),← take_succ_letter v (by omega)]
        exact hD.symm
      · unfold shape at hr ⊢
        rw [take_succ_letter v (by omega),take_succ_letter u (by omega),
          relativeShape_append_letter,relativeShape_append_letter,hvl,hul,
          if_neg (by simpa using hI : ¬ (k < 0 ∨ Interesting S k)),
          if_neg (by simpa using hI : ¬ (k < 0 ∨ Interesting S k)),hr,
          ← take_succ_letter v (by omega),← take_succ_letter u (by omega)]
        exact hR.symm

theorem shapeType_compatible_iff (S : Set Word) :
    PairwiseCompatible (shapeType S) ↔ PairwiseCompatible S := by
  refine ⟨?_,shapeType_pairwiseCompatible S⟩
  intro h u hu v hv hlex
  exact compatible_of_commonCut hlex
    (compressed_cut_reflect h hu hv _ (min_le_left _ _) (min_le_right _ _)).1

theorem diaryType_compatible {S : Set Word} (h : IsDiary (shapeType S)) :
    PairwiseCompatible S :=
  (shapeType_compatible_iff S).mp (diary_compatible h)

theorem diaryType_antichain {S : Set Word} (h : IsDiary (shapeType S)) :
    PrefixAntichain S := by
  intro u hu v hv hp
  have hc := diaryType_compatible h
  apply RootedWord.compression_injOn S hu hv
  exact h.1 _ ⟨u,hu,rfl⟩ _ ⟨v,hv,rfl⟩ ((shape_prefix_iff hc hu hv).mpr hp)

theorem subdiary {S Z : Set Word} (hD : IsDiary S) (hZ : Z ⊆ S) :
    IsDiary (shapeType Z) :=
  compatible_subdiary (diary_compatible hD) hD hZ

theorem subdiary_of_type {S Z : Set Word} (hD : IsDiary (shapeType S)) (hZ : Z ⊆ S) :
    IsDiary (shapeType Z) :=
  subdiary_of_diary_type (fun D hc hd E hE => compatible_subdiary hc hd hE)
    (diaryType_compatible hD) hD hZ

end PosetDiariesFatTrees
