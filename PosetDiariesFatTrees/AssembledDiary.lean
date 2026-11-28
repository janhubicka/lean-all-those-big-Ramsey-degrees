import PosetDiariesFatTrees.BoringIntervals
import PosetDiariesFatTrees.RefinementSchedule
import PosetDiariesFatTrees.TraceCompressionDiary

/-! The coherent union of the refinement frames, with an exact
description of the prefix tree of its leaves. Repeated frame
heights are allowed. At a leaf boundary the old leaf exists only
at the left endpoint, and its successors are removed explicitly. -/
namespace PosetDiariesFatTrees.LevelRefinement

variable {s : Nat → Word} (hs : Source s)

def sourceLeaf (s : Nat → Word) (i : Nat) : level (Set.range s) (s i).length :=
  ⟨s i,⟨⟨s i,⟨i,rfl⟩,List.prefix_rfl⟩,rfl⟩⟩

noncomputable def imageLeaf (i : Nat) : Word :=
  (frames hs (s i).length).val.map (sourceLeaf s i)

@[simp] theorem imageLeaf_length (i : Nat) :
    (imageLeaf hs i).length = height hs (s i).length :=
  (frames hs (s i).length).val.length_eq _

theorem imageLeaf_strict : StrictMono (fun i => (imageLeaf hs i).length) := by
  intro i j hij
  change (imageLeaf hs i).length < (imageLeaf hs j).length
  rw [imageLeaf_length,imageLeaf_length]
  exact height_leaves_strict hs hij

theorem frame_ancestor_prefix {n m : Nat} (hnm : n ≤ m) (x : level (Set.range s) m) :
    (frames hs n).val.map (levelAncestor (Set.range s) n m hnm x) <+:
      (frames hs m).val.map x := by
  induction m,hnm using Nat.le_induction with
  | base =>
    rw [levelAncestor_self]
  | succ m hm ih =>
    have h := ih (levelParent (Set.range s) m x)
    have h' := (bridges hs m).parent_prefix x
    have hh := h.trans h'
    rwa [← levelAncestor_succ,levelAncestor_comp] at hh

theorem frame_leaf_prefix {n i : Nat} (h : n ≤ (s i).length) :
    (frames hs n).val.map (levelAncestor (Set.range s) n (s i).length h
      (sourceLeaf s i)) <+: imageLeaf hs i :=
  frame_ancestor_prefix hs h (sourceLeaf s i)

theorem frame_leaf_take {n i : Nat} (h : n ≤ (s i).length) :
    (imageLeaf hs i).take (height hs n) =
      (frames hs n).val.map (levelAncestor (Set.range s) n (s i).length h
        (sourceLeaf s i)) := by
  have he := List.prefix_iff_eq_take.mp (frame_leaf_prefix hs h)
  rw [(frames hs n).val.length_eq] at he
  exact he.symm

theorem early_leaf_short {n i : Nat} (h : (s i).length < n) :
    (imageLeaf hs i).length < height hs n := by
  rw [imageLeaf_length]
  exact (height_leaf_lt hs i).trans_le (height_mono hs (Nat.succ_le_of_lt h))

theorem frame_level (n : Nat) :
    level (Set.range (imageLeaf hs)) (height hs n) = Set.range (frames hs n).val.map := by
  ext w
  constructor
  · rintro ⟨⟨v,⟨i,rfl⟩,hp⟩,hw⟩
    have hn : n ≤ (s i).length := by
      by_contra! h
      have he := early_leaf_short hs h
      have hl := hp.length_le
      omega
    have he := List.prefix_iff_eq_take.mp hp
    rw [hw,frame_leaf_take hs hn] at he
    exact ⟨_,he.symm⟩
  · rintro ⟨x,rfl⟩
    obtain ⟨⟨v,⟨i,hi⟩,hp⟩,hx⟩ := x.property
    have hlen : n ≤ (s i).length := by
      have hh := hp.length_le
      rwa [hx,← hi] at hh
    have he : levelAncestor (Set.range s) n (s i).length hlen (sourceLeaf s i) = x := by
      apply Subtype.ext
      change (s i).take n = x.val
      have ht := List.prefix_iff_eq_take.mp hp
      rw [hx,← hi] at ht
      exact ht.symm
    refine ⟨⟨imageLeaf hs i,⟨i,rfl⟩,?_⟩,(frames hs n).val.length_eq x⟩
    have hh := frame_leaf_prefix hs hlen
    rwa [he] at hh

/-- Away from a removed leaf, all prefixes at an intermediate cut
are truncations of the next complete frame. -/
theorem intermediate_level (n k : Nat)
    (hlo : height hs n ≤ k) (hhi : k ≤ height hs (n+1))
    (hno : height hs n < k ∨ ¬ HasLeaf (Set.range s) n) :
    level (Set.range (imageLeaf hs)) k = cutRange (frames hs (n+1)).val k := by
  ext w
  constructor
  · rintro ⟨⟨v,⟨i,rfl⟩,hp⟩,hw⟩
    have hlen := hp.length_le
    rw [hw] at hlen
    have hn : n+1 ≤ (s i).length := by
      by_contra! hh
      rcases lt_or_eq_of_le (show (s i).length ≤ n by omega) with h | h
      · have he := early_leaf_short hs h
        omega
      · rcases hno with h' | h'
        · rw [imageLeaf_length,h] at hlen
          omega
        · exact h' ⟨s i,⟨i,rfl⟩,h⟩
    have he := List.prefix_iff_eq_take.mp hp
    rw [hw] at he
    have hh := frame_leaf_take hs hn
    refine ⟨levelAncestor (Set.range s) (n+1) (s i).length hn (sourceLeaf s i),?_⟩
    change ((frames hs (n+1)).val.map (levelAncestor (Set.range s) (n+1) (s i).length hn (sourceLeaf s i))).take k = w
    rw [← hh,List.take_take,Nat.min_eq_left hhi]
    exact he.symm
  · rintro ⟨x,rfl⟩
    obtain ⟨⟨v,⟨i,hi⟩,hp⟩,hx⟩ := x.property
    have hlen : n+1 ≤ (s i).length := by
      have hh := hp.length_le
      rwa [hx,← hi] at hh
    have he : levelAncestor (Set.range s) (n+1) (s i).length hlen (sourceLeaf s i) = x := by
      apply Subtype.ext
      change (s i).take (n+1) = x.val
      have ht := List.prefix_iff_eq_take.mp hp
      rw [hx,← hi] at ht
      exact ht.symm
    have hh := frame_leaf_prefix hs hlen
    rw [he] at hh
    refine ⟨⟨imageLeaf hs i,⟨i,rfl⟩,(List.take_prefix _ _).trans hh⟩,?_⟩
    simp [(frames hs (n+1)).val.length_eq x,show k ≤ (frames hs (n+1)).val.height from hhi]

theorem postLeaf_take (i j : Nat) (hij : i < j) :
    (imageLeaf hs j).take ((imageLeaf hs i).length+1) =
      (frames hs (s i).length).val.map
        (levelAncestor (Set.range s) (s i).length (s j).length
          (hs.lengths hij).le (sourceLeaf s j)) ++ [1] := by
  let n := (s i).length
  let b := bridges hs n
  have hn : HasLeaf (Set.range s) n := ⟨s i,⟨i,rfl⟩,rfl⟩
  have hle : n+1 ≤ (s j).length := Nat.succ_le_of_lt (hs.lengths hij)
  let x := levelAncestor (Set.range s) (n+1) (s j).length hle (sourceLeaf s j)
  have hpre : b.start.map x <+: imageLeaf hs j :=
    (b.path.prefixes x).trans (frame_leaf_prefix hs hle)
  have he := List.prefix_iff_eq_take.mp hpre
  rw [b.start.length_eq x,b.leaf_height hn] at he
  rw [b.leaf_map hn x,← levelAncestor_succ,levelAncestor_comp] at he
  rw [imageLeaf_length]
  exact he.symm

theorem actual_event (k : Nat) :
    ∃ e : DiaryEvent, e.holds (level (Set.range (imageLeaf hs)) k)
      (level (Set.range (imageLeaf hs)) (k+1)) := by
  obtain ⟨n,hlo,hhi⟩ := exists_height_interval hs k
  let b := bridges hs n
  by_cases hn : HasLeaf (Set.range s) n
  · by_cases he : k = height hs n
    · subst k
      rw [frame_level hs n,intermediate_level hs n _ (by omega) (by omega) (Or.inl (by omega))]
      have hcut := cutRange_eq_of_prefixes b.start (frames hs (n+1)).val b.path.prefixes
        (show height hs n+1 ≤ b.start.height by rw [b.leaf_height hn]; exact le_rfl)
      rw [← hcut,show height hs n+1 = b.start.height from (b.leaf_height hn).symm,cutRange_self]
      exact ⟨.leaf,b.leaf_event hn⟩
    · rw [intermediate_level hs n k hlo hhi.le (Or.inl (by omega)),
        intermediate_level hs n (k+1) (by omega) (by omega) (Or.inl (by omega))]
      apply b.path.event_at
      · rw [b.leaf_height hn]
        change height hs n+1 ≤ k
        omega
      · exact hhi
  · rw [intermediate_level hs n k hlo hhi.le (Or.inr hn),
      intermediate_level hs n (k+1) (by omega) (by omega) (Or.inr hn)]
    apply b.path.event_at
    · rwa [b.noLeaf_height hn]
    · exact hhi

theorem leaf_pair_at_common {i j : Nat} (hij : i ≤ j) :
    wordDelta (imageLeaf hs i) (imageLeaf hs j) = wordDelta (s i) (s j) ∧
    wordDelta (imageLeaf hs j) (imageLeaf hs i) = wordDelta (s j) (s i) := by
  let n := (s i).length
  have hlen : n ≤ (s j).length := hs.lengths.monotone hij
  let x := sourceLeaf s i
  let y := levelAncestor (Set.range s) n (s j).length hlen (sourceLeaf s j)
  have hp := frame_leaf_prefix hs hlen
  have hi : (imageLeaf hs i).length ≤ (imageLeaf hs j).length :=
    (imageLeaf_strict hs).monotone hij
  have ht := frame_leaf_take hs hlen
  have he : (imageLeaf hs i).take (height hs n) = imageLeaf hs i :=
    List.take_of_length_le (imageLeaf_length hs i).le
  have hsx : (s i).take n = s i := List.take_of_length_le le_rfl
  have hmin : height hs n = min (imageLeaf hs i).length (imageLeaf hs j).length := by
    rw [min_eq_left hi,imageLeaf_length]
  have hmin' : n = min (s i).length (s j).length := (min_eq_left hlen).symm
  constructor
  · rw [← wordDelta_take_common _ _ hmin,he,ht]
    change wordDelta ((frames hs n).val.map x) ((frames hs n).val.map y) = _
    rw [Frame.distance _ hs.compatible]
    change wordDelta (s i) ((s j).take n) = _
    rw [← wordDelta_take_common _ _ hmin',hsx]
  · rw [← wordDelta_take_common _ _ (hmin.trans (min_comm _ _)),he,ht]
    change wordDelta ((frames hs n).val.map y) ((frames hs n).val.map x) = _
    rw [Frame.distance _ hs.compatible]
    change wordDelta ((s j).take n) (s i) = _
    rw [← wordDelta_take_common _ _ (hmin'.trans (min_comm _ _)),hsx]

theorem imageLeaf_distance (i j : Nat) :
    wordDelta (imageLeaf hs i) (imageLeaf hs j) = wordDelta (s i) (s j) := by
  rcases le_total i j with h | h
  · exact (leaf_pair_at_common hs h).1
  · exact (leaf_pair_at_common hs h).2

theorem imageLeaf_prefixAntichain : PrefixAntichain (Set.range (imageLeaf hs)) := by
  rintro _ ⟨i,rfl⟩ _ ⟨j,rfl⟩ hp
  have hij : i ≤ j := (imageLeaf_strict hs).le_iff_le.mp hp.length_le
  have hlen := hs.lengths.monotone hij
  have he := List.prefix_iff_eq_take.mp hp
  rw [imageLeaf_length,frame_leaf_take hs hlen] at he
  have ht := (frames hs (s i).length).property.1 he
  have hv := congrArg (fun z : level (Set.range s) (s i).length => z.val) ht
  change s i = (s j).take (s i).length at hv
  have hpre : s i <+: s j := hv.symm ▸ List.take_prefix _ _
  have he' := hs.antichain _ ⟨i,rfl⟩ _ ⟨j,rfl⟩ hpre
  have he'' := hs.lengths.injective (congrArg List.length he')
  rw [he'']

theorem leaf_lex_forward {i j : Nat} (hij : i ≤ j) (h : lexLT (s i) (s j)) :
    lexLT (imageLeaf hs i) (imageLeaf hs j) := by
  have hn := hs.lengths.monotone hij
  let x := sourceLeaf s i
  let y := levelAncestor (Set.range s) (s i).length (s j).length hn (sourceLeaf s j)
  have hne : x.val ≠ y.val := by
    intro he
    have he' : s i = (s j).take (s i).length := he
    have hpre : s i <+: s j := by rw [he']; exact List.take_prefix _ _
    exact lexLT_ne h (hs.antichain _ ⟨i,rfl⟩ _ ⟨j,rfl⟩ hpre)
  have hl : lexLT x.val y.val := lexLT_reflect_prefix
    (x.property.2.trans y.property.2.symm) hne h List.prefix_rfl (List.take_prefix _ _)
  have hh := (frames hs (s i).length).val.lex_strict (frames hs (s i).length).property.1 hl
  exact lexLT_extend_prefix ((frames hs (s i).length).val.length_eq x |>.trans
    ((frames hs (s i).length).val.length_eq y).symm) hh List.prefix_rfl (frame_leaf_prefix hs hn)

theorem leaf_lex_reverse {i j : Nat} (hij : i ≤ j) (h : lexLT (s j) (s i)) :
    lexLT (imageLeaf hs j) (imageLeaf hs i) := by
  have hn := hs.lengths.monotone hij
  let x := sourceLeaf s i
  let y := levelAncestor (Set.range s) (s i).length (s j).length hn (sourceLeaf s j)
  have hne : y.val ≠ x.val := by
    intro he
    have he' : (s j).take (s i).length = s i := he
    have hpre : s i <+: s j := by rw [← he']; exact List.take_prefix _ _
    exact lexLT_ne h (hs.antichain _ ⟨i,rfl⟩ _ ⟨j,rfl⟩ hpre).symm
  have hl : lexLT y.val x.val := lexLT_reflect_prefix
    (y.property.2.trans x.property.2.symm) hne h (List.take_prefix _ _) List.prefix_rfl
  have hh := (frames hs (s i).length).val.lex_strict (frames hs (s i).length).property.1 hl
  exact lexLT_extend_prefix ((frames hs (s i).length).val.length_eq y |>.trans
    ((frames hs (s i).length).val.length_eq x).symm) hh (frame_leaf_prefix hs hn) List.prefix_rfl

theorem imageLeaf_lex_iff (i j : Nat) :
    lexLT (imageLeaf hs i) (imageLeaf hs j) ↔ lexLT (s i) (s j) := by
  have hf (i j : Nat) (h : lexLT (s i) (s j)) :
      lexLT (imageLeaf hs i) (imageLeaf hs j) := by
    rcases le_total i j with h' | h'
    · exact leaf_lex_forward hs h' h
    · exact leaf_lex_reverse hs h' h
  refine ⟨?_,hf i j⟩
  intro h
  rcases lexLT_trichotomy (s i) (s j) with h' | h' | h'
  · exact h'
  · have he := hs.lengths.injective (congrArg List.length h')
    subst j
    exact False.elim (lexLT_ne h rfl)
  · exact False.elim (lexLT_asymm h (hf j i h'))

theorem imageLeaf_compatible : PairwiseCompatible (Set.range (imageLeaf hs)) := by
  rintro _ ⟨i,rfl⟩ _ ⟨j,rfl⟩ h
  apply (compatible_iff_wordDelta _ _).mpr
  rw [imageLeaf_distance hs i j,imageLeaf_distance hs j i]
  exact (compatible_iff_wordDelta _ _).mp
    (hs.compatible _ ⟨i,rfl⟩ _ ⟨j,rfl⟩ ((imageLeaf_lex_iff hs i j).mp h))

theorem imageLeaf_prec (i j : Nat) :
    wordPrec (s i) (s j) ↔ wordPrec (imageLeaf hs i) (imageLeaf hs j) := by
  by_cases h : lexLT (s i) (s j)
  · rw [compatible_prec_iff_wordDelta (hs.compatible _ ⟨i,rfl⟩ _ ⟨j,rfl⟩ h),
      compatible_prec_iff_wordDelta (imageLeaf_compatible hs _ ⟨i,rfl⟩ _ ⟨j,rfl⟩
        ((imageLeaf_lex_iff hs i j).mpr h)),imageLeaf_distance]
  · exact ⟨fun hp => False.elim (h (wordPrec_lexLT hp)),
      fun hp => False.elim (h ((imageLeaf_lex_iff hs i j).mp (wordPrec_lexLT hp)))⟩

theorem imageLeaf_fixed (i : Nat) :
    shape (Set.range (imageLeaf hs)) (imageLeaf hs i) = imageLeaf hs i := by
  classical
  let Y := Set.range (imageLeaf hs)
  unfold shape
  rw [relativeShape_retained]
  have he : retained Y 0 (imageLeaf hs i).length = List.range (imageLeaf hs i).length := by
    unfold retained
    apply List.filter_eq_self.mpr
    intro k hk
    obtain ⟨e,he⟩ := actual_event hs k
    have h := (traceStep_interesting_iff (imageLeaf_compatible hs)
      (show traceStep Y k (some e) from he)).mpr (by simp)
    have h' : Interesting Y k := h
    simp [h']
  rw [he]
  apply List.ext_getElem (by simp)
  intro k hk hk'
  rw [List.getElem_map,List.getElem_range]
  exact letterAt_get _ _ hk'

theorem imageLeaf_diary : IsDiary (Set.range (imageLeaf hs)) := by
  classical
  let Y := Set.range (imageLeaf hs)
  let e (k : Nat) := Classical.choose (actual_event hs k)
  apply diary_of_fixed_trace Y (imageLeaf_compatible hs) (imageLeaf_prefixAntichain hs)
    (by rintro _ ⟨i,rfl⟩; exact imageLeaf_fixed hs i) (fun k => some (e k))
  intro k
  exact Classical.choose_spec (actual_event hs k)

end PosetDiariesFatTrees.LevelRefinement
