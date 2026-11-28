import PosetDiariesFatTrees.LevelStructure
import PosetDiariesFatTrees.RootedReplacement

/-! Rooted synchronization with the source hypotheses as stated in
the manuscript. Compatibility is inferred from the roots and
the allowed transitions, not imposed on the source. -/
namespace PosetDiariesFatTrees

def BoringAppendAt (S : Set Word) (n : Nat) : Prop :=
  (¬ ∃ w ∈ S, w.length = n) ∧
  ∃ e : Word → Letter, level S (n+1) = appendBy (level S n) e ∧
    ∀ u ∈ level S n, ∀ v ∈ level S n, (e v).val ≤ (e u).val+wordDelta u v

structure RootedTraceSource (S : Set Word) (l : Nat) : Prop where
  antichain : PrefixAntichain S
  final_singleton : S.Finite → ∀ n, (∃ w ∈ S, w.length = n) →
    (∀ w ∈ S, w.length ≤ n) → ∃! w, w ∈ level S n
  transitions : ∀ n, l ≤ n → (∃ w ∈ S, n < w.length) →
    (∃ e : DiaryEvent, e.holds (level S n) (level S (n+1))) ∨ BoringAppendAt S n

theorem boringAppendAt_step {S : Set Word} {n : Nat}
    (hc : PairwiseCompatible (level S n)) (h : BoringAppendAt S n) :
    PairwiseCompatible (level S (n+1)) ∧ ¬ Interesting S n := by
  obtain ⟨hn,e,he,h⟩ := h
  obtain ⟨hcomp,hiso⟩ := nonexpansive_levelIso (fun _ h => h.2) hc e h
  rw [← he] at hcomp hiso
  refine ⟨hcomp,?_⟩
  intro hI
  rcases hI with hI | hI | hI
  · exact hI hiso
  · obtain ⟨u,hu,v,hv,hbad,_⟩ := hI
    exact hbad (compatiblePair_of_family hcomp hu hv)
  · exact hn hI

theorem RootedTraceSource.level_compatible {S : Set Word} {l : Nat}
    (hS : RootedTraceSource S l) (hc : PairwiseCompatible (level S l)) :
    ∀ n, l ≤ n → PairwiseCompatible (level S n) := by
  intro n hn
  induction n,hn using Nat.le_induction with
  | base => exact hc
  | succ n hn ih =>
    by_cases hlong : ∃ w ∈ S, n < w.length
    · rcases hS.transitions n hn hlong with ⟨e,he⟩ | he
      · exact diaryEvent_compatible ih he
      · exact (boringAppendAt_step ih he).1
    · have hempty : level S (n+1) = ∅ :=
        level_empty_of_short (fun w hw => by
          have h : w.length ≤ n := by
            by_contra! h
            exact hlong ⟨w,hw,h⟩
          omega)
      rw [hempty]
      intro _ h
      exact False.elim h

theorem RootedTraceSource.compatible {S : Set Word} {l : Nat}
    (hS : RootedTraceSource S l) (hc : PairwiseCompatible (level S l))
    (hl : ∀ w ∈ S, l ≤ w.length) : PairwiseCompatible S := by
  intro u hu v hv hlex
  apply compatible_of_commonCut hlex
  let n := min u.length v.length
  have hcn := hS.level_compatible hc n (le_min (hl u hu) (hl v hv))
  exact compatiblePair_of_family hcn
    (prefix_level_of_leaf hu (min_le_left _ _))
    (prefix_level_of_leaf hv (min_le_right _ _))

theorem RootedTraceSource.trace {S : Set Word} {l : Nat}
    (hS : RootedTraceSource S l) (hc : PairwiseCompatible (level S l)) :
    ∃ e : Nat → Option DiaryEvent, ∀ i, traceStep S (l+i) (e i) := by
  classical
  have step (n : Nat) (hn : l ≤ n) : ∃ e : Option DiaryEvent, traceStep S n e := by
    by_cases hlong : ∃ w ∈ S, n < w.length
    · rcases hS.transitions n hn hlong with ⟨e,he⟩ | he
      · exact ⟨some e,he⟩
      · exact ⟨none,(boringAppendAt_step (hS.level_compatible hc n hn) he).2⟩
    · have hb (w : Word) (hw : w ∈ S) : w.length ≤ n := by
        by_contra! h
        exact hlong ⟨w,hw,h⟩
      have hempty : level S (n+1) = ∅ :=
        level_empty_of_short (fun w hw => Nat.lt_succ_of_le (hb w hw))
      by_cases he : ∃ w ∈ S, w.length = n
      · obtain ⟨w,hw,hu⟩ := hS.final_singleton (finite_of_bounded_lengths n hb) n he hb
        have hsingle : level S n = {w} := by
          ext u
          constructor
          · intro h
            exact Set.mem_singleton_iff.mpr (hu u h)
          · rintro rfl
            exact hw
        refine ⟨some .leaf,w,hw,?_ ,?_⟩
        · intro u hu' hne
          rw [hsingle] at hu'
          exact False.elim (hne (Set.mem_singleton_iff.mp hu'))
        · rw [hempty,hsingle]
          simp [appendBy]
      · have hempty' : level S n = ∅ := level_empty_of_short (fun w hw =>
          lt_of_le_of_ne (hb w hw) (fun h => he ⟨w,hw,h⟩))
        refine ⟨none,?_⟩
        intro hi
        rcases hi with hi | hi | hi
        · apply hi
          rw [hempty,hempty']
          exact ⟨LevelIso.refl _⟩
        · obtain ⟨u,hu,_,_,_,_⟩ := hi
          rw [hempty] at hu
          exact hu
        · exact he hi
  exact ⟨fun i => Classical.choose (step (l+i) (Nat.le_add_right l i)),
    fun i => Classical.choose_spec (step (l+i) (Nat.le_add_right l i))⟩

namespace RootedWord

variable {A : Set Word} [Finite A] [Nonempty A]

theorem absolute_level_subset_roots {l : Nat} (hl : ∀ a ∈ A, a.length = l)
    (S : Set (RootedWord A)) : level (absolute '' S) l ⊆ A := by
  rintro w ⟨⟨v,⟨x,hx,rfl⟩,hp⟩,hlen⟩
  have hr : x.root.val <+: x.absolute := List.prefix_append _ _
  have he : w.length = x.root.val.length := hlen.trans (hl _ x.root.property).symm
  have hw := (List.prefix_of_prefix_length_le hp hr he.le).eq_of_length he
  rw [hw]
  exact x.root.property

/-- Parts (1)--(2) of rooted synchronization, with no extra
source compatibility or target subdiary premise. -/
theorem rooted_synchronisation {l : Nat} (hl : ∀ a ∈ A, a.length = l)
    (Y : Set Word) (hY : IsDiary (shapeType Y))
    (hA : A ⊆ level Y l) (hno : ∀ a ∈ A, a ∉ Y)
    (f : RootedWord A → Word) (hf : Function.Injective f)
    (hfY : ∀ x, f x ∈ Y)
    (hprec : ∀ x y, wordPrec (f x) (f y) ↔ wordPrec x.absolute y.absolute)
    (hroot : ∀ x, x.root.val <+: f x) :
    ∃ J : RootedWord A → Word, Function.Injective J ∧
      (∀ x y, wordPrec (J x) (J y) ↔ wordPrec x.absolute y.absolute) ∧
      (∀ x, J x ∈ Y ∧ x.root.val <+: J x ∧ l < (J x).length ∧
        ∃ y : RootedWord A, y.root = x.root ∧ J x = f y) ∧
      ∀ S : Set (RootedWord A), RootedTraceSource (absolute '' S) l →
        ∀ x ∈ S, relativeShape (absolute '' S) l x.absolute =
          relativeShape (J '' S) l (J x) := by
  have hcY := diaryType_compatible hY
  have haY := diaryType_antichain hY
  obtain ⟨J,hJ,hjp,hcontain,hcomp⟩ := exists_rooted_compression hl Y hcY haY hY
    (fun D _ hd E he => subdiary hd he) f hf hfY hprec hroot
  refine ⟨J,hJ,hjp,?_,?_⟩
  · intro x
    obtain ⟨y,hy,he⟩ := hcontain x
    have hpre : x.root.val <+: J x := by rw [he,← hy]; exact hroot y
    have hj := hfY y
    rw [← he] at hj
    have hl' : l ≤ (J x).length := by
      have hh := hpre.length_le
      rwa [hl _ x.root.property] at hh
    refine ⟨hj,hpre,lt_of_le_of_ne hl' ?_,y,hy,he⟩
    intro he'
    have he'' : x.root.val = J x := hpre.eq_of_length
      ((hl _ x.root.property).trans he')
    apply hno _ x.root.property
    rwa [he'']
  · intro S hS x hx
    have hcA := compatible_mono_set hA (compatible_level hcY l)
    have hc := compatible_mono_set (absolute_level_subset_roots hl S) hcA
    have hlong (w : Word) (hw : w ∈ absolute '' S) : l ≤ w.length := by
      obtain ⟨z,hz,rfl⟩ := hw
      rw [absolute_length hl]
      omega
    exact hcomp S (hS.compatible hc hlong) hS.antichain (hS.trace hc) x hx

end RootedWord

namespace CodedPoset

theorem splice_type_of_relative {W T : Set Word} {l : Nat} (f : Word → Word)
    (hW : ∀ w ∈ W, w.length < l) (hTl : ∀ w ∈ T, l ≤ w.length)
    (hfl : ∀ w ∈ T, l < (f w).length)
    (hfr : ∀ w ∈ T, (f w).take l = w.take l)
    (hcomp : ∀ w ∈ T, relativeShape T l w = relativeShape (f '' T) l (f w)) :
    (∀ k ≤ l, level (W ∪ f '' T) k = level (W ∪ T) k) ∧
      (W ∪ f '' T) ∩ {w | w.length < l} = W ∧
      (¬ ∃ w ∈ W ∪ f '' T, w.length = l) ∧
      shapeType (W ∪ f '' T) = shapeType (W ∪ T) := by
  have hUl (w : Word) (hw : w ∈ f '' T) : l < w.length := by
    obtain ⟨v,hv,rfl⟩ := hw
    exact hfl v hv
  have hroot := image_roots_eq f hTl (fun w hw => (hfl w hw).le) hfr
  have hs := splice_shape hW hTl (fun w hw => (hUl w hw).le) hroot.symm
  refine ⟨fun k hk => (splice_level_below hTl (fun w hw => (hUl w hw).le) hroot.symm hk).symm,
    ?_,?_,?_⟩
  · ext w
    constructor
    · rintro ⟨hw,hlen⟩
      rcases hw with hw | hw
      · exact hw
      · have hh := hUl w hw
        change w.length < l at hlen
        exact False.elim (not_lt_of_ge hh.le hlen)
    · intro hw
      exact ⟨Or.inl hw,hW w hw⟩
  · rintro ⟨w,hw,he⟩
    rcases hw with hw | hw
    · have hh := hW w hw
      omega
    · have hh := hUl w hw
      omega
  · ext w
    constructor
    · rintro ⟨v,hv,rfl⟩
      rcases hv with hv | ⟨u,hu,rfl⟩
      · exact ⟨v,Or.inl hv,hs.1 v hv⟩
      · exact ⟨u,Or.inr hu,hs.2 u hu _ ⟨u,hu,rfl⟩
          (hfr u hu).symm (hcomp u hu)⟩
    · rintro ⟨u,hu,rfl⟩
      rcases hu with hu | hu
      · exact ⟨u,Or.inl hu,(hs.1 u hu).symm⟩
      · exact ⟨f u,Or.inr ⟨u,hu,rfl⟩,
          (hs.2 u hu _ ⟨u,hu,rfl⟩ (hfr u hu).symm (hcomp u hu)).symm⟩


/-- The finite stem and its root level determine the whole lower
prefix tree. This is the literal decomposition in part (3). -/
theorem splice_full_conclusion {X₁ T : Set Word} {l : Nat}
    (f : Word → Word) (hno : ¬ ∃ w ∈ X₁, w.length = l)
    (hroot : level T l = level X₁ l)
    (hTl : ∀ w ∈ T, l ≤ w.length)
    (hfl : ∀ w ∈ T, l < (f w).length)
    (hfr : ∀ w ∈ T, (f w).take l = w.take l)
    (hcomp : ∀ w ∈ T, relativeShape T l w = relativeShape (f '' T) l (f w)) :
    let W := belowCut X₁ l
    let X := W ∪ f '' T
    (∀ k ≤ l, level X k = level X₁ k) ∧
    belowCut X l = W ∧
    (¬ ∃ w ∈ X, w.length = l) ∧
    (∀ k, Interesting X k ↔
      (k < l ∧ Interesting X₁ k) ∨ (l ≤ k ∧ Interesting (f '' T) k)) ∧
    shapeType X = shapeType (W ∪ T) := by
  dsimp
  let W := belowCut X₁ l
  let X := W ∪ f '' T
  let U := aboveCut X₁ l
  have hW : ∀ w ∈ W, w.length < l := fun _ h => h.2
  have hU : ∀ w ∈ U, l ≤ w.length := fun _ h => h.2
  have hpart : W ∪ U = X₁ := cut_partition X₁ l
  have hroot' : level T l = level U l := hroot.trans (level_aboveCut X₁ le_rfl).symm
  obtain ⟨hlevels,hshort,hn,hshape⟩ := splice_type_of_relative f hW hTl hfl hfr hcomp
  have hbelow (k : Nat) (hk : k ≤ l) : level (W ∪ T) k = level X₁ k := by
    rw [← hpart]
    exact splice_level_below hTl hU hroot' hk
  refine ⟨fun k hk => (hlevels k hk).trans (hbelow k hk),hshort,hn,?_,hshape⟩
  intro k
  by_cases hk : k < l
  · have hI : Interesting (W ∪ T) k ↔ Interesting X₁ k := by
      rw [← hpart]
      exact splice_interesting_below hTl hU hroot' hk
    have hI' := splice_interesting_below (W := W) hTl
      (fun w hw => by obtain ⟨v,hv,rfl⟩ := hw; exact (hfl v hv).le)
      (image_roots_eq f hTl (fun w hw => (hfl w hw).le) hfr).symm hk
    exact hI'.symm.trans (by simpa [hk,not_le_of_gt hk] using hI)
  · have hle : l ≤ k := by omega
    simpa [hk,hle] using splice_interesting_above (T := f '' T) hW hle

end CodedPoset

end PosetDiariesFatTrees
