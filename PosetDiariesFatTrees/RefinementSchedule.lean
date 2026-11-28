import PosetDiariesFatTrees.LeafRefinement

/-! Assemble the finite level refinements without requiring the
source-to-target height map to be strictly increasing. A source
level can be redundant; only removal of a leaf forces progress. -/
namespace PosetDiariesFatTrees.LevelRefinement

def cutRange {B : Set Word} (f : State B) (k : Nat) : Set Word :=
  Set.range (fun x : B => (f.map x).take k)

theorem cutRange_self {B : Set Word} (f : State B) :
    cutRange f f.height = Set.range f.map := by
  ext w
  constructor
  · rintro ⟨x,rfl⟩
    exact ⟨x,(List.take_of_length_le (f.length_eq x).le).symm⟩
  · rintro ⟨x,rfl⟩
    exact ⟨x,List.take_of_length_le (f.length_eq x).le⟩

theorem cutRange_eq_of_prefixes {B : Set Word} (f g : State B)
    (h : ∀ x, f.map x <+: g.map x) {k : Nat} (hk : k ≤ f.height) :
    cutRange f k = cutRange g k := by
  have he (x : B) : (f.map x).take k = (g.map x).take k := by
    have hp := List.prefix_iff_eq_take.mp (h x)
    rw [f.length_eq x] at hp
    rw [hp,List.take_take,Nat.min_eq_left hk]
  ext w
  constructor
  · rintro ⟨x,rfl⟩
    exact ⟨x,(he x).symm⟩
  · rintro ⟨x,rfl⟩
    exact ⟨x,he x⟩

theorem Path.event_at {B : Set Word} [Finite B] {f g : State B} (p : Path f g)
    {k : Nat} (h₁ : f.height ≤ k) (h₂ : k < g.height) :
    ∃ e : DiaryEvent, e.holds (cutRange g k) (cutRange g (k+1)) := by
  induction p with
  | nil f => omega
  | @cons f u g h p ih =>
    by_cases hk : k = f.height
    · subst k
      have he := h.next_height
      have hpre : ∀ x, f.map x <+: g.map x :=
        fun x => (h.prefixes x).trans (p.prefixes x)
      rw [← cutRange_eq_of_prefixes f g hpre le_rfl,cutRange_self,
        ← he,← cutRange_eq_of_prefixes u g p.prefixes le_rfl,cutRange_self]
      exact h.event
    · apply ih _ h₂
      have he := h.next_height
      omega

def HasLeaf (S : Set Word) (n : Nat) : Prop :=
  ∃ w ∈ S, w.length = n

/-- Source conditions used by the construction. All are elementary
properties of the doubled coding, not hypotheses about its refinement. -/
structure Source (s : Nat → Word) : Prop where
  lengths : StrictMono (fun i => (s i).length)
  compatible : PairwiseCompatible (Set.range s)
  antichain : PrefixAntichain (Set.range s)
  positive : 0 < (s 0).length
  related_leaf : ∀ n, ∀ w : level (Set.range s) n,
    w.val ∈ Set.range s → ∀ v : level (Set.range s) n,
      v ≠ w → related w.val v.val

abbrev Frame (S : Set Word) (n : Nat) :=
  {f : State (level S n) // Complete f}

theorem Frame.distance {S : Set Word} {n : Nat}
    (f : Frame S n) (hc : PairwiseCompatible S) (x y : level S n) :
    wordDelta (f.val.map x) (f.val.map y) = wordDelta x.val y.val :=
  (f.val.levelIso (compatible_level hc n) f.property).distance
    (fun _ h => h.2) (fun _ ⟨u,he⟩ => he ▸ f.val.length_eq u)
    (compatible_level hc n) (f.val.compatible_image (compatible_level hc n)) x y

structure Bridge (S : Set Word) (n : Nat)
    (f : Frame S n) (g : Frame S (n+1)) where
  start : State (level S (n+1))
  path : Path start g.val
  noLeaf_height : ¬ HasLeaf S n → start.height = f.val.height
  noLeaf_map : ¬ HasLeaf S n → ∀ x, start.map x = f.val.map (levelParent S n x)
  leaf_height : HasLeaf S n → start.height = f.val.height+1
  leaf_map : HasLeaf S n → ∀ x, start.map x = f.val.map (levelParent S n x) ++ [1]
  leaf_event : HasLeaf S n → leafEvent (Set.range f.val.map) (Set.range start.map)

theorem Bridge.height_le {S : Set Word} {n : Nat} {f : Frame S n} {g : Frame S (n+1)}
    (b : Bridge S n f g) : f.val.height ≤ g.val.height := by
  classical
  have h := b.path.height_le
  by_cases hn : HasLeaf S n
  · rw [b.leaf_height hn] at h
    omega
  · rwa [b.noLeaf_height hn] at h

theorem Bridge.height_lt {S : Set Word} {n : Nat} {f : Frame S n} {g : Frame S (n+1)}
    (b : Bridge S n f g) (h : HasLeaf S n) : f.val.height < g.val.height := by
  have he := b.path.height_le
  rw [b.leaf_height h] at he
  omega

theorem Bridge.parent_prefix {S : Set Word} {n : Nat} {f : Frame S n} {g : Frame S (n+1)}
    (b : Bridge S n f g) (x : level S (n+1)) :
    f.val.map (levelParent S n x) <+: g.val.map x := by
  classical
  apply List.IsPrefix.trans _ (b.path.prefixes x)
  by_cases hn : HasLeaf S n
  · rw [b.leaf_map hn x]
    exact List.prefix_append _ _
  · rw [b.noLeaf_map hn x]

theorem exists_bridge {s : Nat → Word} (hs : Source s) (n : Nat)
    (f : Frame (Set.range s) n) :
    ∃ g : Frame (Set.range s) (n+1), Nonempty (Bridge (Set.range s) n f g) := by
  classical
  let S := Set.range s
  have hl := f.val.length_eq
  have hlex (x y : level S n) (h : lexLT x.val y.val) : lexLT (f.val.map x) (f.val.map y) :=
    f.val.lex_strict f.property.1 h
  have hd := f.distance hs.compatible
  by_cases hn : HasLeaf S n
  · obtain ⟨w,hw,hwn⟩ := hn
    let v : level S n := ⟨w,⟨⟨w,hw,List.prefix_rfl⟩,hwn⟩⟩
    have huniq : ∀ u ∈ S, u.length = n → u = w := by
      obtain ⟨i,hi⟩ := hw
      rintro u ⟨j,rfl⟩ hu
      have he : (s j).length = (s i).length := by rw [hi,hu,hwn]
      rw [hs.lengths.injective he,hi]
    have hr (u : level S n) (hu : u ≠ v) : related (f.val.map v) (f.val.map u) :=
      ((f.val.levelIso (compatible_level hs.compatible n) f.property).related_iff v u).mp
        (hs.related_leaf n v hw u hu)
    obtain ⟨a,ha,hleaf,hamap⟩ := leaf_parentState_range hs.antichain n f.val.height
      f.val.map f.property.1 hl hlex hd v hw huniq hr
    obtain ⟨g,hp,hg⟩ := finite_refinement a
      (fun x y => x.property.2.trans y.property.2.symm) (compatible_level hs.compatible (n+1))
    refine ⟨⟨g,hg⟩,⟨a,hp,?_,?_,fun _ => ha,fun _ => hamap,fun _ => hleaf⟩⟩
    · intro h
      exact False.elim (h ⟨w,hw,hwn⟩)
    · intro h
      exact False.elim (h ⟨w,hw,hwn⟩)
  · let a := parentState S n f.val.height f.val.map hl hlex hd
    obtain ⟨g,hp,hg⟩ := finite_refinement a
      (fun x y => x.property.2.trans y.property.2.symm) (compatible_level hs.compatible (n+1))
    exact ⟨⟨g,hg⟩,⟨a,hp,fun _ => rfl,fun _ _ => rfl,
      fun h => False.elim (hn h),fun h => False.elim (hn h),fun h => False.elim (hn h)⟩⟩

noncomputable def zeroFrame (s : Nat → Word) : Frame (Set.range s) 0 :=
  ⟨{ height := 0
     map := fun _ => []
     length_eq := fun _ => rfl
     lex_weak := fun _ _ _ => Or.inl rfl
     bound := fun _ _ => by simp [wordDelta] },
   fun x y _ => Subtype.ext ((List.length_eq_zero_iff.mp x.property.2).trans
      (List.length_eq_zero_iff.mp y.property.2).symm),
   fun x y h => lexLT_ne h.1 ((List.length_eq_zero_iff.mp x.property.2).trans
      (List.length_eq_zero_iff.mp y.property.2).symm),
   fun x y h => lexLT_ne (wordPrec_lexLT h.1)
      ((List.length_eq_zero_iff.mp x.property.2).trans (List.length_eq_zero_iff.mp y.property.2).symm)⟩

noncomputable def frames {s : Nat → Word} (hs : Source s) :
    (n : Nat) → Frame (Set.range s) n
  | 0 => zeroFrame s
  | n+1 => Classical.choose (exists_bridge hs n (frames hs n))

noncomputable def bridges {s : Nat → Word} (hs : Source s) (n : Nat) :
    Bridge (Set.range s) n (frames hs n) (frames hs (n+1)) :=
  Classical.choice (Classical.choose_spec (exists_bridge hs n (frames hs n)))

noncomputable def height {s : Nat → Word} (hs : Source s) (n : Nat) : Nat :=
  (frames hs n).val.height

theorem height_zero {s : Nat → Word} (hs : Source s) : height hs 0 = 0 := rfl

theorem height_mono {s : Nat → Word} (hs : Source s) : Monotone (height hs) :=
  monotone_nat_of_le_succ (fun n => (bridges hs n).height_le)

theorem height_leaf_lt {s : Nat → Word} (hs : Source s) (i : Nat) :
    height hs (s i).length < height hs ((s i).length+1) :=
  (bridges hs (s i).length).height_lt ⟨s i,⟨i,rfl⟩,rfl⟩

theorem height_leaves_strict {s : Nat → Word} (hs : Source s) :
    StrictMono (fun i => height hs (s i).length) := by
  intro i j hij
  exact (height_leaf_lt hs i).trans_le (height_mono hs (Nat.succ_le_of_lt (hs.lengths hij)))

theorem height_unbounded {s : Nat → Word} (hs : Source s) (k : Nat) :
    ∃ n, k < height hs n := by
  have he : ∀ i, i ≤ height hs (s i).length := by
    intro i
    induction i with
    | zero => exact Nat.zero_le _
    | succ i ih =>
      exact Nat.succ_le_of_lt (ih.trans_lt (height_leaves_strict hs (Nat.lt_succ_self i)))
  exact ⟨(s (k+1)).length,lt_of_lt_of_le (Nat.lt_succ_self k) (he (k+1))⟩

theorem exists_height_interval {s : Nat → Word} (hs : Source s) (k : Nat) :
    ∃ n, height hs n ≤ k ∧ k < height hs (n+1) := by
  classical
  let p (n : Nat) := k < height hs n
  have hp : ∃ n, p n := height_unbounded hs k
  have hn : Nat.find hp ≠ 0 := by
    intro he
    have hh := Nat.find_spec hp
    change k < height hs (Nat.find hp) at hh
    rw [he,height_zero] at hh
    omega
  obtain ⟨n,hn'⟩ := Nat.exists_eq_succ_of_ne_zero hn
  refine ⟨n,?_,?_⟩
  · by_contra! h
    have hh := Nat.find_min' hp (show p n from h)
    omega
  · have hh := Nat.find_spec hp
    simpa only [p,hn'] using hh

end PosetDiariesFatTrees.LevelRefinement
