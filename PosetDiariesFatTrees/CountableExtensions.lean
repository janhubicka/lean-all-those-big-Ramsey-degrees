import PosetDiariesFatTrees.SandwichExtension

/-! A countable sequence of one-point extensions, starting with an
arbitrary embedded domain. The only extra condition on an infinite
old domain is finite control of its comparisons with the new point.
The same recursion gives the usual finite-base universality lemma. -/
namespace PosetDiariesFatTrees.OneType

variable {P Q : Type*} [PartialOrder P] [PartialOrder Q]

/-- One-point extension on a subset of an ambient partial order. -/
theorem extend_bounded_embedding {D : Set P} {q : P}
    (g : D ↪o Q) (hq : q ∉ D)
    (hQ : OnePointExtensionProperty Q)
    (F : Set D) (hF : F.Finite) (hb : HasBounds D F q) :
    ∃ g' : (insert q D : Set P) ↪o Q,
      ∀ x : D, g' ⟨x.val, Set.mem_insert_of_mem _ x.property⟩ = g x := by
  classical
  obtain ⟨y, hy, hc⟩ := realize_over_bounded_domain g hF hb hQ
  let f (x : (insert q D : Set P)) : Q :=
    if h : x.val ∈ D then g ⟨x.val,h⟩ else y
  have hold (x : D) : f ⟨x.val,Set.mem_insert_of_mem _ x.property⟩ = g x := by
    simp [f,x.property]
  have hnew (x : (insert q D : Set P)) (hx : x.val ∉ D) :
      x.val = q ∧ f x = y := by
    rcases Set.mem_insert_iff.mp x.property with h | h
    · exact ⟨h,by simp [f,hx]⟩
    · exact False.elim (hx h)
  have hle (a b : (insert q D : Set P)) :
      f a ≤ f b ↔ a ≤ b := by
    by_cases ha : a.val ∈ D <;> by_cases hb' : b.val ∈ D
    · change f a ≤ f b ↔ a.val ≤ b.val
      simpa [f,ha,hb'] using
        (g.le_iff_le (a := (⟨a.val,ha⟩ : D)) (b := ⟨b.val,hb'⟩))
    · obtain ⟨he,hf⟩ := hnew b hb'
      have hne : g (⟨a.val,ha⟩ : D) ≠ y := fun h => hy ⟨_,h⟩
      change f a ≤ f b ↔ a.val ≤ b.val
      rw [hf,he]
      have hfa : f a = g (⟨a.val,ha⟩ : D) := by simp [f,ha]
      rw [hfa]
      have hne' : a.val ≠ q := fun h => hq (h ▸ ha)
      exact ⟨fun h => ((hc ⟨a.val,ha⟩).1.mp (lt_of_le_of_ne h hne)).le,
        fun h => ((hc ⟨a.val,ha⟩).1.mpr (lt_of_le_of_ne h hne')).le⟩
    · obtain ⟨he,hf⟩ := hnew a ha
      have hne : y ≠ g (⟨b.val,hb'⟩ : D) := fun h => hy ⟨_,h.symm⟩
      change f a ≤ f b ↔ a.val ≤ b.val
      rw [hf,he]
      have hfb : f b = g (⟨b.val,hb'⟩ : D) := by simp [f,hb']
      rw [hfb]
      have hne' : q ≠ b.val := fun h => hq (h.symm ▸ hb')
      exact ⟨fun h => ((hc ⟨b.val,hb'⟩).2.mp (lt_of_le_of_ne h hne)).le,
        fun h => ((hc ⟨b.val,hb'⟩).2.mpr (lt_of_le_of_ne h hne')).le⟩
    · obtain ⟨he,hf⟩ := hnew a ha
      obtain ⟨he',hf'⟩ := hnew b hb'
      change f a ≤ f b ↔ a.val ≤ b.val
      rw [hf,hf',he,he']
      exact ⟨fun _ => le_rfl,fun _ => le_rfl⟩
  have hinj : Function.Injective f := by
    intro a b he
    apply le_antisymm
    · exact (hle a b).mp he.le
    · exact (hle b a).mp he.symm.le
  let g' : (insert q D : Set P) ↪o Q :=
    ⟨⟨f,hinj⟩,fun {a b} => hle a b⟩
  exact ⟨g',hold⟩

/-- A repeated entry in the enumeration leaves the old domain unchanged. -/
theorem extend_embedding_insert {D : Set P} (q : P)
    (g : D ↪o Q) (hQ : OnePointExtensionProperty Q)
    (hcontrol : q ∉ D → ∃ F : Set D, F.Finite ∧ HasBounds D F q) :
    ∃ g' : (insert q D : Set P) ↪o Q,
      ∀ x : D, g' ⟨x.val,Set.mem_insert_of_mem _ x.property⟩ = g x := by
  classical
  by_cases hq : q ∈ D
  · have hsub : (insert q D : Set P) ⊆ D := by
      intro x hx
      rcases Set.mem_insert_iff.mp hx with rfl | hx
      · exact hq
      · exact hx
    let g' : (insert q D : Set P) ↪o Q :=
      ⟨⟨fun x => g ⟨x.val,hsub x.property⟩,fun a b h =>
        Subtype.ext (congrArg (fun z : D => z.val) (g.injective h))⟩,
        fun {_ _} => g.le_iff_le⟩
    exact ⟨g',fun _ => rfl⟩
  · obtain ⟨F,hF,hb⟩ := hcontrol hq
    exact extend_bounded_embedding g hq hQ F hF hb

def extensionStage (D : Set P) (q : Nat → P) : Nat → Set P
  | 0 => D
  | n+1 => insert (q n) (extensionStage D q n)

theorem extensionStage_succ (D : Set P) (q : Nat → P) (n : Nat) :
    extensionStage D q n ⊆ extensionStage D q (n+1) :=
  fun _ h => Set.mem_insert_of_mem _ h

theorem extensionStage_mono (D : Set P) (q : Nat → P) :
    Monotone (extensionStage D q) :=
  monotone_nat_of_le_succ (extensionStage_succ D q)

theorem extensionStage_subset (D : Set P) (q : Nat → P) (n : Nat) :
    extensionStage D q n ⊆ D ∪ Set.range q := by
  induction n with
  | zero => exact fun _ h => Or.inl h
  | succ n ih =>
    intro x hx
    rcases Set.mem_insert_iff.mp hx with rfl | hx
    · exact Or.inr ⟨n,rfl⟩
    · exact ih hx

theorem mem_some_extensionStage {D : Set P} {q : Nat → P} {x : P}
    (hx : x ∈ D ∪ Set.range q) :
    ∃ n, x ∈ extensionStage D q n := by
  rcases hx with hx | ⟨n,rfl⟩
  · exact ⟨0,hx⟩
  · exact ⟨n+1,Set.mem_insert _ _⟩

/-- At every stage, the next new point is controlled by a finite
subset of the already embedded domain. -/
def StageControls (D : Set P) (q : Nat → P) : Prop :=
  ∀ n, q n ∉ extensionStage D q n →
    ∃ F : Set (extensionStage D q n), F.Finite ∧
      HasBounds (extensionStage D q n) F (q n)

noncomputable def extensionStep (D : Set P) (q : Nat → P)
    (hQ : OnePointExtensionProperty Q) (hcontrol : StageControls D q)
    (n : Nat) (g : (extensionStage D q n) ↪o Q) :
    (extensionStage D q (n+1)) ↪o Q :=
  Classical.choose (extend_embedding_insert (q n) g hQ (hcontrol n))

theorem extensionStep_agrees (D : Set P) (q : Nat → P)
    (hQ : OnePointExtensionProperty Q) (hcontrol : StageControls D q)
    (n : Nat) (g : (extensionStage D q n) ↪o Q)
    (x : extensionStage D q n) :
    extensionStep D q hQ hcontrol n g
      ⟨x.val,extensionStage_succ D q n x.property⟩ = g x :=
  Classical.choose_spec (extend_embedding_insert (q n) g hQ (hcontrol n)) x

noncomputable def extensionSequence (D : Set P) (q : Nat → P)
    (hQ : OnePointExtensionProperty Q) (hcontrol : StageControls D q)
    (g : D ↪o Q) : (n : Nat) → (extensionStage D q n) ↪o Q
  | 0 => g
  | n+1 => extensionStep D q hQ hcontrol n
      (extensionSequence D q hQ hcontrol g n)

theorem extensionSequence_agrees (D : Set P) (q : Nat → P)
    (hQ : OnePointExtensionProperty Q) (hcontrol : StageControls D q)
    (g : D ↪o Q) {n m : Nat} (hnm : n ≤ m) (x : extensionStage D q n) :
    extensionSequence D q hQ hcontrol g m
      ⟨x.val,extensionStage_mono D q hnm x.property⟩ =
      extensionSequence D q hQ hcontrol g n x := by
  induction m, hnm using Nat.le_induction with
  | base => rfl
  | succ m hnm ih =>
    let z : extensionStage D q m := ⟨x.val,extensionStage_mono D q hnm x.property⟩
    have he := extensionStep_agrees D q hQ hcontrol m
      (extensionSequence D q hQ hcontrol g m) z
    exact he.trans ih

/-- Countable extension from an arbitrary old domain, with finite
controls at every new point. The resulting order embedding agrees
with the old one on its entire domain. -/
theorem extend_over_sequence {D : Set P} (q : Nat → P)
    (hQ : OnePointExtensionProperty Q) (hcontrol : StageControls D q)
    (g : D ↪o Q) :
    ∃ G : (D ∪ Set.range q : Set P) ↪o Q,
      ∀ x : D, G ⟨x.val,Or.inl x.property⟩ = g x := by
  classical
  let n (x : (D ∪ Set.range q : Set P)) := Classical.choose (mem_some_extensionStage x.property)
  have hn (x : (D ∪ Set.range q : Set P)) : x.val ∈ extensionStage D q (n x) :=
    Classical.choose_spec (mem_some_extensionStage x.property)
  let f (x : (D ∪ Set.range q : Set P)) : Q :=
    extensionSequence D q hQ hcontrol g (n x) ⟨x.val,hn x⟩
  have hstable (x : (D ∪ Set.range q : Set P)) (i : Nat)
      (hi : x.val ∈ extensionStage D q i) :
      f x = extensionSequence D q hQ hcontrol g i ⟨x.val,hi⟩ := by
    let j := max (n x) i
    have h₁ := extensionSequence_agrees D q hQ hcontrol g
      (le_max_left (n x) i) (⟨x.val,hn x⟩ : extensionStage D q (n x))
    have h₂ := extensionSequence_agrees D q hQ hcontrol g
      (le_max_right (n x) i) (⟨x.val,hi⟩ : extensionStage D q i)
    exact h₁.symm.trans h₂
  have hle (x y : (D ∪ Set.range q : Set P)) : f x ≤ f y ↔ x ≤ y := by
    let j := max (n x) (n y)
    have hx : x.val ∈ extensionStage D q j :=
      extensionStage_mono D q (le_max_left _ _) (hn x)
    have hy : y.val ∈ extensionStage D q j :=
      extensionStage_mono D q (le_max_right _ _) (hn y)
    rw [hstable x j hx,hstable y j hy]
    exact (extensionSequence D q hQ hcontrol g j).le_iff_le
  have hinj : Function.Injective f := by
    intro x y he
    exact le_antisymm ((hle x y).mp he.le) ((hle y x).mp he.symm.le)
  let G : (D ∪ Set.range q : Set P) ↪o Q :=
    ⟨⟨f,hinj⟩,fun {x y} => hle x y⟩
  refine ⟨G,?_⟩
  intro x
  exact hstable ⟨x.val,Or.inl x.property⟩ 0 x.property

theorem extensionStage_finite {D : Set P} (hD : D.Finite) (q : Nat → P) (n : Nat) :
    (extensionStage D q n).Finite := by
  induction n with
  | zero => exact hD
  | succ n ih => exact ih.insert _

theorem finite_stageControls {D : Set P} (hD : D.Finite) (q : Nat → P) :
    StageControls D q := by
  intro n _
  letI : Finite (extensionStage D q n) := (extensionStage_finite hD q n).to_subtype
  refine ⟨Set.univ,Set.toFinite _,?_⟩
  intro z hz
  exact False.elim (hz (Set.mem_univ z))

/-- Every countable enumeration extends a finite embedded poset.
No saturation assumption beyond the one-point extension property
is used. -/
theorem extend_finite_over_sequence {D : Set P} (hD : D.Finite)
    (q : Nat → P) (hQ : OnePointExtensionProperty Q) (g : D ↪o Q) :
    ∃ G : (D ∪ Set.range q : Set P) ↪o Q,
      ∀ x : D, G ⟨x.val,Or.inl x.property⟩ = g x :=
  extend_over_sequence q hQ (finite_stageControls hD q) g

end PosetDiariesFatTrees.OneType
