import PosetDiariesFatTrees.DiaryEvents
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Finset.Lattice.Fold

/-! Finite witnesses of the comparison types at a type-complete cut.
This is the precise finite-determination lemma used for rooted A4 and
for the approximation topology. It needs no amalgamation property.
The uniqueness of the prefix representing a type is an explicit
hypothesis, to be discharged by hereditary type-completeness. -/
namespace PosetDiariesFatTrees

/-- A sequence with finitely many values has a bounded interval witnessing
all values realised in a given tail. -/
theorem finite_tail_witnesses {α : Type*} [Finite α] (f : Nat → α) (n : Nat) :
    ∃ k : Nat, n ≤ k ∧ ∀ j : Nat, n ≤ j →
      ∃ i : Nat, n ≤ i ∧ i < k ∧ f i = f j := by
  classical
  let B : Set α := {t | ∃ i : Nat, n ≤ i ∧ f i = t}
  letI : Fintype B := Fintype.ofFinite B
  let witness (t : B) : Nat := Classical.choose t.property
  have hs (t : B) : n ≤ witness t ∧ f (witness t) = t.val :=
    Classical.choose_spec t.property
  let k := max n ((Finset.univ : Finset B).sup (fun t => witness t + 1))
  refine ⟨k,le_max_left _ _,?_⟩
  intro j hj
  let t : B := ⟨f j,⟨j,hj,rfl⟩⟩
  have hb : witness t + 1 ≤ k :=
    (Finset.le_sup (s := (Finset.univ : Finset B))
      (f := fun v => witness v+1) (Finset.mem_univ t)).trans (le_max_right _ _)
  exact ⟨witness t,(hs t).1,by omega,(hs t).2⟩

/-- Comparisons with the first n leaves, without any choice of names for
the one-point types. The two bits encode the strict lower and upper sets. -/
noncomputable def leafSignature (e : Nat → Word) (n : Nat) (w : Word) :
    Fin n → Bool × Bool := by
  classical
  exact fun i => (decide (wordPrec (e i.val) w), decide (wordPrec w (e i.val)))

def PreservesLeafPrec (s y : Nat → Word) : Prop :=
  ∀ i j : Nat, wordPrec (s i) (s j) ↔ wordPrec (y i) (y j)

theorem leafSignature_transport {s y : Nat → Word} (h : PreservesLeafPrec s y)
    (n j : Nat) : leafSignature s n (s j) = leafSignature y n (y j) := by
  classical
  funext i
  simp only [leafSignature, h i.val j, h j i.val]

theorem leafSignature_take (e : Nat → Word) {n c : Nat} (w : Word)
    (hshort : ∀ i < n, (e i).length ≤ c) (hc : c ≤ w.length) :
    leafSignature e n (w.take c) = leafSignature e n w := by
  classical
  funext i
  have h₁ := wordPrec_take_right (u := e i.val) (v := w) (hshort _ i.isLt) hc
  have h₂ := wordPrec_take_left (u := w) (v := e i.val) hc (hshort _ i.isLt)
  simp only [leafSignature, ← h₁, ← h₂]

/-- The actual prefix level of an enumerated leaf set. -/
def CutPrefixes (y : Nat → Word) (c : Nat) :=
  {p : Word // p ∈ level (Set.range y) c}

/-- This is the uniqueness part of type-completeness in the manuscript.
We state the other two elementary cut conditions explicitly. -/
def CompleteCut (y : Nat → Word) (n c : Nat) : Prop :=
  (∀ i < n, (y i).length < c) ∧
  (∀ i : Nat, n ≤ i → c ≤ (y i).length) ∧
  Function.Injective (fun p : CutPrefixes y c => leafSignature y n p.val)

theorem prefix_of_type {y : Nat → Word} {n c i j : Nat}
    (hc : CompleteCut y n c) (hi : n ≤ i) (hj : n ≤ j)
    (ht : leafSignature y n (y i) = leafSignature y n (y j)) :
    (y i).take c = (y j).take c := by
  have hci := hc.2.1 i hi
  have hcj := hc.2.1 j hj
  let p : CutPrefixes y c :=
    ⟨(y i).take c, ⟨⟨y i,⟨i,rfl⟩,List.take_prefix _ _⟩,by simp [hci]⟩⟩
  let q : CutPrefixes y c :=
    ⟨(y j).take c, ⟨⟨y j,⟨j,rfl⟩,List.take_prefix _ _⟩,by simp [hcj]⟩⟩
  have hshort (k : Nat) (hk : k < n) : (y k).length ≤ c := (hc.1 k hk).le
  have hp := leafSignature_take y (y i) hshort hci
  have hq := leafSignature_take y (y j) hshort hcj
  have he : leafSignature y n p.val = leafSignature y n q.val :=
    hp.trans (ht.trans hq.symm)
  exact congrArg Subtype.val (hc.2.2 he)

/-- The prefix tree through a cut is determined by the first k leaves.
The statement is literal set equality, not just equality of the number
of vertices at the cut. -/
theorem finite_leaf_witnesses (s : Nat → Word) (n : Nat) :
    ∃ k : Nat, n ≤ k ∧ ∀ (y : Nat → Word) (c : Nat),
      PreservesLeafPrec s y → CompleteCut y n c →
      {w : Word | w ∈ prefixClosure (Set.range y) ∧ w.length ≤ c} =
      {w : Word | w.length ≤ c ∧ ∃ i < k, w <+: y i} := by
  classical
  obtain ⟨k,hk,hw⟩ := finite_tail_witnesses (fun i => leafSignature s n (s i)) n
  refine ⟨k,hk,?_⟩
  intro y c hsy hc
  ext w
  constructor
  · rintro ⟨⟨v,⟨j,rfl⟩,hp⟩,hwl⟩
    refine ⟨hwl,?_⟩
    by_cases hj : j < n
    · exact ⟨j,lt_of_lt_of_le hj hk,hp⟩
    · have hjn : n ≤ j := by omega
      obtain ⟨i,hi,hik,he⟩ := hw j hjn
      have hsig : leafSignature y n (y i) = leafSignature y n (y j) := by
        rw [← leafSignature_transport hsy n i, ← leafSignature_transport hsy n j]
        exact he
      have hpre := prefix_of_type hc hi hjn hsig
      have hlen : ((y j).take c).length = c := by simp [hc.2.1 j hjn]
      have hwp : w <+: (y j).take c :=
        List.prefix_of_prefix_length_le hp (List.take_prefix _ _) (by omega)
      rw [← hpre] at hwp
      exact ⟨i,hik,hwp.trans (List.take_prefix _ _)⟩
  · rintro ⟨hw,⟨i,hi,hp⟩⟩
    exact ⟨⟨y i,⟨i,rfl⟩,hp⟩,hw⟩

def leafCut (y : Nat → Word) (n : Nat) : Nat :=
  if n = 0 then 0 else (y (n-1)).length+1

def leafApprox (y : Nat → Word) (n : Nat) : Set Word × Set Word :=
  if n = 0 then (∅,∅) else
    ({w | ∃ i < n, y i = w},
     {w | w ∈ prefixClosure (Set.range y) ∧ w.length ≤ leafCut y n})

/-- Uniform finite determination for the actual pair of leaf set and
truncated prefix tree. The number k depends only on the source. -/
theorem leafApprox_finiteDetermination (s : Nat → Word) (n : Nat) :
    ∃ k : Nat, n ≤ k ∧ ∀ y z : Nat → Word,
      PreservesLeafPrec s y → PreservesLeafPrec s z →
      CompleteCut y n (leafCut y n) → CompleteCut z n (leafCut z n) →
      (∀ i < k, y i = z i) → leafApprox y n = leafApprox z n := by
  obtain ⟨k,hk,hw⟩ := finite_leaf_witnesses s n
  refine ⟨k,hk,?_⟩
  intro y z hsy hsz hy hz hsame
  by_cases hn : n = 0
  · simp [leafApprox,hn]
  · have hcut : leafCut y n = leafCut z n := by
      simp only [leafCut,if_neg hn]
      rw [hsame (n-1) (by omega)]
    simp only [leafApprox,if_neg hn]
    apply Prod.ext
    · ext w
      constructor
      · rintro ⟨i,hi,rfl⟩
        exact ⟨i,hi,(hsame i (by omega)).symm⟩
      · rintro ⟨i,hi,rfl⟩
        exact ⟨i,hi,hsame i (by omega)⟩
    · rw [hw y _ hsy hy, hw z _ hsz hz]
      ext w
      constructor
      · rintro ⟨hwl,i,hi,hp⟩
        exact ⟨hcut ▸ hwl,i,hi,hsame i hi ▸ hp⟩
      · rintro ⟨hwl,i,hi,hp⟩
        exact ⟨hcut.symm ▸ hwl,i,hi,(hsame i hi).symm ▸ hp⟩

end PosetDiariesFatTrees
