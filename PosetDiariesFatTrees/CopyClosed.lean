import PosetDiariesFatTrees.CopyFinitization
import PosetDiariesFatTrees.CopyPoset
import PosetDiariesFatTrees.CompressionTransport

/-! Closedness is not automatic for recorded prefix trees. The
uniform finite witnesses supplied by type-completeness prevent
unrealised branches from surviving in a limit of approximations. -/
namespace PosetDiariesFatTrees
namespace CopySpace

theorem firstLeaves_iff {y : Nat → Word}
    (hy : StrictMono (fun i => (y i).length)) {n : Nat} (hn : n ≠ 0)
    (w : Word) :
    w ∈ firstLeaves y n ↔ w ∈ Set.range y ∧ w.length < leafCut y n := by
  cases n with
  | zero => exact False.elim (hn rfl)
  | succ n =>
    rw [leafCut_succ]
    constructor
    · rintro ⟨i,hi,rfl⟩
      exact ⟨⟨i,rfl⟩,Nat.lt_succ_of_le (hy.monotone (by omega : i ≤ n))⟩
    · rintro ⟨⟨i,rfl⟩,hi⟩
      refine ⟨i,?_,rfl⟩
      by_contra h
      have hh := hy (show n < i by omega)
      change (y n).length < (y i).length at hh
      omega

theorem level_eq_of_approx {y z : Nat → Word} {n c : Nat} (hn : n ≠ 0)
    (h : leafApprox y n = leafApprox z n)
    (hc : leafCut y n = leafCut z n) (hcut : c ≤ leafCut y n) :
    level (Set.range y) c = level (Set.range z) c := by
  have hp := congrArg Prod.snd h
  rw [leafApprox_snd _ hn,leafApprox_snd _ hn] at hp
  ext w
  constructor
  · rintro ⟨hw,he⟩
    have hmem : w ∈ {v | v ∈ prefixClosure (Set.range y) ∧
        v.length ≤ leafCut y n} := ⟨hw,by rw [he]; exact hcut⟩
    rw [hp] at hmem
    exact ⟨hmem.1,he⟩
  · rintro ⟨hw,he⟩
    have hmem : w ∈ {v | v ∈ prefixClosure (Set.range z) ∧
        v.length ≤ leafCut z n} := ⟨hw,by rw [he,← hc]; exact hcut⟩
    rw [← hp] at hmem
    exact ⟨hmem.1,he⟩

theorem interesting_eq_of_approx {y z : Nat → Word}
    (hy : StrictMono (fun i => (y i).length))
    (hz : StrictMono (fun i => (z i).length))
    {n j : Nat} (hn : n ≠ 0) (h : leafApprox y n = leafApprox z n)
    (hc : leafCut y n = leafCut z n) (hj : j < leafCut y n) :
    Interesting (Set.range y) j ↔ Interesting (Set.range z) j := by
  have h₁ := level_eq_of_approx hn h hc hj.le
  have h₂ := level_eq_of_approx hn h hc (Nat.succ_le_of_lt hj)
  have hfirst := congrArg Prod.fst h
  rw [leafApprox_fst,leafApprox_fst] at hfirst
  have hleaf :
      (∃ w ∈ Set.range y, w.length = j) ↔
        ∃ w ∈ Set.range z, w.length = j := by
    constructor
    · rintro ⟨w,hw,he⟩
      have hm := (firstLeaves_iff hy hn w).mpr ⟨hw,by omega⟩
      rw [hfirst] at hm
      exact ⟨w,((firstLeaves_iff hz hn w).mp hm).1,he⟩
    · rintro ⟨w,hw,he⟩
      have hm := (firstLeaves_iff hz hn w).mpr ⟨hw,by omega⟩
      rw [← hfirst] at hm
      exact ⟨w,((firstLeaves_iff hy hn w).mp hm).1,he⟩
  unfold Interesting
  rw [h₁,h₂,hleaf]

theorem shape_eq_of_approx {y z : Nat → Word}
    (hy : StrictMono (fun i => (y i).length))
    (hz : StrictMono (fun i => (z i).length))
    {n : Nat} (hn : n ≠ 0) (h : leafApprox y n = leafApprox z n)
    (hc : leafCut y n = leafCut z n)
    (w : Word) (hw : w.length ≤ leafCut y n) :
    shape (Set.range y) w = shape (Set.range z) w := by
  unfold shape
  rw [relativeShape_retained,relativeShape_retained]
  have he : retained (Set.range y) 0 w.length =
      retained (Set.range z) 0 w.length := by
    apply sorted_eq_of_members (retained_pairwise _ _ _) (retained_pairwise _ _ _)
    intro j
    rw [mem_retained,mem_retained]
    constructor
    · rintro ⟨hj,hkeep⟩
      exact ⟨hj,hkeep.imp id ((interesting_eq_of_approx hy hz hn h hc
        (lt_of_lt_of_le hj hw)).mp)⟩
    · rintro ⟨hj,hkeep⟩
      exact ⟨hj,hkeep.imp id ((interesting_eq_of_approx hy hz hn h hc
        (lt_of_lt_of_le hj hw)).mpr)⟩
  rw [he]

open RamseySpace

variable {s : Nat → Word} (X₀ : Copy s)

/-- The precise premises supplied by hereditary type-completeness
and preservation of the coded order. No assumptions about A.3 or
A.4 enter this closedness proof. -/
theorem closed_of_completeCuts
    (hprec : ∀ X : Copy s, PreservesLeafPrec s X.val)
    (hcomplete : ∀ (X : Copy s) (n : Nat), n ≠ 0 →
      CompleteCut X.val n (leafCut X.val n)) :
    (Sys X₀).IsMetricallyClosed := by
  classical
  intro c hc
  let Y (n : Nat) : Copy s := Classical.choose (hc n)
  have hY (n m : Nat) (hm : m ≤ n) : (Sys X₀).approx m (Y n) = c m :=
    Classical.choose_spec (hc n) m hm
  have hcoh (n m k : Nat) (hn : k ≤ n) (hm : k ≤ m) :
      leafApprox (Y n).val k = leafApprox (Y m).val k :=
    congrArg (fun a : Approx s k => a.val) ((hY n k hn).trans (hY m k hm).symm)
  let y (i : Nat) : Word := (Y (i+1)).val i
  have hyval (i n : Nat) (hi : i < n) : y i = (Y n).val i :=
    leafApprox_eq_values (Y (i+1)).property.1 (Y n).property.1
      (hcoh (i+1) n (i+1) le_rfl (by omega)) i (Nat.lt_succ_self _)
  have hy : StrictMono (fun i => (y i).length) := by
    intro i j hij
    change (y i).length < (y j).length
    rw [hyval i (j+1) (by omega),hyval j (j+1) (by omega)]
    exact (Y (j+1)).property.1 hij
  have hsub : Set.range y ⊆ Set.range s := by
    rintro w ⟨i,rfl⟩
    exact (Y (i+1)).property.2.1 ⟨i,rfl⟩
  have hcut (n m : Nat) (hm : n ≤ m) :
      leafCut y n = leafCut (Y m).val n := by
    cases n with
    | zero => simp [leafCut]
    | succ n =>
      rw [leafCut_succ,leafCut_succ,hyval n m (by omega)]
  have happrox (n : Nat) : leafApprox y n = leafApprox (Y n).val n := by
    by_cases hn : n = 0
    · subst n
      simp [leafApprox]
    · apply Prod.ext
      · rw [leafApprox_fst,leafApprox_fst]
        exact firstLeaves_eq_of_values (fun i hi => hyval i n hi)
      · rw [leafApprox_snd _ hn,leafApprox_snd _ hn]
        ext w
        constructor
        · rintro ⟨⟨v,⟨j,rfl⟩,hp⟩,hw⟩
          let m := max n (j+1)
          have hnm : n ≤ m := le_max_left _ _
          have hjm : j < m := lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_right _ _)
          have hp' : w <+: (Y m).val j := by rwa [← hyval j m hjm]
          have hmem : w ∈ {v | v ∈ prefixClosure (Set.range (Y m).val) ∧
              v.length ≤ leafCut (Y m).val n} :=
            ⟨⟨(Y m).val j,⟨j,rfl⟩,hp'⟩,hcut n m hnm ▸ hw⟩
          have he := congrArg Prod.snd (hcoh m n n hnm le_rfl)
          rw [leafApprox_snd _ hn,leafApprox_snd _ hn] at he
          rw [he] at hmem
          exact hmem
        · intro hw
          obtain ⟨k,hk,hk'⟩ := finite_leaf_witnesses s n
          have he := congrArg Prod.snd (hcoh n k n le_rfl hk)
          rw [leafApprox_snd _ hn,leafApprox_snd _ hn] at he
          rw [he,hk' (Y k).val (leafCut (Y k).val n) (hprec (Y k))
            (hcomplete (Y k) n hn)] at hw
          obtain ⟨hwl,j,hjk,hp⟩ := hw
          exact ⟨⟨y j,⟨j,rfl⟩,by rwa [hyval j k hjk]⟩,
            (hcut n k hk).symm ▸ hwl⟩
  have hshape (i : Nat) : shape (Set.range y) (y i) = s i := by
    have he := shape_eq_of_approx hy (Y (i+1)).property.1 (by omega)
      (happrox (i+1)) (hcut (i+1) (i+1) le_rfl) (y i)
      (by rw [leafCut_succ]; omega)
    rw [he,hyval i (i+1) (Nat.lt_succ_self _)]
    exact (Y (i+1)).property.2.2 i
  let X : Copy s := ⟨y,hy,hsub,hshape⟩
  refine ⟨X,?_⟩
  intro n
  exact (Subtype.ext (happrox n)).trans (hY n n le_rfl)

/-- Closedness from the hypotheses on the base diary alone.
The corresponding statements on all its copies are derived. -/
theorem closed_of_baseCuts
    (hs : StrictMono (fun i => (s i).length))
    (hc : PairwiseCompatible (Set.range s))
    (hbase : ∀ n, n ≠ 0 → CompleteCut s n (leafCut s n)) :
    (Sys X₀).IsMetricallyClosed :=
  closed_of_completeCuts X₀ (copy_preservesPrec hc) (completeCut_copy hs hc hbase)

section
open scoped PosetDiariesFatTrees.CodedOrder

/-- Closedness using the actual cardinality definition of a
type-complete base. All per-copy conditions are derived. -/
theorem closed_of_typeCompleteBase
    (hs : StrictMono (fun i => (s i).length))
    (hc : PairwiseCompatible (Set.range s))
    (hP : OneType.OnePointExtensionProperty (Set.range s))
    (hbase : ∀ n, CodedPoset.TypeComplete (Set.range s) (leafCut s n)) :
    (Sys X₀).IsMetricallyClosed :=
  closed_of_baseCuts X₀ hs hc
    (fun n _ => CodedPoset.completeCut_of_typeComplete hs hP n (hbase n))

end
end CopySpace
end PosetDiariesFatTrees
