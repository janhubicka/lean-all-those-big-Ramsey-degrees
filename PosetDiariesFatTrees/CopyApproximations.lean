import PosetDiariesFatTrees.Shapes
import PosetDiariesFatTrees.FiniteLeafWitnesses
import PosetDiariesFatTrees.PrefixSynchronisation
import PosetDiariesFatTrees.Upstream

/-! The concrete approximation system of the manuscript. A point
is represented by the unique length-increasing enumeration of its
leaves. Its approximations are literally the two sets (leaves,
truncated prefix tree), not a coarser leaf-only approximation. -/
namespace PosetDiariesFatTrees
namespace CopySpace

def Copy (s : Nat → Word) :=
  {y : Nat → Word // StrictMono (fun i => (y i).length) ∧
    Set.range y ⊆ Set.range s ∧ ∀ i, shape (Set.range y) (y i) = s i}

def firstLeaves (y : Nat → Word) (n : Nat) : Set Word :=
  {w | ∃ i < n, y i = w}

theorem firstLeaves_range (y : Nat → Word) (n : Nat) :
    firstLeaves y n = Set.range (fun i : Fin n => y i.val) := by
  ext w
  constructor
  · rintro ⟨i,hi,rfl⟩
    exact ⟨⟨i,hi⟩,rfl⟩
  · rintro ⟨i,rfl⟩
    exact ⟨i.val,i.isLt,rfl⟩

theorem firstLeaves_finite (y : Nat → Word) (n : Nat) :
    (firstLeaves y n).Finite := by
  rw [firstLeaves_range]
  exact Set.finite_range _

theorem firstLeaves_ncard {y : Nat → Word}
    (hy : StrictMono (fun i => (y i).length)) (n : Nat) :
    (firstLeaves y n).ncard = n := by
  rw [firstLeaves_range,Set.ncard_range_of_injective, Nat.card_fin]
  intro i j h
  apply Fin.ext
  exact hy.injective (congrArg List.length h)

theorem leafApprox_fst (y : Nat → Word) (n : Nat) :
    (leafApprox y n).1 = firstLeaves y n := by
  by_cases h : n = 0
  · subst n
    simp [leafApprox,firstLeaves]
  · simp [leafApprox,h,firstLeaves]

theorem leafApprox_snd (y : Nat → Word) {n : Nat} (hn : n ≠ 0) :
    (leafApprox y n).2 =
      {w | w ∈ prefixClosure (Set.range y) ∧ w.length ≤ leafCut y n} := by
  simp [leafApprox,hn]

theorem leafCut_succ (y : Nat → Word) (n : Nat) :
    leafCut y (n+1) = (y n).length+1 := by
  simp [leafCut]

theorem firstLeaves_eq_values {y z : Nat → Word}
    (hy : StrictMono (fun i => (y i).length))
    (hz : StrictMono (fun i => (z i).length)) :
    ∀ n, firstLeaves y n = firstLeaves z n → ∀ i < n, y i = z i := by
  intro n
  induction n with
  | zero => intro _ i hi; omega
  | succ n ih =>
    intro h i hi
    have hyz : y n ∈ firstLeaves z (n+1) := by
      rw [← h]
      exact ⟨n,Nat.lt_succ_self _,rfl⟩
    have hzy : z n ∈ firstLeaves y (n+1) := by
      rw [h]
      exact ⟨n,Nat.lt_succ_self _,rfl⟩
    obtain ⟨j,hj,he⟩ := hyz
    obtain ⟨k,hk,he'⟩ := hzy
    have h1 := hz.monotone (show j ≤ n by omega)
    have h2 := hy.monotone (show k ≤ n by omega)
    change (z j).length ≤ (z n).length at h1
    change (y k).length ≤ (y n).length at h2
    rw [he] at h1
    rw [he'] at h2
    have hjn : j = n := hz.injective (by
      change (z j).length = (z n).length
      rw [he]
      omega)
    have hend : y n = z n := by
      rw [hjn] at he
      exact he.symm
    have hinit : firstLeaves y n = firstLeaves z n := by
      ext w
      constructor
      · rintro ⟨t,ht,rfl⟩
        have hm : y t ∈ firstLeaves z (n+1) := by
          rw [← h]
          exact ⟨t,by omega,rfl⟩
        obtain ⟨r,hr,her⟩ := hm
        refine ⟨r,?_,her⟩
        by_contra hn
        have hrn : r = n := by omega
        rw [hrn,← hend] at her
        have hbad := hy.injective (congrArg List.length her)
        omega
      · rintro ⟨t,ht,rfl⟩
        have hm : z t ∈ firstLeaves y (n+1) := by
          rw [h]
          exact ⟨t,by omega,rfl⟩
        obtain ⟨r,hr,her⟩ := hm
        refine ⟨r,?_,her⟩
        by_contra hn
        have hrn : r = n := by omega
        rw [hrn,hend] at her
        have hbad := hz.injective (congrArg List.length her)
        omega
    by_cases hi' : i = n
    · rwa [hi']
    · exact ih hinit i (by omega)

theorem firstLeaves_eq_of_values {y z : Nat → Word} {n : Nat}
    (h : ∀ i < n, y i = z i) : firstLeaves y n = firstLeaves z n := by
  ext w
  constructor
  · rintro ⟨i,hi,rfl⟩
    exact ⟨i,hi,(h i hi).symm⟩
  · rintro ⟨i,hi,rfl⟩
    exact ⟨i,hi,h i hi⟩

theorem leafCut_mono {y : Nat → Word}
    (hy : StrictMono (fun i => (y i).length)) :
    Monotone (leafCut y) := by
  intro n m h
  cases n with
  | zero => simp [leafCut]
  | succ n =>
    cases m with
    | zero => omega
    | succ m =>
      rw [leafCut_succ,leafCut_succ]
      exact Nat.succ_le_succ (hy.monotone (by omega : n ≤ m))

theorem leafApprox_eq_values {y z : Nat → Word}
    (hy : StrictMono (fun i => (y i).length))
    (hz : StrictMono (fun i => (z i).length))
    {n : Nat} (h : leafApprox y n = leafApprox z n) :
    ∀ i < n, y i = z i := by
  apply firstLeaves_eq_values hy hz n
  simpa only [leafApprox_fst] using congrArg Prod.fst h

theorem leafApprox_coherent {y z : Nat → Word}
    (hy : StrictMono (fun i => (y i).length))
    (hz : StrictMono (fun i => (z i).length))
    {n m : Nat} (h : leafApprox y n = leafApprox z n) (hm : m ≤ n) :
    leafApprox y m = leafApprox z m := by
  have hvalues := leafApprox_eq_values hy hz h
  cases m with
  | zero => simp [leafApprox]
  | succ m =>
    have hn : n ≠ 0 := by omega
    have hm' : m+1 ≠ 0 := by omega
    have hc : leafCut y (m+1) = leafCut z (m+1) := by
      rw [leafCut_succ,leafCut_succ,hvalues m (by omega)]
    apply Prod.ext
    · rw [leafApprox_fst,leafApprox_fst]
      exact firstLeaves_eq_of_values (fun i hi => hvalues i (by omega))
    · rw [leafApprox_snd _ hm',leafApprox_snd _ hm']
      have hp := congrArg Prod.snd h
      rw [leafApprox_snd _ hn,leafApprox_snd _ hn] at hp
      ext w
      constructor
      · rintro ⟨hw,hwl⟩
        have hmem : w ∈ {w | w ∈ prefixClosure (Set.range y) ∧
            w.length ≤ leafCut y n} :=
          ⟨hw,hwl.trans (leafCut_mono hy hm)⟩
        rw [hp] at hmem
        exact ⟨hmem.1,hc ▸ hwl⟩
      · rintro ⟨hw,hwl⟩
        have hmem : w ∈ {w | w ∈ prefixClosure (Set.range z) ∧
            w.length ≤ leafCut z n} :=
          ⟨hw,hwl.trans (leafCut_mono hz hm)⟩
        rw [← hp] at hmem
        exact ⟨hmem.1,hc.symm ▸ hwl⟩

def Approx (s : Nat → Word) (n : Nat) :=
  {a : Set Word × Set Word // ∃ X : Copy s, leafApprox X.val n = a}

def approx {s : Nat → Word} (n : Nat) (X : Copy s) : Approx s n :=
  ⟨leafApprox X.val n,⟨X,rfl⟩⟩

def reduction {s : Nat → Word} (X Y : Copy s) : Prop :=
  Set.range X.val ⊆ Set.range Y.val

/-- A.1 for the recorded leaves and actual truncated prefix tree. The
zero approximation is empty, including its second component. -/
def approximationSystem {s : Nat → Word} (X₀ : Copy s) :
    RamseySpace.ApproximationSystem where
  Point := Copy s
  Approx := Approx s
  le := reduction
  le_refl := fun _ _ h => h
  le_trans := fun h h' _ hw => h' (h hw)
  approx := approx
  approx_surjective := by
    intro n a
    obtain ⟨X,hX⟩ := a.property
    exact ⟨X,Subtype.ext hX⟩
  empty := approx 0 X₀
  approx_zero := by
    intro X
    apply Subtype.ext
    simp [approx,leafApprox]
  separated := by
    intro X Y h
    apply Subtype.ext
    funext i
    have he : leafApprox X.val (i+1) = leafApprox Y.val (i+1) :=
      congrArg (fun a : Approx s (i+1) => a.val) (h (i+1))
    exact leafApprox_eq_values X.property.1 Y.property.1 he i (Nat.lt_succ_self _)
  coherent := by
    intro X Y n h m hm
    apply Subtype.ext
    have he : leafApprox X.val n = leafApprox Y.val n :=
      congrArg (fun a : Approx s n => a.val) h
    exact leafApprox_coherent X.property.1 Y.property.1 he hm.le

/-- The base diary is itself a point when its enumeration is strict
in length and compression is the identity on it. -/
def basePoint (s : Nat → Word)
    (hs : StrictMono (fun i => (s i).length))
    (hshape : ∀ i, shape (Set.range s) (s i) = s i) : Copy s :=
  ⟨s,hs,fun _ h => h,hshape⟩

end CopySpace
end PosetDiariesFatTrees
