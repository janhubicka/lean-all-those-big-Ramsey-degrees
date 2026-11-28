import PosetDiariesFatTrees.CopyApproximations

/-! Literal finitization by simultaneous inclusion of the finite
leaf sets and truncated prefix trees. The general abstract A.2
interface permits a short proof of its initial-segment clause. -/
namespace PosetDiariesFatTrees.CopySpace

open RamseySpace
variable {s : Nat → Word} (X₀ : Copy s)

abbrev Sys := approximationSystem X₀

def finitePair (a : (Sys X₀).FiniteApprox) : Set Word × Set Word :=
  a.2.val

def leFin (a b : (Sys X₀).FiniteApprox) : Prop :=
  (finitePair X₀ a).1 ⊆ (finitePair X₀ b).1 ∧
    (finitePair X₀ a).2 ⊆ (finitePair X₀ b).2

theorem leafApprox_mono (y : Nat → Word)
    (hy : StrictMono (fun i => (y i).length)) {n m : Nat} (hnm : n ≤ m) :
    (leafApprox y n).1 ⊆ (leafApprox y m).1 ∧
      (leafApprox y n).2 ⊆ (leafApprox y m).2 := by
  constructor
  · rw [leafApprox_fst,leafApprox_fst]
    rintro w ⟨i,hi,rfl⟩
    exact ⟨i,lt_of_lt_of_le hi hnm,rfl⟩
  · by_cases hn : n = 0
    · subst n
      simp [leafApprox]
    · have hm : m ≠ 0 := by omega
      rw [leafApprox_snd _ hn,leafApprox_snd _ hm]
      exact fun w hw => ⟨hw.1,hw.2.trans (leafCut_mono hy hnm)⟩

theorem finitePair_ncard (a : (Sys X₀).FiniteApprox) :
    (finitePair X₀ a).1.ncard = a.1 := by
  rcases a with ⟨n,a⟩
  obtain ⟨Y,hY⟩ := a.property
  change a.val.1.ncard = n
  rw [← hY,leafApprox_fst,firstLeaves_ncard Y.property.1]

theorem finitePair_injective :
    Function.Injective (finitePair X₀) := by
  rintro ⟨n,a⟩ ⟨m,b⟩ h
  have hnm : n = m := by
    have he := congrArg (fun p : Set Word × Set Word => p.1.ncard) h
    change (finitePair X₀ ⟨n,a⟩).1.ncard = (finitePair X₀ ⟨m,b⟩).1.ncard at he
    rwa [finitePair_ncard,finitePair_ncard] at he
  subst m
  have hab : a = b := Subtype.ext h
  subst b
  rfl

theorem leafApprox_prefix_finite (y : Nat → Word) (n : Nat) :
    (leafApprox y n).2.Finite := by
  by_cases hn : n = 0
  · subst n
    simp [leafApprox]
  · rw [leafApprox_snd _ hn]
    let B : Set Word := {w | w ∈ prefixClosure (Set.range y) ∧
      w.length ≤ leafCut y n}
    letI : Finite B := Finite.of_injective
      (fun w : B => (⟨w.val,w.property.2⟩ :
        RootedWord.BoundedWord (leafCut y n)))
      (fun _ _ h => Subtype.ext (congrArg (fun w : RootedWord.BoundedWord (leafCut y n) => w.val) h))
    exact Set.toFinite B

theorem finitePair_finite (a : (Sys X₀).FiniteApprox) :
    (finitePair X₀ a).1.Finite ∧ (finitePair X₀ a).2.Finite := by
  rcases a with ⟨n,a⟩
  obtain ⟨Y,hY⟩ := a.property
  change a.val.1.Finite ∧ a.val.2.Finite
  rw [← hY]
  exact ⟨by rw [leafApprox_fst]; exact firstLeaves_finite _ _,
    leafApprox_prefix_finite _ _⟩

theorem lowerFinite (b : (Sys X₀).FiniteApprox) :
    Set.Finite {a | leFin X₀ a b} := by
  refine Set.Finite.of_finite_image ?_ (finitePair_injective X₀).injOn
  obtain ⟨h₁,h₂⟩ := finitePair_finite X₀ b
  apply (h₁.finite_subsets.prod h₂.finite_subsets).subset
  rintro _ ⟨a,ha,rfl⟩
  exact ha

/-- If the last leaf of an initial segment is in the larger copy,
the corresponding cut already contains the whole prefix tree. -/
theorem leafApprox_le_at_terminal {y z : Nat → Word}
    (hy : StrictMono (fun i => (y i).length))
    (hz : StrictMono (fun i => (z i).length))
    (hsub : Set.range y ⊆ Set.range z) {i j : Nat}
    (h : y i = z j) :
    (leafApprox y (i+1)).1 ⊆ (leafApprox z (j+1)).1 ∧
      (leafApprox y (i+1)).2 ⊆ (leafApprox z (j+1)).2 := by
  constructor
  · rw [leafApprox_fst,leafApprox_fst]
    rintro w ⟨k,hk,rfl⟩
    obtain ⟨t,ht⟩ := hsub ⟨k,rfl⟩
    have hl := hy.monotone (show k ≤ i by omega)
    change (y k).length ≤ (y i).length at hl
    rw [h,← ht] at hl
    have htl : t ≤ j := by
      by_contra hn
      have hbad := hz (show j < t by omega)
      change (z j).length < (z t).length at hbad
      omega
    exact ⟨t,by omega,ht⟩
  · rw [leafApprox_snd _ (by omega),leafApprox_snd _ (by omega)]
    have hc : leafCut y (i+1) = leafCut z (j+1) := by
      rw [leafCut_succ,leafCut_succ,h]
    rintro w ⟨⟨v,hv,hp⟩,hw⟩
    exact ⟨⟨v,hsub hv,hp⟩,hc ▸ hw⟩

theorem realizesOrder (X Y : Copy s) :
    reduction X Y ↔ ∀ n, ∃ m,
      leFin X₀ ((Sys X₀).finiteApprox n X) ((Sys X₀).finiteApprox m Y) := by
  constructor
  · intro h n
    cases n with
    | zero =>
      refine ⟨0,?_⟩
      change (leafApprox X.val 0).1 ⊆ (leafApprox Y.val 0).1 ∧
        (leafApprox X.val 0).2 ⊆ (leafApprox Y.val 0).2
      simp [leafApprox]
    | succ i =>
      obtain ⟨j,hj⟩ := h (show X.val i ∈ Set.range X.val from ⟨i,rfl⟩)
      exact ⟨j+1,leafApprox_le_at_terminal X.property.1 Y.property.1 h hj.symm⟩
  · intro h w hw
    obtain ⟨i,rfl⟩ := hw
    obtain ⟨m,hm⟩ := h (i+1)
    have hsub : (leafApprox X.val (i+1)).1 ⊆ (leafApprox Y.val m).1 := hm.1
    rw [leafApprox_fst,leafApprox_fst] at hsub
    obtain ⟨j,hj,he⟩ := hsub ⟨i,Nat.lt_succ_self _,rfl⟩
    exact ⟨j,he⟩

theorem leFin_of_initial {n m : Nat} {a : (Sys X₀).Approx n}
    {b : (Sys X₀).Approx m} (h : (Sys X₀).IsInitial a b) :
    leFin X₀ ⟨n,a⟩ ⟨m,b⟩ := by
  obtain ⟨hnm,Y,ha,hb⟩ := h
  have h₁ : leafApprox Y.val n = a.val := congrArg (fun a : Approx s n => a.val) ha
  have h₂ : leafApprox Y.val m = b.val := congrArg (fun a : Approx s m => a.val) hb
  change a.val.1 ⊆ b.val.1 ∧ a.val.2 ⊆ b.val.2
  rw [← h₁,← h₂]
  exact leafApprox_mono Y.val Y.property.1 hnm

/-- A.2, with the literal pair inclusion of the paper. In A.2(3)
one can take the entire upper approximation as the required initial
segment; the sharper terminal-depth formula is proved separately. -/
def finitization : Finitization (Sys X₀) where
  leFin := leFin X₀
  leFin_refl := fun _ => ⟨fun _ h => h,fun _ h => h⟩
  leFin_trans := fun h h' => ⟨h.1.trans h'.1,h.2.trans h'.2⟩
  lowerFinite := lowerFinite X₀
  realizesOrder := realizesOrder X₀
  prefix_leFin := by
    intro n m k a b c hab hbc
    have h := leFin_of_initial X₀ hab
    exact ⟨k,c,(Sys X₀).isInitial_refl c,⟨h.1.trans hbc.1,h.2.trans hbc.2⟩⟩

theorem depth_zero (Y : Copy s) :
    (finitization X₀).HasDepth ((Sys X₀).empty) Y 0 := by
  constructor
  · change (leafApprox X₀.val 0).1 ⊆ (leafApprox Y.val 0).1 ∧
      (leafApprox X₀.val 0).2 ⊆ (leafApprox Y.val 0).2
    simp [leafApprox]
  · intro e he
    omega

/-- The sharper terminal formula: if the realized approximation
lies below r_m(Y), its terminal leaf appears at a unique earlier
index, and it already lies below the approximation at that index. -/
theorem trim_to_terminal (X Y : Copy s) {i m : Nat}
    (hfin : leFin X₀ ((Sys X₀).finiteApprox (i+1) X)
      ((Sys X₀).finiteApprox m Y)) :
    ∃ j < m, X.val i = Y.val j ∧
      leFin X₀ ((Sys X₀).finiteApprox (i+1) X)
        ((Sys X₀).finiteApprox (j+1) Y) := by
  have hleaf : (leafApprox X.val (i+1)).1 ⊆ (leafApprox Y.val m).1 := hfin.1
  rw [leafApprox_fst,leafApprox_fst] at hleaf
  obtain ⟨j,hj,hend⟩ := hleaf ⟨i,Nat.lt_succ_self _,rfl⟩
  refine ⟨j,hj,hend.symm,?_⟩
  change (leafApprox X.val (i+1)).1 ⊆ (leafApprox Y.val (j+1)).1 ∧
    (leafApprox X.val (i+1)).2 ⊆ (leafApprox Y.val (j+1)).2
  constructor
  · rw [leafApprox_fst,leafApprox_fst]
    rintro w ⟨k,hk,rfl⟩
    obtain ⟨t,ht,he⟩ := hleaf ⟨k,hk,rfl⟩
    have hl := X.property.1.monotone (show k ≤ i by omega)
    change (X.val k).length ≤ (X.val i).length at hl
    rw [← he,← hend] at hl
    have htj : t ≤ j := by
      by_contra hn
      have hbad := Y.property.1 (show j < t by omega)
      change (Y.val j).length < (Y.val t).length at hbad
      omega
    exact ⟨t,by omega,he⟩
  · have hp : (leafApprox X.val (i+1)).2 ⊆ (leafApprox Y.val m).2 := hfin.2
    rw [leafApprox_snd _ (by omega),leafApprox_snd _ (by omega)] at hp
    rw [leafApprox_snd _ (by omega),leafApprox_snd _ (by omega)]
    have hc : leafCut X.val (i+1) = leafCut Y.val (j+1) := by
      rw [leafCut_succ,leafCut_succ,← hend]
    intro w hw
    exact ⟨(hp hw).1,hc ▸ hw.2⟩

theorem depth_terminal (X Y : Copy s) {i d : Nat}
    (hd : (finitization X₀).HasDepth (approx (i+1) X) Y d) :
    0 < d ∧ X.val i = Y.val (d-1) ∧
      leafCut X.val (i+1) = leafCut Y.val d := by
  obtain ⟨j,hj,he,hsub⟩ := trim_to_terminal X₀ X Y hd.1
  have hle : d ≤ j+1 := (finitization X₀).hasDepth_le_of_leFin hd hsub
  have hde : d = j+1 := by omega
  subst d
  exact ⟨Nat.succ_pos _,by simpa using he,by rw [leafCut_succ,leafCut_succ,he]⟩

end PosetDiariesFatTrees.CopySpace
