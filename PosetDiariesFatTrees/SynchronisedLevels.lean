import PosetDiariesFatTrees.SyncWitnesses
import PosetDiariesFatTrees.PrefixSynchronisation
import PosetDiariesFatTrees.LevelTransport

/-! The level comparison in rooted synchronisation is independent of
the four diary events. The witnesses from SyncWitnesses show that the
maps mu_i preserve the entire level structure of compatible source
sets. The later interval argument counts the actual diary events. -/
namespace PosetDiariesFatTrees.RootedWord

open SuccessorTree
variable {A : Set Word} [Finite A] [Nonempty A]

/-- A word-valued embedding with the two synchronisation estimates. -/
structure Synchronised (A : Set Word) (l : Nat) where
  k : RootedWord A → Word
  N : Nat → Nat
  zero : N 0 = l
  mono : StrictMono N
  bounds : ∀ x, N x.tail.length ≤ (k x).length ∧
    (k x).length < N (x.tail.length+1)
  prefix_eq : ∀ x y, x ≤ y →
    (k y).take (N x.tail.length) = (k x).take (N x.tail.length)
  prec_iff : ∀ x y, wordPrec (k x) (k y) ↔ wordPrec x.absolute y.absolute
  root_prefix : ∀ x, x.root.val <+: k x
  range_compatible : PairwiseCompatible (Set.range k)

namespace Synchronised

variable {l : Nat} (D : Synchronised A l)

def mu (x : RootedWord A) : Word :=
  (D.k (tripleFun x)).take (D.N (3*x.tail.length))

theorem mu_length (x : RootedWord A) :
    (D.mu x).length = D.N (3*x.tail.length) := by
  have h := (D.bounds (tripleFun x)).1
  rw [triple_length] at h
  simp [mu,h]

theorem mu_prefix (x y : RootedWord A) (h : x ≤ y) :
    D.mu x <+: D.mu y := by
  have he := D.prefix_eq (tripleFun x) (tripleFun y) (triple_prefix h)
  rw [triple_length] at he
  have hlen : D.N (3*x.tail.length) ≤ D.N (3*y.tail.length) :=
    D.mono.monotone (Nat.mul_le_mul_left 3 (le_iff.mp h).2.length_le)
  unfold mu
  rw [← he]
  exact List.prefix_of_prefix_length_le (List.take_prefix _ _)
    (List.take_prefix _ _) (by
      simp only [List.length_take]
      exact min_le_min_right _ hlen)

theorem root_prefix_mu (hl : ∀ a ∈ A, a.length = l) (x : RootedWord A) : x.root.val <+: D.mu x := by
  have hp := D.root_prefix (tripleFun x)
  change x.root.val <+: D.k (tripleFun x) at hp
  apply List.prefix_of_prefix_length_le hp (List.take_prefix _ _)
  change x.root.val.length ≤ (D.mu x).length
  rw [hl x.root.val x.root.property,D.mu_length]
  exact D.zero.symm.le.trans (D.mono.monotone (Nat.zero_le _))

theorem mu_at_root (hl : ∀ a ∈ A, a.length = l) (x : RootedWord A) (hx : x.tail.length = 0) :
    D.mu x = x.root.val := by
  have hp := D.root_prefix_mu hl x
  have he : x.root.val.length = (D.mu x).length := by
    rw [hl x.root.val x.root.property,D.mu_length,hx,Nat.mul_zero,D.zero]
  exact (hp.eq_of_length he).symm

theorem mu_prec_reflect (hl : ∀ a ∈ A, a.length = l) (x y : RootedWord A)
    (h : wordPrec (D.mu x) (D.mu y)) : wordPrec x.absolute y.absolute := by
  have h' := wordPrec_extend_prefix h (List.take_prefix _ _) (List.take_prefix _ _)
  exact (triple_prec_iff hl x y).mp ((D.prec_iff _ _).mp h')

/-- Relations with an auxiliary short word can already be read on the
selected prefix, in either orientation. -/
theorem short_left_test (x w : RootedWord A)
    (h : (D.k w).length ≤ (D.mu x).length) :
    wordPrec (D.mu x) (D.k w) ↔ wordPrec (tripleFun x).absolute w.absolute :=
  (wordPrec_short_left (List.take_prefix _ _) h).symm.trans (D.prec_iff _ _)

theorem short_right_test (x w : RootedWord A)
    (h : (D.k w).length ≤ (D.mu x).length) :
    wordPrec (D.k w) (D.mu x) ↔ wordPrec w.absolute (tripleFun x).absolute :=
  (wordPrec_short_right (List.take_prefix _ _) h).symm.trans (D.prec_iff _ _)

theorem short_witness_length (x w : RootedWord A)
    (h : w.tail.length < 3*x.tail.length) :
    (D.k w).length ≤ (D.mu x).length := by
  rw [D.mu_length]
  exact ((D.bounds w).2.trans_le
    (D.mono.monotone (show w.tail.length+1 ≤ 3*x.tail.length by omega))).le

/-- The forward coded-order implication at an arbitrary selected
level, including a comparison witnessed in the unchanged root. -/
theorem mu_prec_preserve (hl : ∀ a ∈ A, a.length = l) (x y : RootedWord A)
    (h : wordPrec x.absolute y.absolute) : wordPrec (D.mu x) (D.mu y) := by
  obtain ⟨i,hi,hj,h0,h2,hp⟩ := h
  have hxl := absolute_length hl x
  have hyl := absolute_length hl y
  by_cases hil : i < l
  · have hx := D.root_prefix_mu hl x
    have hy := D.root_prefix_mu hl y
    have hx' : x.root.val <+: x.absolute := List.prefix_append _ _
    have hy' : y.root.val <+: y.absolute := List.prefix_append _ _
    apply wordPrec_extend_prefix _ hx hy
    have hxi : i < x.root.val.length := by rw [hl x.root.val x.root.property]; exact hil
    have hyi : i < y.root.val.length := by rw [hl y.root.val y.root.property]; exact hil
    refine ⟨i,hxi,hyi,?_,?_,?_⟩
    · rwa [coord_prefix hx' hxi]
    · rwa [coord_prefix hy' hyi]
    · intro j hj'
      rw [coord_prefix hx' (by omega : j < x.root.val.length),
        coord_prefix hy' (by omega : j < y.root.val.length)]
      exact hp j hj'
  · let r := i-l
    have hrx : r < x.tail.length := by dsimp [r]; omega
    have hry : r < y.tail.length := by dsimp [r]; omega
    have hprefix : coordLE (cut x r).absolute (cut y r).absolute := by
      have he : l+r = i := by dsimp [r]; omega
      rw [cut_absolute hl,cut_absolute hl,he]
      refine ⟨by simp [hi.le,hj.le],?_⟩
      intro j hj'
      have hji : j < i := by simpa [hi.le] using hj'
      rw [coord_take _ hji,coord_take _ hji]
      exact hp j hji
    have hc0 : letterAt x.tail r = 0 := by
      apply Fin.ext
      change coord x.tail r = 0
      change coord (x.root.val ++ x.tail) i = 0 at h0
      rw [coord_append_right _ _ (by rw [hl x.root.val x.root.property]; omega),
        hl x.root.val x.root.property] at h0
      exact h0
    have hc2 : letterAt y.tail r = 2 := by
      apply Fin.ext
      change coord y.tail r = 2
      change coord (y.root.val ++ y.tail) i = 2 at h2
      rw [coord_append_right _ _ (by rw [hl y.root.val y.root.property]; omega),
        hl y.root.val y.root.property] at h2
      exact h2
    obtain ⟨w,hw,hwx,hwy⟩ := comparison_witness hl x y hrx hry hprefix hc0 hc2
    have hshortx := D.short_witness_length x w (by omega)
    have hshorty := D.short_witness_length y w (by omega)
    exact wordPrec_trans ((D.short_left_test x w hshortx).mpr hwx)
      ((D.short_right_test y w hshorty).mpr hwy)

theorem mu_prec_iff (hl : ∀ a ∈ A, a.length = l) (x y : RootedWord A) :
    wordPrec (D.mu x) (D.mu y) ↔ wordPrec x.absolute y.absolute :=
  ⟨D.mu_prec_reflect hl x y,D.mu_prec_preserve hl x y⟩

/-- Coordinatewise forward comparison uses only one extra source letter
on each branch. -/
theorem mu_coord_preserve (hl : ∀ a ∈ A, a.length = l) (x y : RootedWord A) (h : coordLE x.absolute y.absolute) :
    coordLE (D.mu x) (D.mu y) := by
  have hc := prec_append_LR h
  rw [← child_absolute,← child_absolute] at hc
  have h' := (D.prec_iff _ _).mpr
    ((triple_prec_iff hl (child x 0) (child y 2)).mpr hc)
  have hlex := wordPrec_lexLT h'
  have hcompat := D.range_compatible _ ⟨_,rfl⟩ _ ⟨_,rfl⟩ hlex
  have hxy : x.tail.length = y.tail.length := by
    have hx := absolute_length hl x
    have hy := absolute_length hl y
    have he := h.1
    omega
  have hlmu : (D.mu x).length = (D.mu y).length := by rw [D.mu_length,D.mu_length,hxy]
  have hp := (D.mu_prefix x (child x 0) (child_cover x 0).lt.le).trans
    (List.take_prefix _ _)
  have hq := (D.mu_prefix y (child y 2) (child_cover y 2).lt.le).trans
    (List.take_prefix _ _)
  obtain ⟨i,hi,hj,h0,h2,_⟩ := h'
  refine ⟨hlmu,?_⟩
  intro j hj'
  have hj'' : j < (D.mu y).length := by omega
  rw [coord_prefix hp hj',coord_prefix hq hj'']
  exact hcompat.2 i hi hj h0 h2 j
    (lt_of_lt_of_le hj' hp.length_le) (lt_of_lt_of_le hj'' hq.length_le)

/-- Sibling prefixes are distinct and have the correct lex order. -/
theorem mu_siblings (hl : ∀ a ∈ A, a.length = l) (p : RootedWord A) (c d : Letter) (h : c.val < d.val) :
    lexLT (D.mu (child p c)) (D.mu (child p d)) := by
  let x := child p c
  let y := child p d
  have hx : x.tail.length = p.tail.length+1 := by simp [x,child]
  have hy : y.tail.length = p.tail.length+1 := by simp [y,child]
  obtain ⟨w,hw,hw'⟩ := sibling_witness p c d h
  have hshortx := D.short_witness_length x w (by omega)
  have hshorty := D.short_witness_length y w (by omega)
  have hne : D.mu x ≠ D.mu y := by
    intro he
    rcases hw' with ⟨ha,hb⟩ | ⟨ha,hb⟩
    · have h' := (D.short_left_test x w hshortx).mpr ha
      rw [he] at h'
      exact hb ((D.short_left_test y w hshorty).mp h')
    · have h' := (D.short_right_test y w hshorty).mpr ha
      rw [← he] at h'
      exact hb ((D.short_right_test x w hshortx).mp h')
  have he := siblings_ordered_extensions p c d h.le
  have hprec := (D.prec_iff _ _).mpr ((triple_prec_iff hl _ _).mpr he)
  have hp := (D.mu_prefix x (child x 0) (child_cover x 0).lt.le).trans
    (List.take_prefix _ _)
  have hq := (D.mu_prefix y (child y 2) (child_cover y 2).lt.le).trans
    (List.take_prefix _ _)
  exact lexLT_reflect_prefix (by rw [D.mu_length,D.mu_length,hx,hy])
    hne (wordPrec_lexLT hprec) hp hq

/-- Lexicographic order is preserved on every level of the full
forest. No compatibility hypothesis on the source is needed. -/
theorem mu_lex_preserve (hl : ∀ a ∈ A, a.length = l) (n : Nat) (x y : RootedWord A)
    (hx : x.tail.length = n) (hy : y.tail.length = n)
    (h : lexLT x.absolute y.absolute) : lexLT (D.mu x) (D.mu y) := by
  induction n generalizing x y with
  | zero =>
    have hx' : x.tail = [] := List.length_eq_zero_iff.mp hx
    have hy' : y.tail = [] := List.length_eq_zero_iff.mp hy
    rw [D.mu_at_root hl x hx,D.mu_at_root hl y hy]
    simpa [absolute,hx',hy'] using h
  | succ n ih =>
    let p := cut x n
    let q := cut y n
    have hp : p.tail.length = n := cut_length x (by omega)
    have hq : q.tail.length = n := cut_length y (by omega)
    have hpx := cut_le x n
    have hqy := cut_le y n
    have hplen : p.absolute.length = q.absolute.length := by
      rw [absolute_length hl,absolute_length hl,hp,hq]
    by_cases he : p = q
    · let c := letterAt x.tail n
      let d := letterAt y.tail n
      have hcx : child p c = x := by
        change child (cut x n) (letterAt x.tail n) = x
        rw [child_at_eq x (by omega : n < x.tail.length)]
        apply cut_eq_at_level (le_rfl : x ≤ x)
        omega
      have hdy : child p d = y := by
        rw [he]
        change child (cut y n) (letterAt y.tail n) = y
        rw [child_at_eq y (by omega : n < y.tail.length)]
        apply cut_eq_at_level (le_rfl : y ≤ y)
        omega
      have hcd : c.val < d.val := by
        by_contra! hn
        rcases lt_or_eq_of_le hn with hlt | heq
        · have hh : lexLT (child p d).absolute (child p c).absolute := by
            rw [child_absolute,child_absolute]
            apply lexLT_of_witness (i := p.absolute.length) (by simp) (by simp)
            · rw [show coord (p.absolute++[d]) p.absolute.length = d.val from
                congrArg Fin.val (letterAt_append_singleton _ _),
                show coord (p.absolute++[c]) p.absolute.length = c.val from
                congrArg Fin.val (letterAt_append_singleton _ _)]
              exact hlt
            · intro j hj
              rw [coord_append_left _ _ hj,coord_append_left _ _ hj]
          rw [hdy,hcx] at hh
          exact lexLT_asymm h hh
        · have e : d = c := Fin.ext heq
          rw [e,hcx] at hdy
          exact lexLT_ne h (congrArg absolute hdy)
      rw [← hcx,← hdy]
      exact D.mu_siblings hl p c d hcd
    · have hlex := lexLT_reflect_prefix hplen (fun e => he (absolute_injective hl e))
        h ((absolute_prefix hl _ _).mp hpx) ((absolute_prefix hl _ _).mp hqy)
      exact lexLT_extend_prefix (by rw [D.mu_length,D.mu_length,hp,hq])
        (ih p q hp hq hlex) (D.mu_prefix p x hpx) (D.mu_prefix q y hqy)

theorem mu_lex_iff (hl : ∀ a ∈ A, a.length = l) (x y : RootedWord A) (hxy : x.tail.length = y.tail.length) :
    lexLT (D.mu x) (D.mu y) ↔ lexLT x.absolute y.absolute := by
  constructor
  · intro h
    rcases lexLT_trichotomy x.absolute y.absolute with ht | he | ht
    · exact ht
    · have e := absolute_injective hl he
      subst y
      exact False.elim (lexLT_ne h rfl)
    · exact False.elim (lexLT_asymm h (D.mu_lex_preserve hl y.tail.length y x rfl hxy ht))
  · exact D.mu_lex_preserve hl x.tail.length x y rfl hxy.symm

/-- Coordinatewise comparison is reflected on compatible lex-ordered
pairs. At the first backwards suffix coordinate a short witness
contradicts one of the two mixed transitivity laws. -/
theorem mu_coord_reflect_ordered (hl : ∀ a ∈ A, a.length = l) (x y : RootedWord A)
    (hxy : x.tail.length = y.tail.length)
    (hc : compatible x.absolute y.absolute) (h : coordLE (D.mu x) (D.mu y)) :
    coordLE x.absolute y.absolute := by
  have hxl := absolute_length hl x
  have hyl := absolute_length hl y
  refine ⟨by omega,?_⟩
  intro i hi
  by_contra! hinv
  have hj : i < y.absolute.length := by omega
  have hn : ¬ wordPrec x.absolute y.absolute := by
    intro hp
    have ht := (compatible_prec_coordLE (by omega) hc hp).2 i hi
    omega
  by_cases hil : i < l
  · have hxp : x.root.val <+: x.absolute := List.prefix_append _ _
    have hyp : y.root.val <+: y.absolute := List.prefix_append _ _
    have hxm := D.root_prefix_mu hl x
    have hym := D.root_prefix_mu hl y
    have hxi : i < x.root.val.length := by rw [hl x.root.val x.root.property]; exact hil
    have hyi : i < y.root.val.length := by rw [hl y.root.val y.root.property]; exact hil
    have ht := h.2 i (lt_of_lt_of_le hxi hxm.length_le)
    rw [← coord_prefix hxm hxi,← coord_prefix hym hyi,
      coord_prefix hxp hxi,coord_prefix hyp hyi] at ht
    omega
  · let r := i-l
    have hrx : r < x.tail.length := by dsimp [r]; omega
    have hry : r < y.tail.length := by dsimp [r]; omega
    have hnot := hc.1 i hi hj
    have hletters : (letterAt x.tail r = 1 ∧ letterAt y.tail r = 0) ∨
        (letterAt x.tail r = 2 ∧ letterAt y.tail r = 1) := by
      have h1 : coord x.absolute i = (letterAt x.tail r).val := by
        change coord (x.root.val ++ x.tail) i = _
        rw [coord_append_right _ _ (by rw [hl x.root.val x.root.property]; omega),
          hl x.root.val x.root.property]
        rfl
      have h2 : coord y.absolute i = (letterAt y.tail r).val := by
        change coord (y.root.val ++ y.tail) i = _
        rw [coord_append_right _ _ (by rw [hl y.root.val y.root.property]; omega),
          hl y.root.val y.root.property]
        rfl
      rw [h1,h2] at hinv hnot
      generalize hx' : letterAt x.tail r = c at hinv hnot ⊢
      generalize hy' : letterAt y.tail r = d at hinv hnot ⊢
      fin_cases c <;> fin_cases d <;> norm_num at hinv <;> norm_num at hnot <;> decide
    obtain ⟨w,hw,hcase⟩ := inversion_witness hl x y hrx hry hn hletters
    have hshortx := D.short_witness_length x w (by omega)
    have hshorty := D.short_witness_length y w (by omega)
    rcases hcase with ⟨ha,hb⟩ | ⟨ha,hb⟩
    · have he := (D.short_left_test y w hshorty).mpr ha
      exact hb ((D.short_left_test x w hshortx).mp (coordLE_wordPrec_trans h he))
    · have he := (D.short_right_test x w hshortx).mpr ha
      exact hb ((D.short_right_test y w hshorty).mp (wordPrec_coordLE_trans he h))


/-- The selected image prefixes are distinct for distinct nodes at
the same source level. -/
theorem mu_injective_on_level (hl : ∀ a ∈ A, a.length = l) (x y : RootedWord A)
    (hxy : x.tail.length = y.tail.length) (he : D.mu x = D.mu y) : x = y := by
  rcases lexLT_trichotomy x.absolute y.absolute with ht | ht | ht
  · exact False.elim (lexLT_ne ((D.mu_lex_iff hl x y hxy).mpr ht) he)
  · exact absolute_injective hl ht
  · exact False.elim (lexLT_ne ((D.mu_lex_iff hl y x hxy.symm).mpr ht) he.symm)

/-- Reflection of coordinate order for an arbitrary pair in a
compatible level, not just for a pair given in lex order. -/
theorem mu_coord_iff (hl : ∀ a ∈ A, a.length = l) (x y : RootedWord A) (hxy : x.tail.length = y.tail.length)
    (hc : lexLT x.absolute y.absolute → compatible x.absolute y.absolute) :
    coordLE (D.mu x) (D.mu y) ↔ coordLE x.absolute y.absolute := by
  refine ⟨?_,D.mu_coord_preserve hl x y⟩
  intro h
  rcases coordLE_lex_or_eq h with he | he
  · have hxy' := D.mu_injective_on_level hl x y hxy he
    subst y
    exact coordLE_refl _
  · exact D.mu_coord_reflect_ordered hl x y hxy
      (hc ((D.mu_lex_iff hl x y hxy).mp he)) h

def J (x : RootedWord A) : Word := D.k (tripleFun x)

theorem mu_prefix_J (x y : RootedWord A) (h : x ≤ y) :
    D.mu x <+: D.J y :=
  (D.mu_prefix x y h).trans (List.take_prefix _ _)

theorem J_prec_iff (hl : ∀ a ∈ A, a.length = l) (x y : RootedWord A) :
    wordPrec (D.J x) (D.J y) ↔ wordPrec x.absolute y.absolute :=
  (D.prec_iff _ _).trans (triple_prec_iff hl x y)

theorem J_length_bounds (x : RootedWord A) :
    D.N (3*x.tail.length) ≤ (D.J x).length ∧
      (D.J x).length < D.N (3*x.tail.length+1) := by
  simpa only [J,triple_length] using D.bounds (tripleFun x)

/-- Surjectivity is onto the actual prefix level, not merely onto the
image of an arbitrarily selected finite subset. -/
def levelMap (S : Set (RootedWord A)) (n : Nat) :
    rootedLevel S n → level (D.J '' S) (D.N (3*n)) :=
  fun x => ⟨D.mu x.val,by
    obtain ⟨hx,y,hy,hxy⟩ := x.property
    exact ⟨⟨D.J y,⟨y,hy,rfl⟩,D.mu_prefix_J x.val y hxy⟩,
      by rw [D.mu_length,hx]⟩⟩

theorem levelMap_bijective (hl : ∀ a ∈ A, a.length = l) (S : Set (RootedWord A)) (n : Nat) :
    Function.Bijective (D.levelMap S n) := by
  constructor
  · intro x y he
    apply Subtype.ext
    exact D.mu_injective_on_level hl x.val y.val
      (x.property.1.trans y.property.1.symm) (congrArg Subtype.val he)
  · intro w
    obtain ⟨⟨v,⟨y,hy,rfl⟩,hp⟩,hw⟩ := w.property
    have hlen := hp.length_le
    rw [hw] at hlen
    have hn : n ≤ y.tail.length := by
      by_contra! h
      have he := D.mono.monotone (show 3*y.tail.length+1 ≤ 3*n by omega)
      have h' := (D.J_length_bounds y).2
      omega
    let x := cut y n
    have hx : x.tail.length = n := cut_length y hn
    refine ⟨⟨x,hx,y,hy,cut_le y n⟩,Subtype.ext ?_⟩
    change D.mu x = w.val
    have hpx := D.mu_prefix_J x y (cut_le y n)
    have hxe : (D.mu x).length = w.val.length := by rw [D.mu_length,hx,hw]
    exact (List.prefix_of_prefix_length_le hpx hp hxe.le).eq_of_length hxe

/-- The exact level structures in the manuscript are isomorphic at
each selected cut. This does not require that the source be a diary. -/
noncomputable def selectedLevelIso (hl : ∀ a ∈ A, a.length = l) (S : Set (RootedWord A))
    (hc : PairwiseCompatible (absolute '' S)) (n : Nat) :
    LevelIso (level (absolute '' S) (l+n)) (level (D.J '' S) (D.N (3*n))) := by
  let e0 := absoluteLevelEquiv hl S n
  let e1 := Equiv.ofBijective (D.levelMap S n) (D.levelMap_bijective hl S n)
  let E := e0.symm.trans e1
  have hsrc (u : level (absolute '' S) (l+n)) :
      (e0.symm u).val.absolute = u.val :=
    congrArg Subtype.val (e0.apply_symm_apply u)
  have htgt (u : level (absolute '' S) (l+n)) :
      (E u).val = D.mu (e0.symm u).val := rfl
  have hlen (u v : level (absolute '' S) (l+n)) :
      (e0.symm u).val.tail.length = (e0.symm v).val.tail.length :=
    (e0.symm u).property.1.trans (e0.symm v).property.1.symm
  refine ⟨E,?_,?_,?_⟩
  · intro u v
    rw [htgt u,htgt v,← hsrc u,← hsrc v]
    exact (D.mu_lex_iff hl _ _ (hlen u v)).symm
  · intro u v
    rw [htgt u,htgt v,← hsrc u,← hsrc v]
    exact (D.mu_prec_iff hl _ _).symm
  · intro u v
    have hc' : lexLT (e0.symm u).val.absolute (e0.symm v).val.absolute →
        compatible (e0.symm u).val.absolute (e0.symm v).val.absolute := by
      rw [hsrc u,hsrc v]
      exact compatible_level hc _ u.val u.property v.val v.property
    rw [htgt u,htgt v,← hsrc u,← hsrc v]
    exact (D.mu_coord_iff hl _ _ (hlen u v) hc').symm

end Synchronised

/-- Obtain synchronised data directly from the verified fusion theorem.
The arbitrary word-valued coded-order embedding has compatible range
and respects each root cone. -/
theorem exists_synchronised {l : Nat} (hl : ∀ a ∈ A, a.length = l)
    (f : RootedWord A → Word) (hf : Function.Injective f)
    (hprec : ∀ x y, wordPrec (f x) (f y) ↔ wordPrec x.absolute y.absolute)
    (hroot : ∀ x, x.root.val <+: f x)
    (hc : PairwiseCompatible (Set.range f)) :
    ∃ D : Synchronised A l, ∀ x, ∃ y : RootedWord A, y.root = x.root ∧ D.k x = f y := by
  have hrootLower (x : RootedWord A) (_ : x.tail.length = 0) :
      l ≤ (f x).length := by
    rw [← hl x.root.val x.root.property]
    exact (hroot x).length_le
  have hrootPrefix (x : RootedWord A) (_ : x.tail.length = 0)
      (y : RootedWord A) (hxy : x ≤ y) :
      (f y).take l = (f x).take l := by
    have hx := List.prefix_iff_eq_take.mp (hroot x)
    have hy := List.prefix_iff_eq_take.mp (hroot y)
    rw [hl x.root.val x.root.property] at hx
    rw [hl y.root.val y.root.property] at hy
    rw [← hx,← hy,(le_iff.mp hxy).1]
  obtain ⟨G,N,hN,hm,hbounds,hprefix⟩ :=
    synchronise_intervals hl f hf l hrootLower hrootPrefix
  let k : RootedWord A → Word := fun x => f (G x)
  have hG : G.map ∈ isometricMaps (A := A) := G.mem
  refine ⟨{
    k := k
    N := N
    zero := hN
    mono := hm
    bounds := hbounds
    prefix_eq := hprefix
    prec_iff := fun x y => (hprec _ _).trans (isometric_prec_iff hl G.map hG x y)
    root_prefix := ?_
    range_compatible := ?_ },?_⟩
  · intro x
    change x.root.val <+: f (G x)
    have h := hroot (G x)
    rw [shape_root G.map x] at h
    exact h
  · intro u hu v hv huv
    obtain ⟨x,rfl⟩ := hu
    obtain ⟨y,rfl⟩ := hv
    exact hc _ ⟨G x,rfl⟩ _ ⟨G y,rfl⟩ huv
  · intro x
    exact ⟨G x,shape_root G.map x,rfl⟩

end PosetDiariesFatTrees.RootedWord
