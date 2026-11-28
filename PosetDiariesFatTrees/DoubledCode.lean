import PosetDiariesFatTrees.GenericPoset
import PosetDiariesFatTrees.ShapeCoordinates
import PosetDiariesFatTrees.WordBlocks
import PosetDiariesFatTrees.LevelTransport

/-! The doubled-word embedding used at the start of the cited
poset-diary construction. Every older point is represented by a
two-letter block, and the new point terminates in L R. -/
namespace PosetDiariesFatTrees.DoubledCode

variable {P : Type*} [PartialOrder P]

noncomputable def comparisonLetter (a x : P) : Letter := by
  classical
  exact if x < a then 0 else if a < x then 2 else 1

theorem comparisonLetter_zero (a x : P) :
    (comparisonLetter a x).val = 0 ↔ x < a := by
  classical
  by_cases h : x < a
  · simp [comparisonLetter,h]
  · by_cases h' : a < x <;> simp [comparisonLetter,h,h']

theorem comparisonLetter_two (a x : P) :
    (comparisonLetter a x).val = 2 ↔ a < x := by
  classical
  by_cases h : x < a
  · simp [comparisonLetter,h,not_lt_of_gt h]
  · by_cases h' : a < x <;> simp [comparisonLetter,h,h']

theorem comparisonLetter_mono (a : P) {x y : P} (h : x ≤ y) :
    (comparisonLetter a x).val ≤ (comparisonLetter a y).val := by
  classical
  by_cases hx : x < a
  · simp [comparisonLetter,hx]
  · have hy : ¬ y < a := fun hh => hx (lt_of_le_of_lt h hh)
    by_cases hax : a < x
    · have hay : a < y := lt_of_lt_of_le hax h
      simp [comparisonLetter,hx,hy,hax,hay]
    · by_cases hay : a < y <;> simp [comparisonLetter,hx,hy,hax,hay]

theorem comparisonLetter_eq_iff (a x y : P) :
    comparisonLetter a x = comparisonLetter a y ↔
      (x < a ↔ y < a) ∧ (a < x ↔ a < y) := by
  constructor
  · intro h
    have he := congrArg Fin.val h
    exact ⟨by rw [← comparisonLetter_zero a x,← comparisonLetter_zero a y,he],
      by rw [← comparisonLetter_two a x,← comparisonLetter_two a y,he]⟩
  · rintro ⟨hl,hu⟩
    classical
    unfold comparisonLetter
    simp only [hl,hu]

noncomputable def row (e : Nat → P) (x : P) : Nat → Word
  | 0 => []
  | n+1 => row e x n ++ [comparisonLetter (e n) x,comparisonLetter (e n) x]

@[simp] theorem row_length (e : Nat → P) (x : P) (n : Nat) :
    (row e x n).length = 2*n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [row,ih] <;> omega

theorem row_prefix (e : Nat → P) (x : P) {n m : Nat} (h : n ≤ m) :
    row e x n <+: row e x m := by
  induction m, h using Nat.le_induction with
  | base => exact List.prefix_rfl
  | succ m h ih =>
    exact ih.trans (List.prefix_append _ _)

theorem row_coord (e : Nat → P) (x : P) {n k : Nat}
    (h : k < 2*n) :
    coord (row e x n) k = (comparisonLetter (e (k/2)) x).val := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases hk : k < 2*n
    · change coord (row e x n ++ [comparisonLetter (e n) x,comparisonLetter (e n) x]) k = _
      rw [coord_append_left _ _ (by simpa using hk)]
      exact ih hk
    · have hdiv : k/2 = n := by omega
      have hge : (row e x n).length ≤ k := by simp; omega
      change coord (row e x n ++ [comparisonLetter (e n) x,comparisonLetter (e n) x]) k = _
      rw [coord_append_right _ _ hge,row_length,hdiv]
      have hd : k-2*n = 0 ∨ k-2*n = 1 := by omega
      rcases hd with hd | hd <;> rw [hd] <;> rfl

theorem row_take (e : Nat → P) (x : P) {n m : Nat} (h : n ≤ m) :
    (row e x m).take (2*n) = row e x n := by
  have he := List.prefix_iff_eq_take.mp (row_prefix e x h)
  rw [row_length] at he
  exact he.symm

theorem row_eq_iff (e : Nat → P) (x y : P) (n : Nat) :
    row e x n = row e y n ↔
      ∀ k < n, (x < e k ↔ y < e k) ∧ (e k < x ↔ e k < y) := by
  induction n with
  | zero => simp [row]
  | succ n ih =>
    constructor
    · intro h k hk
      have hh : row e x n = row e y n := by
        have he := congrArg (fun w : Word => w.take (2*n)) h
        rw [row_take e x (Nat.le_succ n),row_take e y (Nat.le_succ n)] at he
        exact he
      by_cases hkn : k < n
      · exact ih.mp hh k hkn
      · have he := congrArg (fun w : Word => coord w (2*n)) h
        rw [row_coord e x (by omega),row_coord e y (by omega),
          show 2*n/2=n by omega] at he
        have hk' : k = n := by omega
        subst k
        exact (comparisonLetter_eq_iff _ _ _).mp (Fin.ext he)
    · intro h
      have hp := ih.mpr (fun k hk => h k (by omega))
      have hl := (comparisonLetter_eq_iff _ _ _).mpr (h n (Nat.lt_succ_self n))
      simp only [row,hp,hl]

noncomputable def code (e : Nat → P) (j : Nat) : Word :=
  row e (e j) j ++ [0,2]

@[simp] theorem code_length (e : Nat → P) (j : Nat) :
    (code e j).length = 2*j+2 := by simp [code]

theorem code_strictLength (e : Nat → P) :
    StrictMono (fun j => (code e j).length) := by
  intro i j hij
  change (code e i).length < (code e j).length
  simp <;> omega

theorem code_injective (e : Nat → P) : Function.Injective (code e) :=
  fun _ _ h => (code_strictLength e).injective (congrArg List.length h)

theorem code_coord_old (e : Nat → P) {j k : Nat} (h : k < 2*j) :
    coord (code e j) k = (comparisonLetter (e (k/2)) (e j)).val := by
  rw [code,coord_append_left _ _ (by simpa using h),row_coord _ _ h]

theorem code_coord_L (e : Nat → P) (j : Nat) : coord (code e j) (2*j) = 0 := by
  rw [code,coord_append_right _ _ (by simp),row_length,Nat.sub_self]
  rfl

theorem code_coord_R (e : Nat → P) (j : Nat) : coord (code e j) (2*j+1) = 2 := by
  rw [code,coord_append_right _ _ (by simp),row_length,show 2*j+1-2*j=1 by omega]
  rfl

theorem later_block (e : Nat → P) {i j : Nat} (h : i < j) :
    coord (code e j) (2*i) = (comparisonLetter (e i) (e j)).val ∧
      coord (code e j) (2*i+1) = (comparisonLetter (e i) (e j)).val := by
  constructor
  · rw [code_coord_old e (j := j) (k := 2*i) (by omega),show 2*i/2=i by omega]
  · rw [code_coord_old e (j := j) (k := 2*i+1) (by omega),show (2*i+1)/2=i by omega]

/-- An extreme pair L,R at any common coordinate already implies
the corresponding comparison in the encoded partial order. -/
theorem extreme_implies_lt (e : Nat → P) {i j k : Nat}
    (hi : k < (code e i).length) (hj : k < (code e j).length)
    (hL : coord (code e i) k = 0) (hR : coord (code e j) k = 2) :
    e i < e j := by
  rw [code_length] at hi hj
  by_cases hik : k < 2*i
  · by_cases hjk : k < 2*j
    · rw [code_coord_old e hik] at hL
      rw [code_coord_old e hjk] at hR
      exact lt_trans ((comparisonLetter_zero _ _).mp hL)
        ((comparisonLetter_two _ _).mp hR)
    · have hk : k = 2*j ∨ k = 2*j+1 := by omega
      rcases hk with rfl | rfl
      · rw [code_coord_L] at hR
        omega
      · rw [code_coord_old e hik,show (2*j+1)/2=j by omega] at hL
        exact (comparisonLetter_zero _ _).mp hL
  · have hk : k = 2*i ∨ k = 2*i+1 := by omega
    rcases hk with rfl | rfl
    · by_cases hjk : 2*i < 2*j
      · rw [code_coord_old e hjk,show 2*i/2=i by omega] at hR
        exact (comparisonLetter_two _ _).mp hR
      · have he : i = j := by omega
        subst j
        rw [code_coord_L] at hR
        omega
    · rw [code_coord_R] at hL
      omega

theorem code_comparison_monotone (e : Nat → P) {i j k : Nat}
    (h : e i < e j) (hi : k < (code e i).length) (hj : k < (code e j).length) :
    coord (code e i) k ≤ coord (code e j) k := by
  rw [code_length] at hi hj
  by_cases hik : k < 2*i
  · by_cases hjk : k < 2*j
    · rw [code_coord_old e hik,code_coord_old e hjk]
      exact comparisonLetter_mono _ h.le
    · have hk : k = 2*j ∨ k = 2*j+1 := by omega
      have hj0 := (comparisonLetter_zero (e j) (e i)).mpr h
      rcases hk with rfl | rfl
      · rw [code_coord_old e hik,show 2*j/2=j by omega,hj0,code_coord_L]
      · rw [code_coord_old e hik,show (2*j+1)/2=j by omega,hj0,code_coord_R]
        omega
  · have hk : k = 2*i ∨ k = 2*i+1 := by omega
    have hne : i ≠ j := by intro he; subst j; exact lt_irrefl _ h
    have hij : i < j := by omega
    have h2 := (comparisonLetter_two (e i) (e j)).mpr h
    rcases hk with rfl | rfl
    · rw [code_coord_L]
      exact Nat.zero_le _
    · rw [code_coord_R,(later_block e hij).2,h2]

theorem code_prec_iff (e : Nat → P) (i j : Nat) :
    wordPrec (code e i) (code e j) ↔ e i < e j := by
  constructor
  · rintro ⟨k,hi,hj,hL,hR,_⟩
    exact extreme_implies_lt e hi hj hL hR
  · intro h
    have hne : i ≠ j := by intro he; subst j; exact lt_irrefl _ h
    rcases lt_or_gt_of_ne hne with hij | hji
    · refine ⟨2*i,by simp,by simp; omega,code_coord_L e i,?_,?_⟩
      · rw [(later_block e hij).1,(comparisonLetter_two _ _).mpr h]
      · intro k hk
        exact code_comparison_monotone e h (by simp; omega) (by simp; omega)
    · refine ⟨2*j+1,by simp; omega,by simp,?_,code_coord_R e j,?_⟩
      · rw [(later_block e hji).2,(comparisonLetter_zero _ _).mpr h]
      · intro k hk
        exact code_comparison_monotone e h (by simp; omega) (by simp; omega)

theorem code_prefixAntichain (e : Nat → P) :
    ∀ u ∈ Set.range (code e), ∀ v ∈ Set.range (code e), u <+: v → u = v := by
  rintro _ ⟨i,rfl⟩ _ ⟨j,rfl⟩ hp
  have hle := hp.length_le
  rw [code_length,code_length] at hle
  by_cases he : i = j
  · rw [he]
  · have hij : i < j := by omega
    have h1 := coord_prefix hp (i := 2*i) (by simp)
    have h2 := coord_prefix hp (i := 2*i+1) (by simp)
    rw [code_coord_L,(later_block e hij).1] at h1
    rw [code_coord_R,(later_block e hij).2] at h2
    omega

theorem code_compatible (e : Nat → P) : PairwiseCompatible (Set.range (code e)) := by
  rintro _ ⟨i,rfl⟩ _ ⟨j,rfl⟩ hlex
  constructor
  · intro k hi hj hbad
    have h := extreme_implies_lt e hj hi hbad.2 hbad.1
    exact lexLT_asymm hlex (wordPrec_lexLT ((code_prec_iff e j i).mpr h))
  · intro k hi hj hL hR z hz hz'
    exact code_comparison_monotone e (extreme_implies_lt e hi hj hL hR) hz hz'

/-- At the even cut 2n, the active prefixes are precisely the
doubled rows of all later leaves. -/
def activeRows (e : Nat → P) (n : Nat) : Set Word :=
  {w | ∃ j, n ≤ j ∧ row e (e j) n = w}

theorem activeRows_level (e : Nat → P) (n : Nat) :
    activeRows e n = level {w | ∃ j, n ≤ j ∧ code e j = w} (2*n) := by
  ext w
  constructor
  · rintro ⟨j,hj,rfl⟩
    exact ⟨⟨code e j,⟨j,hj,rfl⟩,(row_prefix e (e j) hj).trans
      (List.prefix_append _ _)⟩,row_length _ _ _⟩
  · rintro ⟨⟨v,⟨j,hj,rfl⟩,hp⟩,hlen⟩
    have hpre : row e (e j) n <+: code e j :=
      (row_prefix e (e j) hj).trans (List.prefix_append _ _)
    have hlen' : (row e (e j) n).length = w.length := by rw [row_length,hlen]
    exact ⟨j,hj,(List.prefix_of_prefix_length_le hpre hp hlen'.le).eq_of_length hlen'⟩

end PosetDiariesFatTrees.DoubledCode
