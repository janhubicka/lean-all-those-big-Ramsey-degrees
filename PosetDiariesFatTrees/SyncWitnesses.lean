import PosetDiariesFatTrees.TripleRepetition
import PosetDiariesFatTrees.MetricRelations

/-! Short witnesses for the synchronisation argument. All the witnesses
live in the full rooted word forest, not necessarily in a diary.
The triple repetition makes a witness shorter than the next selected
level of the synchronised tree. -/
namespace PosetDiariesFatTrees

theorem wordPrec_extend_prefix {u v U V : Word}
    (h : wordPrec u v) (hu : u <+: U) (hv : v <+: V) : wordPrec U V := by
  obtain ⟨i,hi,hj,h0,h2,hp⟩ := h
  have hU := hu.length_le
  have hV := hv.length_le
  refine ⟨i,by omega,by omega,?_,?_,?_⟩
  · rwa [← coord_prefix hu hi]
  · rwa [← coord_prefix hv hj]
  · intro j hj'
    rw [← coord_prefix hu (by omega : j < u.length),
      ← coord_prefix hv (by omega : j < v.length)]
    exact hp j hj'

theorem wordPrec_short_left {u U v : Word} (hu : u <+: U)
    (hv : v.length ≤ u.length) : wordPrec U v ↔ wordPrec u v := by
  have h := wordPrec_take_left hu.length_le hv
  rw [← List.prefix_iff_eq_take.mp hu] at h
  exact h

theorem wordPrec_short_right {u v V : Word} (hv : v <+: V)
    (hu : u.length ≤ v.length) : wordPrec u V ↔ wordPrec u v := by
  have h := wordPrec_take_right hu hv.length_le
  rw [← List.prefix_iff_eq_take.mp hv] at h
  exact h

theorem coordLE_of_prefixes {u v U V : Word} (h : coordLE U V)
    (hlen : u.length = v.length) (hu : u <+: U) (hv : v <+: V) :
    coordLE u v := by
  refine ⟨hlen,?_⟩
  intro i hi
  have hj : i < v.length := by omega
  rw [coord_prefix hu hi,coord_prefix hv hj]
  exact h.2 i (lt_of_lt_of_le hi hu.length_le)

theorem prec_append_LR {u v : Word} (h : coordLE u v) :
    wordPrec (u ++ [0]) (v ++ [2]) := by
  apply (wordPrec_append_iff h.1 _ _).mpr
  exact Or.inr ⟨h,by norm_num [wordPrec_cons_iff]⟩

namespace RootedWord

open SuccessorTree
variable {A : Set Word} [Finite A] [Nonempty A]

theorem child_absolute (x : RootedWord A) (c : Letter) :
    (child x c).absolute = x.absolute ++ [c] := by
  simp [absolute,child,List.append_assoc]

theorem triple_absolute_child (x : RootedWord A) (c : Letter) :
    (tripleFun (child x c)).absolute = (tripleFun x).absolute ++ [c,c,c] := by
  change x.root.val ++ (tripleFun (child x c)).tail =
    (x.root.val ++ (tripleFun x).tail) ++ [c,c,c]
  rw [triple_child,List.append_assoc]

theorem triple_length (x : RootedWord A) :
    (tripleFun x).tail.length = 3*x.tail.length :=
  repeatThree_length _

theorem triple_prefix {x y : RootedWord A} (h : x ≤ y) :
    tripleFun x ≤ tripleFun y :=
  tripleMap.map_le_of_le h

theorem triple_coord_iff {l : Nat} (hl : ∀ a ∈ A, a.length = l)
    (x y : RootedWord A) (h : x.tail.length = y.tail.length) :
    coordLE (tripleFun x).absolute (tripleFun y).absolute ↔
      coordLE x.absolute y.absolute := by
  have h0 : x.absolute.length = y.absolute.length := by
    rw [absolute_length hl,absolute_length hl,h]
  have h1 : (tripleFun x).absolute.length = (tripleFun y).absolute.length := by
    rw [absolute_length hl,absolute_length hl,triple_length,triple_length,h]
  rw [coordLE_iff_wordDelta h0,coordLE_iff_wordDelta h1]
  exact iff_of_eq (congrArg (fun d : Nat => d = 0)
    ((triple_mem hl) y x h.symm))

theorem child_at_eq (x : RootedWord A) {r : Nat} (hr : r < x.tail.length) :
    child (cut x r) (letterAt x.tail r) = cut x (r+1) := by
  apply RootedWord.ext
  · rfl
  · change x.tail.take r ++ [letterAt x.tail r] = x.tail.take (r+1)
    rw [letterAt_get _ _ hr,List.take_append_getElem hr]

/-- Distinct sibling letters can be distinguished by a witness at the
first coordinate of the repeated block. -/
theorem sibling_witness (p : RootedWord A) (c d : Letter) (h : c.val < d.val) :
    ∃ w : RootedWord A, w.tail.length = 3*p.tail.length+1 ∧
      ((wordPrec (tripleFun (child p c)).absolute w.absolute ∧
        ¬ wordPrec (tripleFun (child p d)).absolute w.absolute) ∨
       (wordPrec w.absolute (tripleFun (child p d)).absolute ∧
        ¬ wordPrec w.absolute (tripleFun (child p c)).absolute)) := by
  fin_cases c <;> fin_cases d <;> norm_num at h
  all_goals
    first
    | refine ⟨child (tripleFun p) 2,by simp [child,triple_length],Or.inl ⟨?_,?_⟩⟩
      all_goals
        rw [triple_absolute_child,child_absolute,wordPrec_common_prefix]
        norm_num [wordPrec_cons_iff]
      done
    | refine ⟨child (tripleFun p) 0,by simp [child,triple_length],Or.inr ⟨?_,?_⟩⟩
      all_goals
        rw [triple_absolute_child,child_absolute,wordPrec_common_prefix]
        norm_num [wordPrec_cons_iff]

/-- The source comparison for two ordered siblings can be forced using
one further coordinate, regardless of the letters of the siblings. -/
theorem siblings_ordered_extensions (p : RootedWord A) (c d : Letter)
    (h : c.val ≤ d.val) :
    wordPrec (child (child p c) 0).absolute (child (child p d) 2).absolute := by
  rw [child_absolute (child p c) 0,child_absolute p c,
    child_absolute (child p d) 2,child_absolute p d,
    List.append_assoc,List.append_assoc,wordPrec_common_prefix]
  exact (wordPrec_cons_iff c d [0] [2]).mpr
    (Or.inr ⟨h,by norm_num [wordPrec_cons_iff]⟩)

/-- If a strict comparison is witnessed at a suffix coordinate r,
there is a word between the two triple images at relative level 3r+2. -/
theorem comparison_witness {l : Nat} (hl : ∀ a ∈ A, a.length = l)
    (u v : RootedWord A) {r : Nat}
    (hu : r < u.tail.length) (hv : r < v.tail.length)
    (hc : coordLE (cut u r).absolute (cut v r).absolute)
    (h0 : letterAt u.tail r = 0) (h2 : letterAt v.tail r = 2) :
    ∃ w : RootedWord A, w.tail.length = 3*r+2 ∧
      wordPrec (tripleFun u).absolute w.absolute ∧
      wordPrec w.absolute (tripleFun v).absolute := by
  let p := cut u r
  let q := cut v r
  let w := child (child (tripleFun p) 0) 2
  have hp : p.tail.length = r := cut_length u hu.le
  have hq : q.tail.length = r := cut_length v hv.le
  have hcoord : coordLE (tripleFun p).absolute (tripleFun q).absolute :=
    (triple_coord_iff hl p q (hp.trans hq.symm)).mpr hc
  have hpu : child p 0 ≤ u := by
    simpa only [p,h0] using child_prefix u hu
  have hqv : child q 2 ≤ v := by
    simpa only [q,h2] using child_prefix v hv
  refine ⟨w,by simp [w,child,triple_length,hp]; omega,?_ ,?_⟩
  · apply wordPrec_extend_prefix _ ((absolute_prefix hl _ _).mp (triple_prefix hpu))
      List.prefix_rfl
    change wordPrec (tripleFun (child p 0)).absolute
      (child (child (tripleFun p) 0) 2).absolute
    rw [triple_absolute_child,child_absolute,child_absolute,List.append_assoc,
      wordPrec_common_prefix]
    norm_num [wordPrec_cons_iff]
  · apply wordPrec_extend_prefix _ List.prefix_rfl
      ((absolute_prefix hl _ _).mp (triple_prefix hqv))
    change wordPrec (child (child (tripleFun p) 0) 2).absolute
      (tripleFun (child q 2)).absolute
    rw [child_absolute,child_absolute,List.append_assoc,triple_absolute_child,
      wordPrec_append_iff hcoord.1]
    exact Or.inr ⟨hcoord,by norm_num [wordPrec_cons_iff]⟩

/-- A backwards unit step in a compatible ordered pair has a short
one-sided comparison witness. It tests failure of coordinate order. -/
theorem inversion_witness {l : Nat} (hl : ∀ a ∈ A, a.length = l)
    (u v : RootedWord A) {r : Nat}
    (hu : r < u.tail.length) (hv : r < v.tail.length)
    (hn : ¬ wordPrec u.absolute v.absolute)
    (hletters : (letterAt u.tail r = 1 ∧ letterAt v.tail r = 0) ∨
      (letterAt u.tail r = 2 ∧ letterAt v.tail r = 1)) :
    ∃ w : RootedWord A, w.tail.length = 3*r+1 ∧
      ((wordPrec (tripleFun v).absolute w.absolute ∧
        ¬ wordPrec (tripleFun u).absolute w.absolute) ∨
       (wordPrec w.absolute (tripleFun u).absolute ∧
        ¬ wordPrec w.absolute (tripleFun v).absolute)) := by
  let p := cut u r
  let q := cut v r
  have hp : p.tail.length = r := cut_length u hu.le
  have hq : q.tail.length = r := cut_length v hv.le
  have hn' : ¬ wordPrec (tripleFun p).absolute (tripleFun q).absolute := by
    intro he
    apply hn
    exact wordPrec_extend_prefix ((triple_prec_iff hl p q).mp he)
      ((absolute_prefix hl _ _).mp (cut_le u r))
      ((absolute_prefix hl _ _).mp (cut_le v r))
  have hlen : (tripleFun p).absolute.length = (tripleFun q).absolute.length := by
    rw [absolute_length hl,absolute_length hl,triple_length,triple_length,hp,hq]
  rcases hletters with ⟨h1,h0⟩ | ⟨h2,h1⟩
  · let w := child (tripleFun q) 2
    have hqu : child q 0 ≤ v := by simpa only [q,h0] using child_prefix v hv
    have hpu : child p 1 ≤ u := by simpa only [p,h1] using child_prefix u hu
    have hpre := (absolute_prefix hl _ _).mp (triple_prefix hpu)
    refine ⟨w,by simp [w,child,triple_length,hq],Or.inl ⟨?_,?_⟩⟩
    · apply wordPrec_extend_prefix _ ((absolute_prefix hl _ _).mp (triple_prefix hqu))
        List.prefix_rfl
      change wordPrec (tripleFun (child q 0)).absolute (child (tripleFun q) 2).absolute
      rw [triple_absolute_child,child_absolute,wordPrec_common_prefix]
      norm_num [wordPrec_cons_iff]
    · intro he
      have hw : w.absolute.length ≤ (tripleFun (child p 1)).absolute.length := by
        rw [child_absolute,triple_absolute_child]
        simp only [List.length_append,List.length_singleton,List.length_cons,List.length_nil]
        omega
      have he' := (wordPrec_short_left hpre hw).mp he
      change wordPrec (tripleFun (child p 1)).absolute (child (tripleFun q) 2).absolute at he'
      rw [triple_absolute_child,child_absolute,wordPrec_append_iff hlen] at he'
      simpa [hn',wordPrec_cons_iff] using he'
  · let w := child (tripleFun p) 0
    have hpu : child p 2 ≤ u := by simpa only [p,h2] using child_prefix u hu
    have hqv : child q 1 ≤ v := by simpa only [q,h1] using child_prefix v hv
    have hpre := (absolute_prefix hl _ _).mp (triple_prefix hqv)
    refine ⟨w,by simp [w,child,triple_length,hp],Or.inr ⟨?_,?_⟩⟩
    · apply wordPrec_extend_prefix _ List.prefix_rfl
        ((absolute_prefix hl _ _).mp (triple_prefix hpu))
      change wordPrec (child (tripleFun p) 0).absolute (tripleFun (child p 2)).absolute
      rw [child_absolute,triple_absolute_child,wordPrec_common_prefix]
      norm_num [wordPrec_cons_iff]
    · intro he
      have hw : w.absolute.length ≤ (tripleFun (child q 1)).absolute.length := by
        rw [child_absolute,triple_absolute_child]
        simp only [List.length_append,List.length_singleton,List.length_cons,List.length_nil]
        omega
      have he' := (wordPrec_short_right hpre hw).mp he
      change wordPrec (child (tripleFun p) 0).absolute (tripleFun (child q 1)).absolute at he'
      rw [child_absolute,triple_absolute_child,wordPrec_append_iff hlen] at he'
      simpa [hn',wordPrec_cons_iff] using he'

end RootedWord
end PosetDiariesFatTrees
