import PosetDiariesFatTrees.TraceInteresting

/-! Compression on an interval with zero or one interesting
coordinate, followed by the global selected-cut induction. This is
pure word arithmetic, independent of the kind of the critical event. -/
namespace PosetDiariesFatTrees

theorem compression_constant_interval (S : Set Word) (l : Nat)
    (w : Word) (a m : Nat) (hla : l ≤ a) (hw : a+m ≤ w.length)
    (h : ∀ q, a ≤ q → q < a+m → ¬ Interesting S q) :
    relativeShape S l (w.take (a+m)) = relativeShape S l (w.take a) := by
  classical
  induction m with
  | zero => simp
  | succ m ih =>
    have he := ih (by omega) (fun q hq hq' => h q hq (by omega))
    have hn := h (a+m) (by omega) (by omega)
    have hl : (w.take (a+m)).length = a+m := by simp [show a+m ≤ w.length by omega]
    rw [show a+(m+1)=a+m+1 by omega,take_succ_letter w (by omega),
      relativeShape_append_letter,hl]
    simpa [hn,show ¬ a+m<l by omega] using he

theorem compression_one_interval (S : Set Word) (l : Nat)
    (w : Word) {a b q : Nat} (hla : l ≤ a) (haq : a ≤ q)
    (hqb : q < b) (hw : b ≤ w.length) (hi : Interesting S q)
    (hu : ∀ j, a ≤ j → j < b → Interesting S j → j = q) :
    relativeShape S l (w.take b) =
      relativeShape S l (w.take a) ++ [letterAt w q] := by
  classical
  have hleft := compression_constant_interval S l w a (q-a) hla (by omega)
    (fun j hja hjq hj => by have h := hu j hja (by omega) hj; omega)
  rw [show a+(q-a)=q by omega] at hleft
  have hright := compression_constant_interval S l w (q+1) (b-(q+1)) (by omega)
    (by omega) (fun j hqj hjb hj => by have h := hu j (by omega) (by omega) hj; omega)
  rw [show q+1+(b-(q+1))=b by omega] at hright
  rw [hright,take_succ_letter w (by omega),relativeShape_append_letter,
    show (w.take q).length = q by simp [show q ≤ w.length by omega]]
  simp [hi,hleft]

theorem relativeShape_root_prefix (S : Set Word) (l : Nat)
    (w : Word) (hw : w.length ≤ l) : relativeShape S l w = w := by
  classical
  rw [relativeShape_retained]
  have he : retained S l w.length = List.range w.length := by
    unfold retained
    apply List.filter_eq_self.mpr
    intro i hi
    exact decide_eq_true (Or.inl (lt_of_lt_of_le (List.mem_range.mp hi) hw))
  rw [he]
  apply List.ext_getElem (by simp)
  intro i hi hj
  rw [List.getElem_map,List.getElem_range]
  exact letterAt_get w i hj

/-- Exact compression from local correspondence of retained levels
and letters. The final leaf is treated as a leaf event at its own
length; the prefix up to it contains no retained coordinate after
the last selected cut. This applies to finite and infinite diaries. -/
theorem compression_of_selected_intervals
    (S T : Set Word) (l : Nat) (u v : Word) (N : Nat → Nat)
    (hN : N 0 = l) (hmono : StrictMono N)
    (hroot : u.take l = v.take l) (hlu : l ≤ u.length)
    (hb : N (u.length-l) ≤ v.length)
    (hinterval : ∀ i < u.length-l,
      (¬ Interesting S (l+i) →
        ∀ j, N i ≤ j → j < N (i+1) → ¬ Interesting T j) ∧
      (Interesting S (l+i) →
        ∃ q, N i ≤ q ∧ q < N (i+1) ∧ Interesting T q ∧
          (∀ j, N i ≤ j → j < N (i+1) → Interesting T j → j = q) ∧
          letterAt u (l+i) = letterAt v q))
    (hfinal : ∀ j, N (u.length-l) ≤ j → j < v.length → ¬ Interesting T j) :
    relativeShape S l u = relativeShape T l v := by
  classical
  let r := u.length-l
  have hpre : ∀ i ≤ r,
      relativeShape S l (u.take (l+i)) =
        relativeShape T l (v.take (N i)) := by
    intro i hi
    induction i with
    | zero =>
      rw [Nat.add_zero,hN]
      rw [relativeShape_root_prefix S l _ (by simp),relativeShape_root_prefix T l _ (by simp)]
      exact hroot
    | succ i ih =>
      have hir : i < r := by omega
      have hsu : l+i < u.length := by dsimp [r] at hir; omega
      have htv : N (i+1) ≤ v.length := (hmono.monotone hi).trans hb
      have hli : l ≤ N i := by
        have hh := hmono.monotone (Nat.zero_le i)
        rwa [hN] at hh
      have hp := ih hir.le
      rw [show l+(i+1)=l+i+1 by omega,take_succ_letter u hsu,
        relativeShape_append_letter,show (u.take (l+i)).length=l+i by simp [hsu.le]]
      by_cases hI : Interesting S (l+i)
      · obtain ⟨q,haq,hqb,hi,hu,hletter⟩ := (hinterval i hir).2 hI
        rw [compression_one_interval T l v hli haq hqb htv hi hu]
        simp [hI,hp,hletter]
      · have hle : N i ≤ N (i+1) := hmono.monotone (Nat.le_succ i)
        have heq : N i+(N (i+1)-N i)=N (i+1) := by omega
        have he := compression_constant_interval T l v (N i) (N (i+1)-N i)
          hli (by rw [heq]; exact htv)
          (fun q ha hq => (hinterval i hir).1 hI q ha (by rwa [heq] at hq))
        rw [show N i+(N (i+1)-N i)=N (i+1) by omega] at he
        rw [he]
        simpa [hI,show ¬ l+i<l by omega] using hp
  have he := hpre r le_rfl
  have hu : l+r = u.length := by dsimp [r]; omega
  rw [hu,List.take_of_length_le le_rfl] at he
  have hbr : N r ≤ v.length := hb
  have hsum : N r+(v.length-N r)=v.length := by omega
  have hfinish := compression_constant_interval T l v (N r) (v.length-N r)
    (by have hh := hmono.monotone (Nat.zero_le r); rw [hN] at hh; exact hh)
    (by rw [hsum]) (fun q hq hq' => hfinal q hq (by rwa [hsum] at hq'))
  rw [hsum,List.take_of_length_le le_rfl] at hfinish
  exact he.trans hfinish.symm

end PosetDiariesFatTrees
