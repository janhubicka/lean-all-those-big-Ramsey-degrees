import PosetDiariesFatTrees.EventLabelTransport

/-! Transport of literal diary transitions by a level isomorphism
preserving the possible letters of each parent. No relation-counting
hypothesis is needed: this is used at actual copied coordinates. -/
namespace PosetDiariesFatTrees

def childrenBy {B : Set Word} (P : B → Letter → Prop) : Set Word :=
  {w | ∃ x : B, ∃ c : Letter, P x c ∧ x.val ++ [c] = w}

theorem childrenBy_mem {B : Set Word} {n : Nat}
    (hB : ∀ w ∈ B, w.length = n) (P : B → Letter → Prop)
    (x : B) (c : Letter) :
    x.val ++ [c] ∈ childrenBy P ↔ P x c := by
  constructor
  · rintro ⟨y,d,hy,h⟩
    obtain ⟨h1,h2⟩ := List.append_inj h ((hB y.val y.property).trans (hB x.val x.property).symm)
    have hxy : y = x := Subtype.ext h1
    have hdc : d = c := List.singleton_inj.mp h2
    simpa only [hxy,hdc] using hy
  · intro h
    exact ⟨x,c,h,rfl⟩

theorem childrenBy_leaf {B : Set Word} (w : B) :
    childrenBy (fun x c => x ≠ w ∧ c = 1) =
      appendBy (B \ {w.val}) (fun _ => 1) := by
  ext z
  constructor
  · rintro ⟨x,c,⟨hx,rfl⟩,rfl⟩
    exact ⟨x.val,⟨x.property,fun h => hx (Subtype.ext (Set.mem_singleton_iff.mp h))⟩,rfl⟩
  · rintro ⟨x,⟨hx,hn⟩,rfl⟩
    exact ⟨⟨x,hx⟩,1,⟨fun h => hn (Set.mem_singleton_iff.mpr (congrArg Subtype.val h)),rfl⟩,rfl⟩

theorem childrenBy_append {B : Set Word} (f : Word → Letter) :
    childrenBy (fun x : B => fun c => c = f x.val) = appendBy B f := by
  ext z
  constructor
  · rintro ⟨x,c,rfl,rfl⟩
    exact ⟨x.val,x.property,rfl⟩
  · rintro ⟨x,hx,rfl⟩
    exact ⟨⟨x,hx⟩,f x,rfl,rfl⟩

theorem childrenBy_split {B : Set Word} (w : B) :
    childrenBy (fun x c => (x = w ∧ (c = 1 ∨ c = 2)) ∨
      (x ≠ w ∧ c = splitLetter w.val x.val)) =
      appendBy (B \ {w.val}) (splitLetter w.val) ∪ {w.val ++ [1],w.val ++ [2]} := by
  ext z
  constructor
  · rintro ⟨x,c,h,rfl⟩
    rcases h with ⟨rfl,rfl | rfl⟩ | ⟨hx,rfl⟩
    · exact Or.inr (by simp)
    · exact Or.inr (by simp)
    · exact Or.inl ⟨x.val,⟨x.property,fun h => hx (Subtype.ext (Set.mem_singleton_iff.mp h))⟩,rfl⟩
  · intro hz
    rcases hz with ⟨x,⟨hx,hn⟩,rfl⟩ | hz
    · exact ⟨⟨x,hx⟩,splitLetter w.val x,Or.inr ⟨fun h =>
        hn (Set.mem_singleton_iff.mpr (congrArg Subtype.val h)),rfl⟩,rfl⟩
    · rcases Set.mem_insert_iff.mp hz with he | he
      · exact ⟨w,1,Or.inl ⟨rfl,Or.inl rfl⟩,he.symm⟩
      · exact ⟨w,2,Or.inl ⟨rfl,Or.inr rfl⟩,(Set.mem_singleton_iff.mp he).symm⟩

theorem level_eq_childrenBy (S : Set Word) (n : Nat) :
    level S (n+1) = childrenBy (fun x : level S n => fun c => x.val ++ [c] ∈ level S (n+1)) := by
  ext w
  constructor
  · intro hw
    let x : level S n := levelParent S n ⟨w,hw⟩
    have h : n < w.length := by rw [hw.2]; omega
    have hlast := List.take_append_getElem h
    have htake : w.take (n+1) = w := List.take_of_length_le hw.2.le
    rw [htake] at hlast
    have he : x.val ++ [letterAt w n] = w := by
      change w.take n ++ [letterAt w n] = w
      rw [letterAt_get w n h]
      exact hlast
    have hm : x.val ++ [letterAt w n] ∈ level S (n+1) := by
      rw [he]
      exact hw
    exact ⟨x,letterAt w n,hm,he⟩
  · rintro ⟨x,c,h,rfl⟩
    exact h

namespace LevelIso

/-- All child letters, not just the parent map, are preserved. -/
def RespectsChildren {S T : Set Word} {n m : Nat}
    (e : LevelIso (level S n) (level T m)) : Prop :=
  ∀ (x : level S n) (c : Letter),
    x.val ++ [c] ∈ level S (n+1) ↔
      (e.equiv x).val ++ [c] ∈ level T (m+1)

theorem transport_children {S T : Set Word} {n m : Nat}
    (e : LevelIso (level S n) (level T m)) (h : e.RespectsChildren)
    (P : level S n → Letter → Prop) (Q : level T m → Letter → Prop)
    (hP : ∀ x c, P x c ↔ Q (e.equiv x) c)
    (hs : level S (n+1) = childrenBy P) :
    level T (m+1) = childrenBy Q := by
  have hf (x : level S n) (c : Letter) :
      (e.equiv x).val ++ [c] ∈ level T (m+1) ↔ Q (e.equiv x) c := by
    rw [← h x c]
    have hsub : x.val ++ [c] ∈ level S (n+1) ↔ x.val ++ [c] ∈ childrenBy P := by
      exact ⟨fun h => hs.le h,fun h => hs.ge h⟩
    exact hsub.trans ((childrenBy_mem (fun _ hu => hu.2) P x c).trans (hP x c))
  rw [level_eq_childrenBy T m]
  ext w
  constructor
  · rintro ⟨x,c,hx,rfl⟩
    let y := e.equiv.symm x
    have hy : e.equiv y = x := e.equiv.apply_symm_apply x
    have hq := (hf y c).mp (by rwa [hy])
    rw [hy] at hq
    exact ⟨x,c,hq,rfl⟩
  · rintro ⟨x,c,hx,rfl⟩
    let y := e.equiv.symm x
    have hy : e.equiv y = x := e.equiv.apply_symm_apply x
    have hq := (hf y c).mpr (by rwa [hy])
    rw [hy] at hq
    exact ⟨x,c,hq,rfl⟩

theorem transport_leaf {S T : Set Word} {n m : Nat}
    (e : LevelIso (level S n) (level T m)) (h : e.RespectsChildren)
    (hs : leafEvent (level S n) (level S (n+1))) :
    leafEvent (level T m) (level T (m+1)) := by
  obtain ⟨w,hw,hr,he⟩ := hs
  let W : level S n := ⟨w,hw⟩
  let W' := e.equiv W
  refine ⟨W'.val,W'.property,?_,?_⟩
  · intro u hu hne
    let U := e.equiv.symm (⟨u,hu⟩ : level T m)
    have heq : e.equiv U = (⟨u,hu⟩ : level T m) := e.equiv.apply_symm_apply _
    have hn : U.val ≠ w := by
      intro hh
      have h' : U = W := Subtype.ext hh
      apply hne
      exact congrArg Subtype.val (heq.symm.trans (congrArg e.equiv h'))
    have hh := (e.related_iff W U).mp (hr U.val U.property hn)
    simpa only [heq] using hh
  · rw [← childrenBy_leaf W']
    apply e.transport_children h (fun x c => x ≠ W ∧ c = 1)
      (fun x c => x ≠ W' ∧ c = 1)
    · intro x c
      change (x ≠ W ∧ c = 1) ↔ (e.equiv x ≠ e.equiv W ∧ c = 1)
      have heq : e.equiv x = e.equiv W ↔ x = W :=
        ⟨fun h => e.equiv.injective h,fun h => congrArg e.equiv h⟩
      exact and_congr (not_congr heq.symm) Iff.rfl
    · rw [childrenBy_leaf W]
      exact he

theorem transport_split {S T : Set Word} {n m : Nat}
    (e : LevelIso (level S n) (level T m)) (h : e.RespectsChildren)
    (hs : splitEvent (level S n) (level S (n+1))) :
    splitEvent (level T m) (level T (m+1)) := by
  obtain ⟨w,hw,he⟩ := hs
  let W : level S n := ⟨w,hw⟩
  let W' := e.equiv W
  refine ⟨W'.val,W'.property,?_⟩
  rw [← childrenBy_split W']
  apply e.transport_children h (fun x c => (x = W ∧ (c=1 ∨ c=2)) ∨
    (x ≠ W ∧ c = splitLetter W.val x.val)) _
  · intro x c
    change ((x = W ∧ (c=1 ∨ c=2)) ∨ (x ≠ W ∧ c = splitLetter W.val x.val)) ↔
      ((e.equiv x = e.equiv W ∧ (c=1 ∨ c=2)) ∨
        (e.equiv x ≠ e.equiv W ∧ c = splitLetter (e.equiv W).val (e.equiv x).val))
    have heq : e.equiv x = e.equiv W ↔ x = W :=
      ⟨fun h => e.equiv.injective h,fun h => congrArg e.equiv h⟩
    rw [e.splitLetter_eq W x]
    exact or_congr (and_congr heq.symm Iff.rfl)
      (and_congr (not_congr heq.symm) Iff.rfl)
  · rw [childrenBy_split W]
    exact he

theorem transport_newPerp {S T : Set Word} {n m : Nat}
    (e : LevelIso (level S n) (level T m)) (h : e.RespectsChildren)
    (hs : newPerpEvent (level S n) (level S (n+1))) :
    newPerpEvent (level T m) (level T (m+1)) := by
  obtain ⟨v,hv,w,hw,hlex,hn,hmid,he⟩ := hs
  let V : level S n := ⟨v,hv⟩
  let W : level S n := ⟨w,hw⟩
  refine ⟨(e.equiv V).val,(e.equiv V).property,(e.equiv W).val,(e.equiv W).property,
    (e.lex_iff V W).mp hlex,fun h => hn ((e.related_iff V W).mpr h),?_,?_⟩
  · intro u hu hvu huw
    let U := e.equiv.symm (⟨u,hu⟩ : level T m)
    have heq : e.equiv U = (⟨u,hu⟩ : level T m) := e.equiv.apply_symm_apply _
    have h1 : lexLT V.val U.val := (e.lex_iff V U).mpr (by rwa [heq])
    have h2 : lexLT U.val W.val := (e.lex_iff U W).mpr (by rwa [heq])
    rcases hmid U.val U.property h1 h2 with hp | hp
    · exact Or.inl (by have hh := (e.perp_iff U V).mp hp; rwa [heq] at hh)
    · exact Or.inr (by have hh := (e.perp_iff U W).mp hp; rwa [heq] at hh)
  · rw [← childrenBy_append]
    apply e.transport_children h (fun x c => c = perpLetter V.val W.val x.val) _
    · intro x c
      rw [e.perpLetter_eq V W x]
    · rw [childrenBy_append]
      exact he

theorem transport_newPrec {S T : Set Word} {n m : Nat}
    (e : LevelIso (level S n) (level T m)) (h : e.RespectsChildren)
    (hs : newPrecEvent (level S n) (level S (n+1))) :
    newPrecEvent (level T m) (level T (m+1)) := by
  obtain ⟨v,hv,w,hw,hlex,hn,hleft,hright,he⟩ := hs
  let V : level S n := ⟨v,hv⟩
  let W : level S n := ⟨w,hw⟩
  refine ⟨(e.equiv V).val,(e.equiv V).property,(e.equiv W).val,(e.equiv W).property,
    (e.lex_iff V W).mp hlex,fun h => hn ((e.related_iff V W).mpr h),?_,?_,?_⟩
  · intro u hu huv
    let U := e.equiv.symm (⟨u,hu⟩ : level T m)
    have heq : e.equiv U = (⟨u,hu⟩ : level T m) := e.equiv.apply_symm_apply _
    have h1 : lexLT U.val V.val := (e.lex_iff U V).mpr (by rwa [heq])
    rcases hleft U.val U.property h1 with hp | hp
    · exact Or.inl (by have hh := (e.wordLE_iff U W).mp hp; rwa [heq] at hh)
    · exact Or.inr (by have hh := (e.perp_iff U V).mp hp; rwa [heq] at hh)
  · intro u hu hwu
    let U := e.equiv.symm (⟨u,hu⟩ : level T m)
    have heq : e.equiv U = (⟨u,hu⟩ : level T m) := e.equiv.apply_symm_apply _
    have h1 : lexLT W.val U.val := (e.lex_iff W U).mpr (by rwa [heq])
    rcases hright U.val U.property h1 with hp | hp
    · exact Or.inl (by have hh := (e.wordLE_iff V U).mp hp; rwa [heq] at hh)
    · exact Or.inr (by have hh := (e.perp_iff W U).mp hp; rwa [heq] at hh)
  · rw [← childrenBy_append]
    apply e.transport_children h (fun x c => c = precLetter V.val W.val x.val) _
    · intro x c
      rw [e.precLetter_eq V W x]
    · rw [childrenBy_append]
      exact he

/-- Every literal diary transition is invariant under a level
isomorphism preserving the parent/letter incidence. -/
theorem transport_event {S T : Set Word} {n m : Nat}
    (e : LevelIso (level S n) (level T m)) (h : e.RespectsChildren)
    (k : DiaryEvent) (hs : k.holds (level S n) (level S (n+1))) :
    k.holds (level T m) (level T (m+1)) := by
  cases k with
  | leaf => exact e.transport_leaf h hs
  | split => exact e.transport_split h hs
  | newPerp => exact e.transport_newPerp h hs
  | newPrec => exact e.transport_newPrec h hs

end LevelIso
end PosetDiariesFatTrees
