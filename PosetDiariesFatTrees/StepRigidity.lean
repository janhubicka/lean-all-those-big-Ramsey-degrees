import PosetDiariesFatTrees.StepTransport
import PosetDiariesFatTrees.SourceBoundary
import PosetDiariesFatTrees.CompressionDistance

/-! A literal nonboring diary transition is determined by the two
level structures and their commuting parent maps. In particular these
data determine the letter of every surviving child. -/
namespace PosetDiariesFatTrees

theorem take_level_snoc {n : Nat} {u : Word} (hu : u.length = n) (c : Letter) :
    (u ++ [c]).take n = u := by
  rw [← hu, List.take_append_of_le_length le_rfl, List.take_of_length_le le_rfl]

theorem level_child_eq {S : Set Word} {n : Nat} (x : level S (n+1)) :
    x.val = (levelParent S n x).val ++ [letterAt x.val n] := by
  have h := take_succ_letter x.val (show n < x.val.length by rw [x.property.2]; omega)
  rw [List.take_of_length_le (le_of_eq x.property.2)] at h
  exact h

theorem parent_of_snoc {S : Set Word} {n : Nat}
    (u : level S n) (c : Letter) (h : u.val ++ [c] ∈ level S (n+1)) :
    levelParent S n (⟨u.val ++ [c],h⟩ : level S (n+1)) = u :=
  Subtype.ext (take_level_snoc u.property.2 c)

theorem last_of_child_eq {S : Set Word} {n : Nat} (x : level S (n+1))
    (a : Letter) (h : x.val = (levelParent S n x).val ++ [a]) :
    letterAt x.val n = a := by
  rw [h]
  have he := letterAt_append_singleton (levelParent S n x).val a
  simpa only [(levelParent S n x).property.2] using he

theorem lexLT_snoc_same {u : Word} {a b : Letter} (h : a.val < b.val) :
    lexLT (u ++ [a]) (u ++ [b]) := by
  apply lexLT_of_witness (i := u.length) (by simp) (by simp)
  · change (letterAt (u ++ [a]) u.length).val <
      (letterAt (u ++ [b]) u.length).val
    rwa [letterAt_append_singleton,letterAt_append_singleton]
  · intro j hj
    rw [coord_append_left _ _ hj,coord_append_left _ _ hj]

theorem split_child_label {S : Set Word} {n : Nat} {w : Word}
    (hw : w ∈ level S n)
    (he : level S (n+1) = appendBy (level S n \ {w}) (splitLetter w) ∪
      {w ++ [1], w ++ [2]}) (x : level S (n+1)) :
    SplitLabel w (levelParent S n x).val (letterAt x.val n) := by
  obtain ⟨a,ha,hx⟩ := split_child_data hw he x
  rw [last_of_child_eq x a hx]
  exact ha

theorem splitLabel_off {w u : Word} {a : Letter}
    (h : SplitLabel w u a) (hne : u ≠ w) : a = splitLetter w u := by
  rcases h with ⟨he,_⟩ | ⟨_,he⟩
  · exact False.elim (hne he)
  · exact he

theorem split_parent_of_two {S : Set Word} {n : Nat} {w : Word}
    (hw : w ∈ level S n)
    (he : level S (n+1) = appendBy (level S n \ {w}) (splitLetter w) ∪
      {w ++ [1],w ++ [2]})
    (x y : level S (n+1)) (hp : levelParent S n x = levelParent S n y)
    (hne : x ≠ y) : (levelParent S n x).val = w := by
  by_contra hn
  have hx := splitLabel_off (split_child_label hw he x) hn
  have hy := splitLabel_off (split_child_label hw he y)
    (by rw [← hp]; exact hn)
  rw [hp] at hx
  apply hne
  apply Subtype.ext
  rw [level_child_eq x,level_child_eq y,hp,hx,hy]

theorem split_ordered_siblings {S : Set Word} {n : Nat} {w : Word}
    (hw : w ∈ level S n)
    (he : level S (n+1) = appendBy (level S n \ {w}) (splitLetter w) ∪
      {w ++ [1],w ++ [2]})
    (x y : level S (n+1)) (hp : levelParent S n x = levelParent S n y)
    (hlex : lexLT x.val y.val) :
    letterAt x.val n = 1 ∧ letterAt y.val n = 2 := by
  have hx := level_child_eq x
  have hy := level_child_eq y
  rw [hp] at hx
  rcases splitLabel_letters (split_child_label hw he x) with h1 | h1 <;>
    rcases splitLabel_letters (split_child_label hw he y) with h2 | h2
  · exfalso
    apply lexLT_ne hlex
    rw [hx,hy,h1,h2]
  · exact ⟨h1,h2⟩
  · exfalso
    apply lexLT_asymm hlex
    rw [hy,hx,h1,h2]
    exact lexLT_snoc_same (by decide)
  · exfalso
    apply lexLT_ne hlex
    rw [hx,hy,h1,h2]

theorem split_step_letters {S T : Set Word} {n m : Nat}
    (e : LevelIso (level S n) (level T m))
    (f : LevelIso (level S (n+1)) (level T (m+1)))
    (hcomm : ∀ x, levelParent T m (f.equiv x) = e.equiv (levelParent S n x))
    (hs : splitEvent (level S n) (level S (n+1)))
    (ht : splitEvent (level T m) (level T (m+1))) :
    ∀ x, letterAt x.val n = letterAt (f.equiv x).val m := by
  obtain ⟨w,hw,he⟩ := hs
  obtain ⟨v,hv,he'⟩ := ht
  let W : level S n := ⟨w,hw⟩
  let V : level T m := ⟨v,hv⟩
  let x1 : level S (n+1) := ⟨w ++ [1],he.ge (Or.inr (by simp))⟩
  let x2 : level S (n+1) := ⟨w ++ [2],he.ge (Or.inr (by simp))⟩
  have hp1 : levelParent S n x1 = W := parent_of_snoc W 1 x1.property
  have hp2 : levelParent S n x2 = W := parent_of_snoc W 2 x2.property
  have hlex : lexLT x1.val x2.val := lexLT_snoc_same (by decide)
  have hlex' := (f.lex_iff x1 x2).mp hlex
  have hpar : levelParent T m (f.equiv x1) = levelParent T m (f.equiv x2) := by
    rw [hcomm,hcomm,hp1,hp2]
  have hW : e.equiv W = V := by
    apply Subtype.ext
    have h := split_parent_of_two hv he' (f.equiv x1) (f.equiv x2) hpar
      (fun hh => lexLT_ne hlex' (congrArg Subtype.val hh))
    rw [hcomm,hp1] at h
    exact h
  have hletters := split_ordered_siblings hv he' (f.equiv x1) (f.equiv x2) hpar hlex'
  intro x
  by_cases h : levelParent S n x = W
  · have hx := splitLabel_letters (split_child_label hw he x)
    rcases hx with hx | hx
    · have heq : x = x1 := by
        apply Subtype.ext
        rw [level_child_eq x,h,hx]
      rw [heq,hletters.1]
      exact last_of_child_eq x1 1 (by rw [hp1])
    · have heq : x = x2 := by
        apply Subtype.ext
        rw [level_child_eq x,h,hx]
      rw [heq,hletters.2]
      exact last_of_child_eq x2 2 (by rw [hp2])
  · have hsrc : (levelParent S n x).val ≠ w :=
      fun heq => h (Subtype.ext heq)
    have htgt : (levelParent T m (f.equiv x)).val ≠ v := by
      intro heq
      have heq' : levelParent T m (f.equiv x) = V := Subtype.ext heq
      rw [hcomm,← hW] at heq'
      exact h (e.equiv.injective heq')
    rw [splitLabel_off (split_child_label hw he x) hsrc,
      splitLabel_off (split_child_label hv he' (f.equiv x)) htgt,hcomm]
    change splitLetter W.val (levelParent S n x).val =
      splitLetter V.val (e.equiv (levelParent S n x)).val
    rw [← hW]
    exact (e.splitLetter_eq W (levelParent S n x)).symm

noncomputable def relationLetter (b : Bool) (v w : Word) : Word → Letter :=
  if b then precLetter v w else perpLetter v w

/-- Data read from a single relation transition, including the unique
newly resolved child pair and the directed distance distinguishing its kind. -/
structure RelationStepData (S : Set Word) (n : Nat) where
  isPrec : Bool
  left : level S n
  right : level S n
  children : level S (n+1) = appendBy (level S n)
    (relationLetter isPrec left.val right.val)
  pair : level S (n+1) × level S (n+1)
  pair_mem : pair ∈ boundaryNew S n (n+1)
  left_parent : levelParent S n pair.1 = left
  right_parent : levelParent S n pair.2 = right
  unique_pair : (boundaryNew S n (n+1)).Subsingleton
  distance : wordDelta pair.1.val pair.2.val = if isPrec then 2 else 1

theorem relationStepData_of_labels_kind {S : Set Word} {n : Nat}
    (hc : PairwiseCompatible S) (b : Bool) (v w : level S n)
    (hlex : lexLT v.val w.val) (hn : ¬ related v.val w.val)
    (he : level S (n+1) = appendBy (level S n) (relationLetter b v.val w.val))
    (hsub : (boundaryNew S n (n+1)).Subsingleton)
    (hlabels : if b then
      relationLetter b v.val w.val v.val = 0 ∧ relationLetter b v.val w.val w.val = 2
      else relationLetter b v.val w.val v.val = 2 ∧ relationLetter b v.val w.val w.val = 1) :
    ∃ d : RelationStepData S n, d.isPrec = b := by
  let L := relationLetter b v.val w.val
  let x : level S (n+1) := ⟨v.val ++ [L v.val],he.ge ⟨v.val,v.property,rfl⟩⟩
  let y : level S (n+1) := ⟨w.val ++ [L w.val],he.ge ⟨w.val,w.property,rfl⟩⟩
  have hl := v.property.2.trans w.property.2.symm
  have ⟨hd,hr⟩ := unrelated_distances hl hlex
    (compatible_level hc n v.val v.property w.val w.property hlex) hn
  have hp : (x,y) ∈ boundaryNew S n (n+1) := by
    refine ⟨lexLT_extend_prefix hl hlex (List.prefix_append _ _) (List.prefix_append _ _),?_,?_⟩
    · change ¬ Resolved ((v.val ++ [L v.val]).take n) ((w.val ++ [L w.val]).take n)
      rw [take_level_snoc v.property.2,take_level_snoc w.property.2]
      simp [Resolved,hd,hr]
    · change Resolved (v.val ++ [L v.val]) (w.val ++ [L w.val])
      rw [Resolved,wordDelta_append_letter hl,wordDelta_append_letter hl.symm,hd,hr]
      change (if b then L v.val = 0 ∧ L w.val = 2 else
        L v.val = 2 ∧ L w.val = 1) at hlabels
      cases b <;> simp at hlabels <;> rw [hlabels.1,hlabels.2] <;> norm_num
  refine ⟨⟨b,v,w,he,(x,y),hp,parent_of_snoc v _ x.property,
    parent_of_snoc w _ y.property,hsub,?_⟩,rfl⟩
  change wordDelta (v.val ++ [L v.val]) (w.val ++ [L w.val]) = _
  rw [wordDelta_append_letter hl,hd]
  change (if b then L v.val = 0 ∧ L w.val = 2 else
    L v.val = 2 ∧ L w.val = 1) at hlabels
  cases b <;> simp at hlabels <;> rw [hlabels.1,hlabels.2] <;> norm_num


theorem relationStepData_of_labels {S : Set Word} {n : Nat}
    (hc : PairwiseCompatible S) (b : Bool) (v w : level S n)
    (hlex : lexLT v.val w.val) (hn : ¬ related v.val w.val)
    (he : level S (n+1) = appendBy (level S n) (relationLetter b v.val w.val))
    (hsub : (boundaryNew S n (n+1)).Subsingleton)
    (hlabels : if b then
      relationLetter b v.val w.val v.val = 0 ∧ relationLetter b v.val w.val w.val = 2
      else relationLetter b v.val w.val v.val = 2 ∧ relationLetter b v.val w.val w.val = 1) :
    Nonempty (RelationStepData S n) := by
  obtain ⟨d,_⟩ := relationStepData_of_labels_kind hc b v w hlex hn he hsub hlabels
  exact ⟨d⟩

theorem relationStepData_of_event {S : Set Word} {n : Nat}
    (hc : PairwiseCompatible S) (h : RelationAt S n) :
    Nonempty (RelationStepData S n) := by
  classical
  rcases h with h | h
  · have hu := boundaryNew_perp_subsingleton hc h
    obtain ⟨v,hv,w,hw,hlex,hn,_,he⟩ := h
    apply relationStepData_of_labels hc false ⟨v,hv⟩ ⟨w,hw⟩ hlex hn he hu
    have hvv : ¬ lexLT v v := fun h => lexLT_ne h rfl
    have hne := lexLT_ne hlex
    simp [relationLetter,perpLetter,hvv,hne]
  · have hu := boundaryNew_prec_subsingleton hc h
    obtain ⟨v,hv,w,hw,hlex,hn,_,_,he⟩ := h
    apply relationStepData_of_labels hc true ⟨v,hv⟩ ⟨w,hw⟩ hlex hn he hu
    have hvv : ¬ lexLT v v := fun h => lexLT_ne h rfl
    have hww : ¬ lexLT w w := fun h => lexLT_ne h rfl
    have hwv := lexLT_asymm hlex
    have hne := lexLT_ne hlex
    simp [relationLetter,precLetter,hvv,hww,hwv,hne.symm]

theorem relation_step_letters {S T : Set Word} {n m : Nat}
    (hc : PairwiseCompatible S) (hc' : PairwiseCompatible T)
    (e : LevelIso (level S n) (level T m))
    (f : LevelIso (level S (n+1)) (level T (m+1)))
    (hcomm : ∀ x, levelParent T m (f.equiv x) = e.equiv (levelParent S n x))
    (hs : RelationAt S n) (ht : RelationAt T m) :
    ∀ x, letterAt x.val n = letterAt (f.equiv x).val m := by
  obtain ⟨d⟩ := relationStepData_of_event hc hs
  obtain ⟨d'⟩ := relationStepData_of_event hc' ht
  have hbij := boundaryNew_equiv (Nat.le_succ n) (Nat.le_succ m)
    hc hc' e f hcomm
  have hp := d'.unique_pair (hbij.1 d.pair_mem) d'.pair_mem
  have hp1 : f.equiv d.pair.1 = d'.pair.1 := congrArg Prod.fst hp
  have hp2 : f.equiv d.pair.2 = d'.pair.2 := congrArg Prod.snd hp
  have hd := f.distance (fun u hu => hu.2) (fun u hu => hu.2)
    (compatible_level hc (n+1)) (compatible_level hc' (m+1)) d.pair.1 d.pair.2
  rw [hp1,hp2,d'.distance,d.distance] at hd
  have hk : d.isPrec = d'.isPrec := by
    cases h1 : d.isPrec <;> cases h2 : d'.isPrec <;> simp [h1,h2] at hd ⊢
  have hv := hcomm d.pair.1
  rw [hp1,d'.left_parent,d.left_parent] at hv
  have hw := hcomm d.pair.2
  rw [hp2,d'.right_parent,d.right_parent] at hw
  intro x
  have h1 := last_of_child_eq x _ (appendBy_child_data d.children x)
  have h2 := last_of_child_eq (f.equiv x) _ (appendBy_child_data d'.children (f.equiv x))
  rw [h1,h2,← hk]
  change relationLetter d.isPrec d.left.val d.right.val (levelParent S n x).val =
    relationLetter d.isPrec d'.left.val d'.right.val (levelParent T m (f.equiv x)).val
  rw [hv,hw,hcomm]
  cases h : d.isPrec
  · simpa [relationLetter,h] using (e.perpLetter_eq d.left d.right (levelParent S n x)).symm
  · simpa [relationLetter,h] using (e.precLetter_eq d.left d.right (levelParent S n x)).symm

/-- Both steps are known to be actual diary events. Cardinalities
separate leaf and split steps from relation steps. The remaining
relation kind and its designated vertices are read from the unique
newly resolved pair, not assumed to be preserved. -/
theorem diary_step_letters {S T : Set Word} {n m : Nat}
    (hc : PairwiseCompatible S) (hc' : PairwiseCompatible T)
    (e : LevelIso (level S n) (level T m))
    (f : LevelIso (level S (n+1)) (level T (m+1)))
    (hcomm : ∀ x, levelParent T m (f.equiv x) = e.equiv (levelParent S n x))
    (k k' : DiaryEvent) (hs : k.holds (level S n) (level S (n+1)))
    (ht : k'.holds (level T m) (level T (m+1))) :
    ∀ x, letterAt x.val n = letterAt (f.equiv x).val m := by
  have h1 := traceStep_card (show traceStep S n (some k) from hs)
  have h2 := traceStep_card (show traceStep T m (some k') from ht)
  have hl := Set.ncard_congr' e.equiv
  have hr := Set.ncard_congr' f.equiv
  rw [← hl,← hr] at h2
  cases k <;> cases k' <;> simp [eventWeight] at h1 h2 <;> try omega
  · intro x
    obtain ⟨_,_,_,he⟩ := hs
    obtain ⟨_,_,_,he'⟩ := ht
    rw [last_of_child_eq x 1 (leaf_child_eq he x),
      last_of_child_eq (f.equiv x) 1 (leaf_child_eq he' (f.equiv x))]
  · exact split_step_letters e f hcomm hs ht
  · exact relation_step_letters hc hc' e f hcomm (Or.inl hs) (Or.inl ht)
  · exact relation_step_letters hc hc' e f hcomm (Or.inl hs) (Or.inr ht)
  · exact relation_step_letters hc hc' e f hcomm (Or.inr hs) (Or.inl ht)
  · exact relation_step_letters hc hc' e f hcomm (Or.inr hs) (Or.inr ht)

end PosetDiariesFatTrees
