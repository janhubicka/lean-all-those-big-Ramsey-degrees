import PosetDiariesFatTrees.FatComposition
import PosetDiariesFatTrees.InsertionDescription
import PosetDiariesFatTrees.BlockInsertion
import Mathlib.Data.List.Induction

/-! Select aligned rows for the concrete isometric monoid, using the
finite block interpolation theorem. Both fat reduction and equality
of the associated maps are in the conclusion. -/
namespace PosetDiariesFatTrees.RootedWord

open SuccessorTree SuccessorTree.SMTree

variable {A : Set Word} [Finite A] [Nonempty A]

theorem wordDelta_separates {u v : Word} (hlen : u.length = v.length)
    (h : wordDelta u v = 0) (h' : wordDelta v u = 0) : u = v := by
  apply List.ext_getElem hlen
  intro i hi hj
  apply Fin.ext
  rw [← coord_get u i hi, ← coord_get v i hj]
  have hd := wordDelta_coordinate (u := u) (v := v) hi hj
  have hd' := wordDelta_coordinate (u := v) (v := u) hj hi
  omega

theorem imageHeight_eq_levelMap (H : SMTree (sTree (R := A)))
    (K : MMap H) (r : Nat) : imageHeight K.map r = H.levelMap K.map r := by
  have h := levelMap_tail_eq H K (levelNode (A := A) r)
  rw [levelNode_length] at h
  exact h.symm

theorem compositionCuts_prior (H : SMTree (sTree (R := A)))
    (K : MMap H) (r i : Nat) (hi : i < r) :
    H.levelMap K.map i < compositionCuts H K r := by
  cases r with
  | zero => omega
  | succ r =>
    rw [compositionCuts_succ]
    have h := (H.levelMap_strictMono K.map).monotone (show i ≤ r by omega)
    omega

theorem partialMap_child_above (H : SMTree (sTree (R := A)))
    (U : FatTree H) (a : Nat) (x : RootedWord A)
    (hx : a ≤ x.tail.length) (c : Letter) :
    FatTree.partialMap H U a (child x c) =
      child (FatTree.partialMap H U a x) c := by
  apply map_child_eq_of_length H
  rw [← levelMap_tail_eq H, ← levelMap_tail_eq H, child_length]
  let d := x.tail.length-a
  have he : x.tail.length = a+d := by dsimp [d]; omega
  rw [he,show a+d+1=a+(d+1) by omega,
    FatTree.partialMap_level_tail H U a (d+1),
    FatTree.partialMap_level_tail H U a d]
  omega

def appendTail (x : RootedWord A) (w : Word) : RootedWord A :=
  ⟨x.root,x.tail ++ w⟩

theorem partialMap_appendTail (H : SMTree (sTree (R := A)))
    (U : FatTree H) (a : Nat) (x : RootedWord A)
    (hx : a ≤ x.tail.length) (w : Word) :
    FatTree.partialMap H U a (appendTail x w) =
      appendTail (FatTree.partialMap H U a x) w := by
  induction w using List.reverseRecOn with
  | nil => simp [appendTail]
  | append_singleton w c ih =>
    have h1 : appendTail x (w ++ [c]) = child (appendTail x w) c := by
      simp [appendTail,child,List.append_assoc]
    have h2 : appendTail (FatTree.partialMap H U a x) (w ++ [c]) =
        child (appendTail (FatTree.partialMap H U a x) w) c := by
      simp [appendTail,child,List.append_assoc]
    rw [h1,h2,partialMap_child_above H U a (appendTail x w) (by
      change a ≤ (x.tail ++ w).length
      simp only [List.length_append]
      omega),ih]

section Concrete

variable {l : Nat} (hl : ∀ a ∈ A, a.length = l)

local notation "M" => isometricSMTree hl

theorem compositionBase_isometric (U : FatTree M) (K : MMap M)
    (r : Nat) (x y : AtLevel A r) :
    wordDelta (compositionBase M U K r x.val).absolute
      (compositionBase M U K r y.val).absolute =
      wordDelta x.val.absolute y.val.absolute := by
  let a := compositionCuts M K r
  let p := cut (K x.val) a
  let q := cut (K y.val) a
  have hx : (K x.val).tail.length = SMTree.levelMap M K.map r := by
    rw [← levelMap_tail_eq M K x.val,x.property]
  have hy : (K y.val).tail.length = SMTree.levelMap M K.map r := by
    rw [← levelMap_tail_eq M K y.val,y.property]
  have hp : p.tail.length = a := cut_length _ (by rw [hx]; exact compositionCuts_le M K r)
  have hq : q.tail.length = a := cut_length _ (by rw [hy]; exact compositionCuts_le M K r)
  have hP : (FatTree.partialMap M U a).map ∈ isometricMaps (A := A) :=
    (FatTree.partialMap M U a).mem
  change wordDelta (FatTree.partialMap M U a p).absolute
    (FatTree.partialMap M U a q).absolute = _
  rw [hP p q (hp.trans hq.symm)]
  apply image_cut_isometric hl K.map K.mem x.val y.val x.property y.property
  · rw [imageHeight_eq_levelMap M K r]
    exact compositionCuts_le M K r
  · intro i hi
    rw [imageHeight_eq_levelMap M K i]
    exact compositionCuts_prior M K r i hi

noncomputable def baseAtLevel (U : FatTree M) (K : MMap M) (r : Nat)
    (x : AtLevel A r) : AtLevel A (U.cut (compositionCuts M K r)) :=
  ⟨compositionBase M U K r x.val, compositionBase_level M U K r x.val x.property⟩

theorem baseAtLevel_injective (U : FatTree M) (K : MMap M) (r : Nat) :
    Function.Injective (baseAtLevel hl U K r) := by
  intro x y h
  have he := congrArg Subtype.val h
  have hxy := compositionBase_isometric hl U K r x y
  have hyx := compositionBase_isometric hl U K r y x
  change compositionBase M U K r x.val = compositionBase M U K r y.val at he
  rw [he,wordDelta_self] at hxy
  rw [he,wordDelta_self] at hyx
  apply Subtype.ext
  apply absolute_injective hl
  have hxl := absolute_length hl x.val
  have hyl := absolute_length hl y.val
  have hx := x.property
  have hy := y.property
  exact wordDelta_separates (by omega) hxy.symm hyx.symm

/-- Choose the local row before applying the old tail product. -/
theorem exists_composition_row (U : FatTree M) (K : MMap M) (r : Nat) :
    ∃ g : AM M (U.cut (compositionCuts M K r)) 1,
      g.topLevel M = U.cut (compositionCuts M K r) +
        (compositionCuts M K (r+1)-compositionCuts M K r-1) ∧
      ∀ x : RootedWord A, x.tail.length = r →
        g.representative M (compositionBase M U K r x) =
          FatTree.partialMap M U (compositionCuts M K r) (K x) := by
  classical
  let a := compositionCuts M K r
  let b := compositionCuts M K (r+1)
  let k := b-a-1
  let C := U.cut a
  let z : AtLevel A r → AtLevel A C := baseAtLevel hl U K r
  let B : Set (AtLevel A C) := Set.range z
  let pick (v : B) : AtLevel A r := Classical.choose v.property
  have hpick (v : B) : z (pick v) = v.val := Classical.choose_spec v.property
  let w : B → Word := fun v => (K (pick v).val).tail.drop a
  have hheight (x : AtLevel A r) : (K x.val).tail.length = b-1 := by
    have h := levelMap_tail_eq M K x.val
    rw [x.property] at h
    dsimp [b]
    rw [compositionCuts_succ]
    omega
  have hlt : a < b := compositionCuts_strict M K (Nat.lt_succ_self r)
  have hw (v : B) : (w v).length = k := by
    change ((K (pick v).val).tail.drop a).length = b-a-1
    rw [List.length_drop,hheight]
    omega
  have hne (v v' : B) (i : Nat) (hi : i < k) :
      (letterAt (w v') i).val ≤ (letterAt (w v) i).val + levelDist v.val v'.val := by
    have h₁ := hheight (pick v)
    have h₂ := hheight (pick v')
    have hd := suffix_coord_le_dist hl (K (pick v).val) (K (pick v').val)
      (i := a+i) (by dsimp [k] at hi; omega) (by dsimp [k] at hi; omega)
    have hK : K.map ∈ isometricMaps (A := A) := K.mem
    rw [hK _ _ ((pick v).property.trans (pick v').property.symm)] at hd
    have he := compositionBase_isometric hl U K r (pick v) (pick v')
    change levelDist (z (pick v)) (z (pick v')) =
      wordDelta (pick v).val.absolute (pick v').val.absolute at he
    rw [hpick v,hpick v'] at he
    rw [← he] at hd
    simpa only [w,letterAt,List.getElem?_drop] using hd
  obtain ⟨F,hF,hfix,hlev,hagree⟩ := exists_block_insertion hl B w hw hne
  let G : MMap M := ⟨F,hF⟩
  have hfixG : G.FixesBelow M C := hfix
  let g := G.toAM M C 1 hfixG
  have hrep (x : RootedWord A) (hx : LevelTree.lev x ≤ C) :
      g.representative M x = G x := by
    have h := AM.representative_top M g
    have h' := congrArg Subtype.val h
    change (g.representative M).restrictLe M C = G.restrictLe M C at h'
    exact congrFun h' ⟨x,hx⟩
  refine ⟨g, ?_, ?_⟩
  · change g.topLevel M = C+k
    let t := levelNode (A := A) C
    have ht : t.tail.length = C := levelNode_length C
    unfold AM.topLevel
    have h := levelMap_tail_eq M (g.representative M) t
    rw [ht,hrep t ht.le] at h
    exact h.trans (hlev ⟨t,ht⟩)
  · intro x hx
    let u : AtLevel A r := ⟨x,hx⟩
    let v : B := ⟨z u,⟨u,rfl⟩⟩
    have hp : pick v = u := baseAtLevel_injective hl U K r (hpick v)
    have h := hagree v
    change (F (z u).val).tail = (z u).val.tail ++ w v at h
    have hz : LevelTree.lev (z u).val = C := (z u).property
    change g.representative M (z u).val = FatTree.partialMap M U a (K x)
    rw [hrep _ hz.le]
    have hcut : (cut (K x) a).tail.length = a := by
      apply cut_length
      have hh := hheight u
      change (K x).tail.length = b-1 at hh
      omega
    have hxsplit : appendTail (cut (K x) a) ((K x).tail.drop a) = K x := by
      apply RootedWord.ext
      · rfl
      · exact List.take_append_drop a (K x).tail
    have hpaste := partialMap_appendTail M U a (cut (K x) a) hcut.ge ((K x).tail.drop a)
    rw [hxsplit] at hpaste
    rw [hpaste]
    apply RootedWord.ext
    · exact shape_root F (z u).val
    · change (F (z u).val).tail =
        (z u).val.tail ++ (K x).tail.drop a
      rw [h]
      change (z u).val.tail ++ (K (pick v).val).tail.drop a = _
      rw [hp]

theorem fat_cone_cover (U : FatTree M) (K : MMap M) :
    ∃ V : FatTree M, FatTree.Reduces M V U ∧
      FatTree.associatedMap M V = MMap.comp M (FatTree.associatedMap M U) K := by
  classical
  let φ := compositionCuts M K
  let r : (i : Nat) → AM M (U.cut (φ i)) 1 :=
    fun i => Classical.choose (exists_composition_row hl U K i)
  have hr (i : Nat) := Classical.choose_spec (exists_composition_row hl U K i)
  have htop : ∀ i, (r i).topLevel M = U.cut (φ i)+(φ (i+1)-φ i-1) :=
    fun i => (hr i).1
  let V := mergeRows M U φ (compositionCuts_strict M K) rfl r htop
  have hred : FatTree.Reduces M V U :=
    mergeRows_reduces M U φ (compositionCuts_strict M K) rfl r htop
  refine ⟨V,hred,associatedMap_of_aligned_rows M U V K (fun _ => rfl) ?_⟩
  intro i x hx
  let a := φ i
  let k := φ (i+1)-φ i-1
  have hlt : φ i < φ (i+1) := compositionCuts_strict M K (Nat.lt_succ_self i)
  have he : a+(k+1) = φ (i+1) := by dsimp [a,k]; omega
  have hz : LevelTree.lev (compositionBase M U K i x) = U.cut a :=
    compositionBase_level M U K i x hx
  have hrow := SMTree.shapeAct_representative_agrees M (U.cut a)
    (FatTree.tailSubspace M U a) (r i) (compositionBase M U K i x) hz.le
  change (V.row i).representative M (compositionBase M U K i x) =
    FatTree.tailMap M U a ((r i).representative M (compositionBase M U K i x)) at hrow
  change (V.row i).representative M (compositionBase M U K i x) = _
  rw [hrow,(hr i).2 x hx]
  have ht : LevelTree.lev (FatTree.partialMap M U a (K x)) = U.cut a+k := by
    have hK := levelMap_tail_eq M K x
    rw [hx] at hK
    have hK' : (K x).tail.length = a+k := by
      have hsucc : φ (i+1) = SMTree.levelMap M K.map i+1 := compositionCuts_succ M K i
      dsimp [a,k]
      omega
    change (FatTree.partialMap M U a (K x)).tail.length = U.cut a+k
    rw [← levelMap_tail_eq M,hK',FatTree.partialMap_level_tail M U a k]
  rw [FatTree.tailMap_apply_at_level M U a k _ ht,
    partialMap_interval M U a (k+1) (K x),he]

end Concrete
end PosetDiariesFatTrees.RootedWord
