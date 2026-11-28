import PosetDiariesFatTrees.RootedMonoid

/-! Finite interpolation by skipped coordinates. Prescribing a block on
only some nodes of a fixed level is sufficient: extend its coordinates
one by one on the whole image level using the directed-distance extension
theorem. This is also useful for the constant suffixes in synchronisation. -/
namespace PosetDiariesFatTrees.RootedWord

open SuccessorTree

variable {A : Set Word} [Finite A]

/-- A single new letter can be prescribed on the image of part of a
source level under an isometry. -/
theorem extend_image_letter {l n m : Nat} (hl : ∀ a ∈ A, a.length = l)
    (F : AmbientShape (A := A)) (hF : F ∈ isometricMaps (A := A))
    (hlevel : ∀ x : AtLevel A n, (F x.val).tail.length = m)
    (B : Set (AtLevel A n)) (e : B → Letter)
    (he : Nonexpansive (levelDist (A := A) (m := n)) e) :
    ∃ E : RootedWord A → Letter,
      (∀ x y : RootedWord A, x.tail.length = m → y.tail.length = m →
        (E y).val ≤ (E x).val + wordDelta x.absolute y.absolute) ∧
      ∀ x : B, E (F x.val.val) = e x := by
  classical
  let D : Set (AtLevel A m) :=
    {z | ∃ x : B, F x.val.val = z.val}
  let pick (z : D) : B := Classical.choose z.property
  have hpick (z : D) : F (pick z).val.val = z.val.val :=
    Classical.choose_spec z.property
  let f : D → Letter := fun z => e (pick z)
  have hf : Nonexpansive (levelDist (A := A) (m := m)) f := by
    intro x y
    have h := he (pick x) (pick y)
    change (f y).val ≤ (f x).val +
      wordDelta (pick x).val.val.absolute (pick y).val.val.absolute at h
    have hlen : (pick x).val.val.tail.length = (pick y).val.val.tail.length :=
      (pick x).val.property.trans (pick y).val.property.symm
    rw [← hF _ _ hlen, hpick x, hpick y] at h
    exact h
  let g : AtLevel A m → Letter := extend levelDist f
  have hg (x : D) : g x.val = f x := by
    apply Fin.ext
    exact extensionNat_agrees levelDist f levelDist_self hf x
  have hne (x y : AtLevel A m) :
      (g y).val ≤ (g x).val + levelDist x y :=
    extensionNat_nonexpansive levelDist f (levelDist_triangle hl) x y
  let E : RootedWord A → Letter :=
    fun x => if hx : x.tail.length = m then g ⟨x,hx⟩ else 1
  refine ⟨E, ?_, ?_⟩
  · intro x y hx hy
    simpa only [E, dif_pos hx, dif_pos hy, levelDist] using
      hne ⟨x,hx⟩ ⟨y,hy⟩
  · intro x
    let z : AtLevel A m := ⟨F x.val.val, hlevel x.val⟩
    let zD : D := ⟨z, ⟨x,rfl⟩⟩
    have hp : pick zD = x := by
      apply Subtype.ext
      apply Subtype.ext
      exact F.injective (hpick zD)
    change (if hx : (F x.val.val).tail.length = m then g ⟨F x.val.val,hx⟩ else 1) = _
    rw [dif_pos (hlevel x.val)]
    have h := hg zD
    change g z = e (pick zD) at h
    rw [hp] at h
    exact h

/-- Insert a prescribed finite word at a fixed source level, with each
coordinate non-expansive on the selected subset. The image-level
condition is imposed on the entire level, even if B is empty. -/
theorem exists_block_insertion {l n k : Nat} (hl : ∀ a ∈ A, a.length = l)
    (B : Set (AtLevel A n)) (w : B → Word)
    (hw : ∀ x : B, (w x).length = k)
    (hne : ∀ x y : B, ∀ i < k,
      (letterAt (w y) i).val ≤ (letterAt (w x) i).val + levelDist x.val y.val) :
    ∃ F : AmbientShape (A := A), F ∈ isometricMaps (A := A) ∧
      (∀ x : RootedWord A, x.tail.length < n → F x = x) ∧
      (∀ x : AtLevel A n, (F x.val).tail.length = n+k) ∧
      ∀ x : B, (F x.val.val).tail = x.val.val.tail ++ w x := by
  induction k generalizing w with
  | zero =>
    refine ⟨ShapeMap.id (sTree (R := A)), isometric_id, fun _ _ => rfl, ?_, ?_⟩
    · intro x
      simpa using x.property
    · intro x
      have h : w x = [] := List.length_eq_zero_iff.mp (hw x)
      simp [h]
  | succ k ih =>
    let w0 : B → Word := fun x => (w x).take k
    have hw0 (x : B) : (w0 x).length = k := by
      simp [w0,hw x]
    have hne0 (x y : B) (i : Nat) (hi : i < k) :
        (letterAt (w0 y) i).val ≤
          (letterAt (w0 x) i).val + levelDist x.val y.val := by
      change coord ((w y).take k) i ≤ coord ((w x).take k) i + _
      rw [coord_take _ hi, coord_take _ hi]
      exact hne x y i (by omega)
    obtain ⟨F,hF,hfix,hlevel,hagree⟩ := ih w0 hw0 hne0
    let e : B → Letter := fun x => letterAt (w x) k
    have he : Nonexpansive (levelDist (A := A) (m := n)) e :=
      fun x y => hne x y k (Nat.lt_succ_self k)
    obtain ⟨E,hE,hEagree⟩ := extend_image_letter hl F hF hlevel B e he
    let G := gapMap (n+k) E
    have hG : G ∈ isometricMaps (A := A) := gap_isometric hl _ E hE
    refine ⟨G.comp F, isometric_comp hG hF, ?_, ?_, ?_⟩
    · intro x hx
      change gapFun (n+k) E (F x) = x
      rw [hfix x hx]
      exact gap_eq_below _ _ _ (by omega)
    · intro x
      change (gapFun (n+k) E (F x.val)).tail.length = n+(k+1)
      rw [gap_length,hlevel x]
      simp [Nat.add_assoc]
    · intro x
      have hx := hlevel x.val
      have hcut : cut (F x.val.val) (n+k) = F x.val.val := by
        apply RootedWord.ext
        · rfl
        · change (F x.val.val).tail.take (n+k) = (F x.val.val).tail
          exact List.take_of_length_le hx.le
      change (F x.val.val).tail.insertIdx (n+k)
        (E (cut (F x.val.val) (n+k))) = x.val.val.tail ++ w x
      rw [hcut,hEagree x,← hx,List.insertIdx_length_self,hagree x]
      have hk : k < (w x).length := by rw [hw x]; omega
      change x.val.val.tail ++ (w x).take k ++ [letterAt (w x) k] =
        x.val.val.tail ++ w x
      rw [List.append_assoc,letterAt_get _ _ hk,List.take_append_getElem hk]
      rw [List.take_of_length_le (by rw [hw x])]

end PosetDiariesFatTrees.RootedWord
