import PosetDiariesFatTrees.WordBlocks
import PosetDiariesFatTrees.RootedUniversality

/-! The finite controls for the infinite initial domain in rooted
amalgamation. Include all old words of length at most two more than
the new word, and the finitely many previously added words. Every
remaining protected word has two bounds in that finite set. -/
namespace PosetDiariesFatTrees

theorem blocks_append (p q : Word) :
    blocks (p ++ q) = blocks p ++ blocks q := by
  induction p with
  | nil => rfl
  | cons a p ih => simp [blocks,ih]

@[simp] theorem framed_length (p : Word) :
    (framed p).length = 3*p.length+3 := by simp [framed]

theorem blocks_injective : Function.Injective blocks := by
  intro p
  induction p with
  | nil =>
    intro q h
    cases q with
    | nil => rfl
    | cons a q => simp [blocks] at h
  | cons a p ih =>
    intro q h
    cases q with
    | nil => simp [blocks] at h
    | cons b q =>
      change 2 :: 0 :: a :: blocks p = 2 :: 0 :: b :: blocks q at h
      have he := (List.cons.inj ((List.cons.inj ((List.cons.inj h).2)).2))
      rw [he.1,ih he.2]

theorem framed_injective : Function.Injective framed := by
  intro p q h
  apply blocks_injective
  exact List.append_cancel_right h

def framedWords (A : Set Word) : Set Word :=
  {w | ∃ a ∈ A, ∃ p : Word, w = a ++ framed p}

/-- The three allowed terminal blocks: a coded word, a lower bound,
or an upper bound. Including the bounds for the empty word is harmless. -/
def protectedWords (B : Set Word) : Set Word :=
  {w | ∃ b ∈ B, ∃ p t : Word,
    (t = [2,0,1] ∨ t = [0] ∨ t = [2,2]) ∧ w = b ++ blocks p ++ t}

theorem framed_mem_protected {B : Set Word} {b : Word} (hb : b ∈ B) (p : Word) :
    b ++ framed p ∈ protectedWords B :=
  ⟨b,hb,p,[2,0,1],Or.inl rfl,by simp [framed,List.append_assoc]⟩

theorem lower_mem_protected {B : Set Word} {b : Word} (hb : b ∈ B) (p : Word) :
    lowerBound b p ∈ protectedWords B :=
  ⟨b,hb,p,[0],Or.inr (Or.inl rfl),rfl⟩

theorem upper_mem_protected {B : Set Word} {b : Word} (hb : b ∈ B) (p : Word) :
    upperBound b p ∈ protectedWords B :=
  ⟨b,hb,p,[2,2],Or.inr (Or.inr rfl),rfl⟩

theorem protected_root {B : Set Word} {w : Word} (hw : w ∈ protectedWords B) :
    ∃ b ∈ B, b <+: w := by
  obtain ⟨b,hb,p,t,_,rfl⟩ := hw
  exact ⟨b,hb,(List.prefix_append _ _).trans (List.prefix_append _ _)⟩

theorem framed_root {A : Set Word} {w : Word} (hw : w ∈ framedWords A) :
    ∃ a ∈ A, a <+: w := by
  obtain ⟨a,ha,p,rfl⟩ := hw
  exact ⟨a,ha,List.prefix_append _ _⟩

/-- If a protected word is too long to be in the finite control set,
then its first m+1 blocks are followed by R L. This includes the
case in which the next block is the final neutral block. -/
theorem protected_long_form {B : Set Word} {l m : Nat}
    (hl : ∀ b ∈ B, b.length = l) {z : Word} (hz : z ∈ protectedWords B)
    (hlong : l+3*(m+1)+2 < z.length) :
    ∃ b ∈ B, ∃ p t : Word, p.length = m+1 ∧
      z = b ++ blocks p ++ (2 :: 0 :: t) := by
  obtain ⟨b,hb,v,t,ht,rfl⟩ := hz
  have htag : t.length ≤ 3 := by
    rcases ht with rfl | rfl | rfl <;> decide
  have hlen : l+3*v.length+t.length > l+3*(m+1)+2 := by
    simpa only [List.length_append,hl b hb,blocks_length] using hlong
  have hv : m+1 ≤ v.length := by omega
  let p := v.take (m+1)
  let q := v.drop (m+1)
  have hp : p.length = m+1 := by simp [p,hv]
  have hsplit : p ++ q = v := List.take_append_drop _ _
  have hblock : blocks v = blocks p ++ blocks q := by
    rw [← hsplit,blocks_append]
  have htail : ∃ u : Word, blocks q ++ t = 2 :: 0 :: u := by
    cases hq : q with
    | nil =>
      have hv' : v.length = m+1 := by
        have hh := congrArg List.length hsplit
        simp [hq,hp] at hh
        omega
      have ht' : 2 < t.length := by omega
      rcases ht with ht | ht | ht
      · exact ⟨[1],by simp [hq,blocks,ht]⟩
      · simp [ht] at ht'
      · simp [ht] at ht'
    | cons a q' =>
      exact ⟨a :: (blocks q' ++ t),by simp [hq,blocks]⟩
  obtain ⟨u,hu⟩ := htail
  refine ⟨b,hb,p,u,hp,?_⟩
  rw [hblock]
  simp only [List.append_assoc]
  rw [hu]

/-- Two words extending the same prefix of length at least |q|
have identical strict comparisons with q, in both directions. -/
theorem comparisons_common_prefix {q p u v : Word}
    (h : q.length ≤ p.length) (hu : p <+: u) (hv : p <+: v) :
    (wordPrec q u ↔ wordPrec q v) ∧ (wordPrec u q ↔ wordPrec v q) := by
  have hpu := List.prefix_iff_eq_take.mp hu
  have hpv := List.prefix_iff_eq_take.mp hv
  have h₁ := wordPrec_take_right h hu.length_le
  have h₂ := wordPrec_take_right h hv.length_le
  have h₃ := wordPrec_take_left hu.length_le h
  have h₄ := wordPrec_take_left hv.length_le h
  rw [← hpu] at h₁ h₃
  rw [← hpv] at h₂ h₄
  exact ⟨h₁.trans h₂.symm,h₃.trans h₄.symm⟩

/-- Each long protected word has two protected bounds of length
at most |q|+2, whose comparisons with q equal its comparisons. -/
theorem protected_bounds {A B : Set Word} {l : Nat}
    (ha : ∀ a ∈ A, a.length = l) (hb : ∀ b ∈ B, b.length = l)
    {q z : Word} (hq : q ∈ framedWords A) (hz : z ∈ protectedWords B)
    (hlong : q.length+2 < z.length) :
    ∃ u ∈ protectedWords B, ∃ v ∈ protectedWords B,
      u.length ≤ q.length+2 ∧ v.length ≤ q.length+2 ∧
      wordPrec u z ∧ wordPrec z v ∧
      (wordPrec q u ↔ wordPrec q z) ∧ (wordPrec q v ↔ wordPrec q z) ∧
      (wordPrec u q ↔ wordPrec z q) ∧ (wordPrec v q ↔ wordPrec z q) := by
  obtain ⟨a,ha',p,rfl⟩ := hq
  have hq : (a ++ framed p).length = l+3*(p.length+1) := by
    simp [ha a ha',Nat.mul_succ,Nat.add_assoc]
  obtain ⟨b,hb',s,t,hs,he⟩ :=
    protected_long_form hb hz (by rw [← hq]; exact hlong)
  let u := lowerBound b s
  let v := upperBound b s
  let w := b ++ blocks s
  have hw : w.length = (a ++ framed p).length := by
    rw [hq]
    simp [w,hb b hb',hs]
  have hul : u.length ≤ (a ++ framed p).length+2 := by
    change (w ++ [0]).length ≤ _
    simp [hw]
  have hvl : v.length ≤ (a ++ framed p).length+2 := by
    change (w ++ [2,2]).length ≤ _
    simp [hw]
  have hwz : w <+: z := by
    rw [he]
    exact List.prefix_append _ _
  have hwu : w <+: u := List.prefix_append _ _
  have hwv : w <+: v := List.prefix_append _ _
  have h₁ := comparisons_common_prefix hw.ge hwu hwz
  have h₂ := comparisons_common_prefix hw.ge hwv hwz
  have hsand := block_sandwich b s t
  rw [← he] at hsand
  exact ⟨u,lower_mem_protected hb' s,v,upper_mem_protected hb' s,
    hul,hvl,hsand.1,hsand.2,h₁.1,h₂.1,h₁.2,h₂.2⟩

namespace CodedPoset
open OneType

local instance : PartialOrder Word := codedWordOrder

def boundedWords (k : Nat) : Set Word := {w | w.length ≤ k}

theorem boundedWords_finite (k : Nat) : (boundedWords k).Finite := by
  letI : Finite (boundedWords k) := inferInstanceAs (Finite (RootedWord.BoundedWord k))
  exact Set.toFinite _

def previousWords (q : Nat → Word) (n : Nat) : Set Word :=
  Set.range (fun i : Fin n => q i.val)

theorem stage_subset_previous (D : Set Word) (q : Nat → Word) (n : Nat) :
    extensionStage D q n ⊆ D ∪ previousWords q n := by
  induction n with
  | zero => exact fun _ hw => Or.inl hw
  | succ n ih =>
    intro w hw
    rcases Set.mem_insert_iff.mp hw with rfl | hw
    · exact Or.inr ⟨⟨n,Nat.lt_succ_self n⟩,rfl⟩
    · rcases ih hw with hD | ⟨i,hi⟩
      · exact Or.inl hD
      · exact Or.inr ⟨⟨i.val,lt_trans i.isLt (Nat.lt_succ_self n)⟩,hi⟩

/-- The entire framed-word argument for the stage-control hypothesis.
There is no need to bound the lengths of the previously added words. -/
theorem protected_stageControls {A B W : Set Word} {l : Nat}
    (ha : ∀ a ∈ A, a.length = l) (hb : ∀ b ∈ B, b.length = l)
    (hW : ∀ w ∈ W, w.length < l) (q : Nat → Word)
    (hq : ∀ n, q n ∈ framedWords A) :
    StageControls (W ∪ protectedWords B) q := by
  intro n _
  let D := W ∪ protectedWords B
  let E := extensionStage D q n
  let K := boundedWords ((q n).length+2) ∪ previousWords q n
  let F : Set E := {x | x.val ∈ K}
  have hK : K.Finite := (boundedWords_finite _).union (Set.finite_range _)
  have hF : F.Finite := by
    refine Set.Finite.of_finite_image (f := fun x : E => x.val) ?_ Subtype.val_injective.injOn
    exact hK.subset (by rintro _ ⟨x,hx,rfl⟩; exact hx)
  refine ⟨F,hF,?_⟩
  intro z hz
  have hzlong : (q n).length+2 < z.val.length := by
    by_contra! h
    exact hz (Or.inl h)
  have hzprev : z.val ∉ previousWords q n := fun h => hz (Or.inr h)
  have hD : z.val ∈ D := by
    rcases stage_subset_previous D q n z.property with hd | hp
    · exact hd
    · exact False.elim (hzprev hp)
  have hqLen : l ≤ (q n).length := by
    obtain ⟨a,ha',hp⟩ := framed_root (hq n)
    rw [← ha a ha']
    exact hp.length_le
  have hprot : z.val ∈ protectedWords B := by
    rcases hD with hw | hw
    · have hh := hW z.val hw
      omega
    · exact hw
  obtain ⟨u,hu,v,hv,hul,hvl,huz,hzv,hqu,hqv,huq,hvq⟩ :=
    protected_bounds ha hb (hq n) hprot hzlong
  have hsub : D ⊆ E := extensionStage_mono D q (Nat.zero_le n)
  let U : E := ⟨u,hsub (Or.inr hu)⟩
  let V : E := ⟨v,hsub (Or.inr hv)⟩
  refine ⟨U,V,Or.inl hul,Or.inl hvl,?_,?_,?_,?_,?_,?_⟩
  · exact (lt_iff_prec _ _).mpr huz
  · exact (lt_iff_prec _ _).mpr hzv
  · simpa only [lt_iff_prec] using hqu
  · simpa only [lt_iff_prec] using hqv
  · simpa only [lt_iff_prec] using huq
  · simpa only [lt_iff_prec] using hvq

end CodedPoset
end PosetDiariesFatTrees
