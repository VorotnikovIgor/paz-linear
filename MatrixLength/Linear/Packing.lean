module

public import MatrixLength.Linear.Copies

@[expose] public section

/-! A repeated pencil is one block substitution. The two systems
    are obtained from exactly the same entry in each position. -/

namespace SubspaceLength.Linear.Realization

open Matrix

noncomputable section

variable {K α m : Type*} [Field K] {J L : Type} [DecidableEq L] {r n d : ℕ}
  {S : Submodule K (Mat K n)}

section Linear

variable [AddCommGroup α] [Module K α]

/-- Coefficient at a pair of nested state indices, in the original alphabet. -/
def entry (C : Realization K α L) (D : α) (i j : Fin r) (u v : L) : α :=
  (if i = j then
    (if u = v then D else 0) - Finsupp.linearCombination K id (C.coeff u v)
   else 0) -
    (if i.val + 1 = j.val then (if u = C.last then (if v = C.first then D else 0) else 0) else 0)

theorem linear_entry (C : Realization K α L) (D : α) (A : α →ₗ[K] Matrix m m K)
    (i j : Fin r) (u v : L) :
    A (C.entry D i j u v) = cell (cell (C.repeated r D A) i j) u v := by
  have he : A (Finsupp.linearCombination K id (C.coeff u v)) =
      Finsupp.linearCombination K A (C.coeff u v) := by
    rw [Finsupp.linearCombination_apply, Finsupp.linearCombination_apply,
      Finsupp.sum, Finsupp.sum, map_sum]
    exact Finset.sum_congr rfl fun _ _ => map_smul _ _ _
  have hsub (X Y : Matrix (L × m) (L × m) K) :
      cell (X - Y) u v = cell X u v - cell Y u v := rfl
  have hz : cell (0 : Matrix (L × m) (L × m) K) u v = 0 := rfl
  rw [repeated, cascade_cell, hsub, entry]
  simp only [map_sub, apply_ite A, map_zero, he, apply_ite (fun M => cell M u v)]
  split_ifs <;> simp_all only [pencil_cell, link_cell, ↓reduceIte]

end Linear

def packEquiv (r : ℕ) (L J m : Type) :
    ((Fin r × L × J) × m) ≃ (Fin r × (L × (J × m))) where
  toFun x := (x.1.1, x.1.2.1, x.1.2.2, x.2)
  invFun x := ((x.1, x.2.1, x.2.2.1), x.2.2.2)
  left_inv _ := rfl
  right_inv _ := rfl

/-- The untransposed matrix of the single substitution, with block
    labels ordered by cell, state within a cell, and original label. -/
def packed (C : Realization K (blocks J S) L) (r : ℕ) (D : blocks J S) :
    blocks (Fin r × L × J) S :=
  ⟨(C.repeated r D Subtype.val).submatrix (packEquiv r L J (Fin n)) (packEquiv r L J (Fin n)), by
    rintro ⟨i,u,a⟩ ⟨j,v,b⟩
    have he := C.linear_entry D (blocks J S).subtype i j u v
    have hm := (C.entry D i j u v).property a b
    change ((blocks J S).subtype (C.entry D i j u v)).submatrix (Prod.mk a) (Prod.mk b) ∈ S at hm
    rw [he] at hm
    exact hm⟩

theorem packed_source (C : Realization K (blocks J S) L) (r : ℕ) (D : blocks J S) :
    (C.packed r D).val =
      (C.repeated r D Subtype.val).submatrix (packEquiv r L J (Fin n)) (packEquiv r L J (Fin n)) :=
  rfl

theorem packed_entry (C : Realization K (blocks J S) L) (D : blocks J S)
    (i j : Fin r) (u v : L) (a b : J) :
    blockEntry (i,u,a) (j,v,b) (C.packed r D) = blockEntry a b (C.entry D i j u v) := by
  apply Subtype.ext
  exact congrArg (fun M => Matrix.submatrix M (Prod.mk a) (Prod.mk b))
    (C.linear_entry D (blocks J S).subtype i j u v).symm

theorem packed_target (C : Realization K (blocks J S) L) (r : ℕ) (D : blocks J S)
    (F : S →ₗ[K] Mat K d) :
    blockMap (Fin r × L × J) F (C.packed r D) =
      (C.repeated r D (blockMap J F)).submatrix (packEquiv r L J (Fin d)) (packEquiv r L J (Fin d)) := by
  ext ⟨⟨i,u,a⟩,x⟩ ⟨⟨j,v,b⟩,y⟩
  change F (blockEntry (i,u,a) (j,v,b) (C.packed r D)) x y = _
  rw [packed_entry]
  exact congrArg (fun M => M (a,x) (b,y)) (C.linear_entry D (blockMap J F) i j u v)

end
end SubspaceLength.Linear.Realization

/-! Regularity of a block is the simultaneous invertibility of the two row matrices.
    The comparison of the second one with the action on the quotients is pointwise. -/

namespace SubspaceLength.Linear

open Module Matrix Maximum
open scoped Pointwise

noncomputable section

variable {K : Type*} [Field K] {n d : ℕ} {S V Z V' Z' : Submodule K (Mat K n)}
  {J : Type} {x : J → Mat K n}

def onCopies (hx : x ∈ copies J V') (V : Submodule K (Mat K n)) : J → Slice V' V :=
  fun j => Submodule.Quotient.mk (⟨x j, mem_copies.mp hx j⟩ : V')

theorem onCopies_zero (hx : x ∈ copies J V') (V : Submodule K (Mat K n)) (j : J) :
    onCopies hx V j = 0 ↔ x j ∈ V :=
  Submodule.Quotient.mk_eq_zero (V.comap V'.subtype)

theorem onCopies_eq_zero (hx : x ∈ copies J V') (V : Submodule K (Mat K n)) :
    onCopies hx V = 0 ↔ x ∈ copies J V := by
  simp only [funext_iff, Pi.zero_apply, onCopies_zero, mem_copies]

variable [Fintype J]

theorem rightBlock_mem (h' : V' * S ≤ Z') (M : blocks J S) (hx : x ∈ copies J V') :
    rightBlock M x ∈ copies J Z' := by
  apply mem_copies.mpr
  intro i
  rw [rightBlock_apply]
  exact Z'.sum_mem fun j _ => h' (Submodule.mul_mem_mul (mem_copies.mp hx j)
    (blockEntry j i M).property)

theorem blockApply_onCopies (h : V * S ≤ Z) (h' : V' * S ≤ Z') (M : blocks J S)
    (hx : x ∈ copies J V') :
    blockApply (rightFactor h h') M (onCopies hx V) = onCopies (rightBlock_mem h' M hx) Z := by
  funext i
  let y (j : J) : Z' := ⟨x j * (blockEntry j i M).val,
    h' (Submodule.mul_mem_mul (mem_copies.mp hx j) (blockEntry j i M).property)⟩
  change ∑ j, (Z.comap Z'.subtype).mkQ (y j) =
    (Z.comap Z'.subtype).mkQ ⟨rightBlock M x i, _⟩
  rw [← map_sum]
  apply congrArg
  apply Subtype.ext
  rw [Submodule.coe_sum]
  rfl

theorem blockApply_reflects (h : V * S ≤ Z) (h' : V' * S ≤ Z') (M : blocks J S) :
    Function.Injective (blockApply (rightFactor h h') M) ↔
      ∀ u ∈ copies J V', rightBlock M u ∈ copies J Z → u ∈ copies J V := by
  constructor
  · intro hi u hu hz
    rw [← onCopies_eq_zero hu]
    apply hi
    rw [map_zero, blockApply_onCopies, onCopies_eq_zero]
    exact hz
  · intro hr
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro y hy
    choose u hu using fun j => (V.comap V'.subtype).mkQ_surjective (y j)
    let t : J → Mat K n := fun j => (u j).val
    have ht : t ∈ copies J V' := mem_copies.mpr fun j => (u j).property
    have he : onCopies ht V = y := funext hu
    rw [← he, blockApply_onCopies, onCopies_eq_zero] at hy
    rw [← he, onCopies_eq_zero]
    exact hr t ht hy

variable [DecidableEq J] {P Q : Type*} [AddCommGroup P] [Module K P]
  [AddCommGroup Q] [Module K Q]

theorem blockApply_injective_iff (b : Basis (Fin d) K P) (c : Basis (Fin d) K Q)
    (F : S →ₗ[K] P →ₗ[K] Q) (M : blocks J S) :
    Function.Injective (blockApply F M) ↔ IsUnit (blockMap J (rowMatrices b c F) M).det := by
  rw [← Matrix.isUnit_iff_isUnit_det, ← Matrix.vecMul_injective_iff_isUnit]
  constructor
  · intro hi x y he
    obtain ⟨v,rfl⟩ := (flat J b).surjective x
    obtain ⟨w,rfl⟩ := (flat J b).surjective y
    have hw := (blockMap_vecMul b c F M v).symm.trans (he.trans (blockMap_vecMul b c F M w))
    exact congrArg (flat J b) (hi ((flat J c).injective hw))
  · intro hi v w he
    apply (flat J b).injective
    apply hi
    exact (blockMap_vecMul b c F M v).trans ((congrArg (flat J c) he).trans
      (blockMap_vecMul b c F M w).symm)

theorem regularBlock_iff (hn : 0 < n) (h : V * S ≤ Z) (h' : V' * S ≤ Z')
    (b : Basis (Fin d) K (Slice V' V)) (c : Basis (Fin d) K (Slice Z' Z)) (M : blocks J S) :
    RegularBlock V V' Z (rightBlock M) ↔
      IsUnit M.val.det ∧ IsUnit (blockMap J (deltaMatrix h h' b c) M).det := by
  rw [← rightBlock_injective_iff hn, ← blockApply_injective_iff, blockApply_reflects]
  exact ⟨fun H => ⟨H.inj, H.reflects⟩, fun H => ⟨H.1, H.2⟩⟩

end
end SubspaceLength.Linear

/-! The forward action is local on consecutive layers. Its inverse is local
    on the quotient and has the prescribed long range block on the ambient space. -/

namespace SubspaceLength.Linear

open Module Matrix Maximum Realization
open scoped Pointwise

noncomputable section

variable {K : Type*} [Field K] {n d r : ℕ} {S V Z V' Z' : Submodule K (Mat K n)}
  {J L : Type} [DecidableEq L] {D : blocks J S} {C : Realization K (blocks J S) L}
  {M₀ : Matrix (J × Fin n) (J × Fin n) K}

theorem Realization.packed_zero (C : Realization K (blocks J S) L) (D : blocks J S)
    {p q : Fin r × L × J} (hp : p.1 ≠ q.1) (hs : p.1.val + 1 ≠ q.1.val) :
    blockEntry p q (C.packed r D) = 0 := by
  rcases p with ⟨i,u,a⟩
  rcases q with ⟨j,v,b⟩
  change i ≠ j at hp
  change i.val + 1 ≠ j.val at hs
  rw [packed_entry, entry, ite_eq_right hp, ite_eq_right hs, sub_zero, map_zero]

variable [Fintype J] [Fintype L]

theorem Realization.rightBlock_zero (C : Realization K (blocks J S) L) (D : blocks J S)
    (j : Fin r) {x : Fin r × L × J → Mat K n}
    (hx : ∀ p, p.1 = j ∨ p.1.val + 1 = j.val → x p = 0) :
    ∀ p : Fin r × L × J, p.1 = j → rightBlock (C.packed r D) x p = 0 := by
  intro p hp
  subst j
  rw [rightBlock_apply]
  apply Finset.sum_eq_zero
  intro q _
  by_cases hq : q.1 = p.1 ∨ q.1.val + 1 = p.1.val
  · rw [hx q hq, Matrix.zero_mul]
  · rw [C.packed_zero D (not_or.mp hq).1 (not_or.mp hq).2]
    exact Matrix.mul_zero _

namespace PrincipalRealization

variable [DecidableEq J] {F : S →ₗ[K] Mat K d}
  {τ : Type*} [Fintype τ] [DecidableEq τ] {R : blocks J S → Matrix τ τ K}

theorem packed_source_unit (H : PrincipalRealization D R M₀ C) (r : ℕ) :
    IsUnit (C.packed r D).val.det := by
  rw [packed_source, Matrix.det_submatrix_equiv_self]
  exact H.source_unit r

theorem packed_target_unit (H : PrincipalRealization D (blockMap J F) M₀ C) (r : ℕ) :
    IsUnit (blockMap (Fin r × L × J) F (C.packed r D)).det := by
  rw [packed_target, Matrix.det_submatrix_equiv_self]
  exact H.target_unit r

theorem packed_band (H : PrincipalRealization D (blockMap J F) M₀ C)
    {x y : (Fin r × L × J) × Fin d}
    (hfar : x.1.1.val + 1 < y.1.1.val ∨ y.1.1 < x.1.1) :
    (blockMap (Fin r × L × J) F (C.packed r D))⁻¹ x y = 0 := by
  rw [packed_target, Matrix.inv_submatrix_equiv]
  exact congrArg (fun M => M (x.1.2.1,x.1.2.2,x.2) (y.1.2.1,y.1.2.2,y.2)) (H.band hfar)

theorem packed_through (H : PrincipalRealization D R M₀ C) {i j : Fin r} (hij : i ≤ j)
    (a b : J) (z y : Fin n) :
    (C.packed r D).val⁻¹ ((i,C.first,a),z) ((j,C.last,b),y) =
      (D.val⁻¹ * M₀) (a,z) (b,y) := by
  rw [packed_source, Matrix.inv_submatrix_equiv]
  exact congrArg (fun M => M (a,z) (b,y)) (H.through hij)

theorem through_apply (H : PrincipalRealization D R M₀ C) {i j : Fin r} (hij : i ≤ j)
    {v : Fin r × L × J → Mat K n} (input : J → Mat K n)
    (he : ∀ p : Fin r × L × J, rightBlock (C.packed r D) v p =
      if p.1 = i ∧ p.2.1 = C.first then input p.2.2 else 0)
    (b : J) (x y : Fin n) :
    v (j,C.last,b) x y = ∑ a, ∑ z, input a x z * (D.val⁻¹ * M₀) (a,z) (b,y) := by
  have hsolve := rightBlock_row_solve (x := v) (H.packed_source_unit r) rfl x
  change readRow v x ((j,C.last,b),y) = _
  rw [hsolve, Matrix.vecMul, dotProduct]
  simp only [Fintype.sum_prod_type]
  rw [Finset.sum_eq_single i]
  · rw [Finset.sum_eq_single C.first]
    · exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun z _ => by
        simp only [readRow, he, and_self, ↓reduceIte, H.packed_through hij]
    · intro u _ hu
      simp [readRow, he, hu]
    · simp
  · intro k _ hk
    simp [readRow, he, hk]
  · simp

variable {h : V * S ≤ Z} {h' : V' * S ≤ Z'}
  {b : Basis (Fin d) K (Slice V' V)} {c : Basis (Fin d) K (Slice Z' Z)}

theorem packed_regular (H : PrincipalRealization D (blockMap J (deltaMatrix h h' b c)) M₀ C)
    (hn : 0 < n) (r : ℕ) : RegularBlock V V' Z (rightBlock (C.packed r D)) :=
  (regularBlock_iff hn h h' b c _).mpr ⟨H.packed_source_unit r, H.packed_target_unit r⟩

/-- If the two adjacent output layers vanish in the quotient, the input
    layer at their right end vanishes in its quotient. -/
theorem reflects_local (H : PrincipalRealization D (blockMap J (deltaMatrix h h' b c)) M₀ C)
    (j : Fin r) {x : Fin r × L × J → Mat K n} (hx : x ∈ copies (Fin r × L × J) V')
    (hnear : ∀ p : Fin r × L × J, p.1 = j ∨ p.1.val + 1 = j.val →
      rightBlock (C.packed r D) x p ∈ Z) :
    ∀ p : Fin r × L × J, p.1 = j → x p ∈ V := by
  let X := onCopies hx V
  let Y := onCopies (rightBlock_mem h' (C.packed r D) hx) Z
  let B := blockMap (Fin r × L × J) (deltaMatrix h h' b c) (C.packed r D)
  have he : flat (Fin r × L × J) b X ᵥ* B = flat (Fin r × L × J) c Y :=
    (blockMap_vecMul b c (rightFactor h h') (C.packed r D) X).trans
      (congrArg _ (blockApply_onCopies h h' (C.packed r D) hx))
  have hsolve : flat (Fin r × L × J) b X = flat (Fin r × L × J) c Y ᵥ* B⁻¹ := by
    rw [← he, Matrix.vecMul_vecMul, Matrix.mul_nonsing_inv _ (H.packed_target_unit r),
      Matrix.vecMul_one]
  intro p hp
  subst j
  apply (onCopies_zero hx V p).mp
  apply b.equivFun.injective
  rw [map_zero]
  funext a
  change flat (Fin r × L × J) b X (p,a) = 0
  rw [hsolve, Matrix.vecMul, dotProduct]
  apply Finset.sum_eq_zero
  rintro ⟨q,y⟩ _
  by_cases hq : q.1 = p.1 ∨ q.1.val + 1 = p.1.val
  · have hy : Y q = 0 := (onCopies_zero _ Z q).mpr (hnear q hq)
    change c.equivFun (Y q) y * B⁻¹ (q,y) (p,a) = 0
    rw [hy, map_zero, Pi.zero_apply, zero_mul]
  · have hfar : q.1.val + 1 < p.1.val ∨ p.1 < q.1 := by omega
    have hz : B⁻¹ (q,y) (p,a) = 0 := H.packed_band hfar
    rw [hz, mul_zero]

end PrincipalRealization
end
end SubspaceLength.Linear

/-! Output of one pulse in a single original block. -/

namespace SubspaceLength.Linear.PrincipalRealization

open Matrix

variable {K τ : Type*} [Field K] {n r : ℕ} {S : Submodule K (Mat K n)}
  {J L : Type} [Fintype J] [DecidableEq J] [Fintype L] [DecidableEq L]
  [Fintype τ] [DecidableEq τ] {D : blocks J S} {C : Realization K (blocks J S) L}
  {R : blocks J S → Matrix τ τ K} {M₀ : Matrix (J × Fin n) (J × Fin n) K}

theorem through_single (H : PrincipalRealization D R M₀ C) {i j : Fin r} (hij : i ≤ j)
    {v : Fin r × L × J → Mat K n} (X : Mat K n) (a : J)
    (he : ∀ p : Fin r × L × J, rightBlock (C.packed r D) v p =
      if p.1 = i ∧ p.2.1 = C.first then (Pi.single a X : J → Mat K n) p.2.2 else 0) :
    v (j,C.last,a) = X * (D.val⁻¹ * M₀).submatrix (Prod.mk a) (Prod.mk a) := by
  ext x y
  rw [H.through_apply hij (Pi.single a X) he, Finset.sum_eq_single a]
  · rw [Pi.single_eq_same]
    rfl
  · intro b _ hb
    simp [hb]
  · simp

end SubspaceLength.Linear.PrincipalRealization

/-! Apply the corrected identity in a sufficiently long repeated
pencil and read its last layer. -/
namespace SubspaceLength.Linear
open Module Maximum
open scoped Pointwise

variable {K : Type*} [Field K] {J L Λ : Type} [Fintype J] [DecidableEq J]
  [Fintype L] [DecidableEq L] {n i k s t d : ℕ}
  {S C : Submodule K (Mat K n)} {A : Λ → Mat K n} {f : List Λ →₀ K}
  {X U W V Z : ℕ → Submodule K (Mat K n)}
  {D : blocks J S} {R : Realization K (blocks J S) L}
  {B : Matrix (J × Fin n) (J × Fin n) K}

theorem PrincipalRealization.localBlock {V V' Z Z' : Submodule K (Mat K n)}
    {h : V * S ≤ Z} {h' : V' * S ≤ Z'}
    {b : Basis (Fin d) K (Slice V' V)} {c : Basis (Fin d) K (Slice Z' Z)}
    (H : PrincipalRealization D (blockMap J (deltaMatrix h h' b c)) B R) (r : ℕ) :
    LocalBlock (fun p => p.1.val) V V' Z (rightBlock (R.packed r D)) := by
  constructor
  · intro u j hnear
    exact R.rightBlock_zero D j.1 (fun p hp => hnear p (hp.imp_left (congrArg Fin.val))) j rfl
  · intro u hu j hnear
    exact H.reflects_local j.1 hu (fun p hp => hnear p (hp.imp_left (congrArg Fin.val))) j rfl

set_option maxHeartbeats 850000 in
theorem LeastChain.corner (h : LeastChain S X U W V Z i k s)
    (hn : 0 < n) (ht : t < s-k+1)
    (hd : Disjoint (V t) C) (hc : V t ⊔ C = V (t+1))
    (ha : ∀ l, A l ∈ S) {Y : Mat K n} (hy : Y ∈ X 0)
    (b : Basis (Fin d) K (Slice (V (t+1)) (V t)))
    (c : Basis (Fin d) K (Slice (Z (t+1)) (Z t)))
    (H : PrincipalRealization D
      (blockMap J (deltaMatrix (h.cut t).right (h.cut (t+1)).right b c)) B R)
    (hf : ∀ {I : Type} [Fintype I] (M : blocks I S),
      RegularBlock (V t) (V (t+1)) (Z t) (rightBlock M) →
      BlockZero A (X 0) (Z t) C (V t) f (rightBlock M)) (a : J) :
    Finsupp.linearCombination K (Normal.eval A) f * Y *
      (D.val⁻¹ * B).submatrix (Prod.mk a) (Prod.mk a) ∈ V t := by
  classical
  let m := f.support.sup (fun w => 2*w.length)
  let r := m+2
  let j : Fin r := ⟨m+1,by omega⟩
  let o : Fin r := ⟨0,by omega⟩
  let M := R.packed r D
  let x := fun p : Fin r × L × J =>
    if p.1 = o ∧ p.2.1 = R.first then (Pi.single a Y : J → Mat K n) p.2.2 else 0
  have hx : x ∈ copies (Fin r × L × J) (X 0) := by
    apply mem_copies.mpr
    intro p
    by_cases hp : p.2.2 = a
    · by_cases he : p.1 = o ∧ p.2.1 = R.first <;> simp [x, he, hp, hy]
    · simp [x, Pi.single_eq_of_ne hp]
  have hm : RegularBlock (V t) (V (t+1)) (Z t) (rightBlock M) := H.packed_regular hn r
  obtain ⟨v,hv⟩ := LinearMap.injective_iff_surjective.mp hm.inj x
  obtain ⟨z,he,hz,hr⟩ := h.regular_corrections ht hc M hm ha hx
  have hv' : ∀ p : Fin r × L × J, 0 < p.1.val → rightBlock M v p = 0 := by
    intro p hp
    have hp' : p.1 ≠ o := fun hpo => (Nat.ne_of_gt hp) (congrArg Fin.val hpo)
    rw [hv]; simp [x,hp']
  have hj (w : List Λ) (hw : w ∈ f.support) : 2*w.length < j.val :=
    Nat.lt_succ_of_le (Finset.le_sup (f := fun w => 2*w.length) hw)
  have hout := (H.localBlock r).output hm.inj hd (le_sup_right.trans hc.le) hv'
    (hv.symm ▸ hx) (he.trans hv.symm) hz hr (hf M hm) (j,R.last,a) hj
  have hs := H.through_single (show o ≤ j from Nat.zero_le _) Y a (v := v) (congrFun hv)
  rw [hs, ← mul_assoc] at hout
  exact hout

end SubspaceLength.Linear
