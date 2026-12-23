module

public import Mathlib.Algebra.MvPolynomial.Funext
public import Mathlib.LinearAlgebra.Matrix.Rank
public import MatrixLength.Linear.Maximum
public import MatrixLength.Linear.Twists

@[expose] public section

/-! Coordinates of a block pencil in arbitrary finite bases. -/
namespace SubspaceLength.Linear.Maximum
open Module Matrix
noncomputable section

variable {K V W Λ m n : Type*} [Field K] [AddCommGroup V] [Module K V]
  [AddCommGroup W] [Module K W] {J : Type} [Fintype J] [DecidableEq J]
  [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]

def flat (J : Type) (b : Basis n K V) : (J → V) ≃ₗ[K] (J × n → K) where
  toFun x p := b.equivFun (x p.1) p.2
  invFun y j := b.equivFun.symm (fun i => y (j,i))
  left_inv x := funext fun i => b.equivFun.symm_apply_apply (x i)
  right_inv y := funext fun ⟨j,i⟩ => congrFun (b.equivFun.apply_symm_apply (fun a => y (j,a))) i
  map_add' x y := by ext; simp
  map_smul' c x := by ext; simp

def productBasis (J : Type) [Fintype J] (b : Basis n K V) : Basis (J × n) K (J → V) :=
  Basis.ofEquivFun (flat J b)

theorem productBasis_apply (b : Basis n K V) (j : J) (a : n) :
    productBasis J b (j,a) = Pi.single j (b a) := by
  apply (flat J b).injective
  unfold productBasis
  rw [Basis.coe_ofEquivFun]
  change flat J b ((flat J b).symm _) = _
  rw [LinearEquiv.apply_symm_apply]
  funext ⟨i,c⟩
  by_cases h : i = j
  · subst i
    simp [flat, Pi.single_apply, Basis.equivFun_apply, Basis.repr_self,
      Finsupp.single_apply, eq_comm]
  · simp [flat, h]

omit [DecidableEq m] in
theorem block_toMatrix (b : Basis n K V) (c : Basis m K W)
    (P : (J → V) →ₗ[K] (J → W)) (i j : J) (r : m) (s : n) :
    LinearMap.toMatrix (productBasis J b) (productBasis J c) P (i,r) (j,s) =
      LinearMap.toMatrix b c (coord P i j) r s := by
  rw [LinearMap.toMatrix_apply, productBasis_apply, LinearMap.toMatrix_apply]
  rfl

omit [DecidableEq J] [DecidableEq m] in
theorem block_rank (b : Basis n K V) (c : Basis m K W)
    (P : (J → V) →ₗ[K] (J → W)) [DecidableEq J] :
    (LinearMap.toMatrix (productBasis J b) (productBasis J c) P).rank =
      finrank K (LinearMap.range P) := by
  rw [Matrix.rank_eq_finrank_range_toLin _ (productBasis J c) (productBasis J b),
    Matrix.toLin_toMatrix]

variable [Fintype Λ] {L : Submodule K (V →ₗ[K] W)}

def polynomialMatrix (J : Type) (A : Λ → Matrix m n K) :
    Matrix (J × m) (J × n) (MvPolynomial (Λ × J × J) K) :=
  Matrix.of fun r s => ∑ l, MvPolynomial.X (l,r.1,s.1) * MvPolynomial.C (A l r.2 s.2)

omit [DecidableEq m] in
theorem toMatrix_of_legal (b : Basis n K V) (c : Basis m K W)
    {A : Λ → (V →ₗ[K] W)} {P : (J → V) →ₗ[K] (J → W)}
    (hs : Submodule.span K (Set.range A) = L) (hp : Legal L P) :
    ∃ x : Λ × J × J → K, LinearMap.toMatrix (productBasis J b) (productBasis J c) P =
      (polynomialMatrix J (LinearMap.toMatrix b c ∘ A)).map (MvPolynomial.eval x) := by
  subst L
  have hc (i j : J) : ∃ d : Λ → K, ∑ l, d l • A l = coord P i j :=
    (Submodule.mem_span_range_iff_exists_fun K).mp (hp i j)
  choose d hd using hc
  refine ⟨fun a => d a.2.1 a.2.2 a.1, ?_⟩
  ext ⟨i,r⟩ ⟨j,s⟩
  rw [block_toMatrix, ← hd]
  simp [polynomialMatrix, Matrix.sum_apply]

omit [DecidableEq m] in
theorem legal_of_eval (b : Basis n K V) (c : Basis m K W)
    {A : Λ → (V →ₗ[K] W)} (hs : Submodule.span K (Set.range A) = L)
    (x : Λ × J × J → K) :
    ∃ P : (J → V) →ₗ[K] (J → W), Legal L P ∧
      LinearMap.toMatrix (productBasis J b) (productBasis J c) P =
        (polynomialMatrix J (LinearMap.toMatrix b c ∘ A)).map (MvPolynomial.eval x) := by
  let M := (polynomialMatrix J (LinearMap.toMatrix b c ∘ A)).map (MvPolynomial.eval x)
  let P := Matrix.toLin (productBasis J b) (productBasis J c) M
  have hp : LinearMap.toMatrix (productBasis J b) (productBasis J c) P = M :=
    LinearMap.toMatrix_toLin _ _ _
  refine ⟨P, ?_, hp⟩
  intro i j
  have he : coord P i j = ∑ l, x (l,i,j) • A l := by
    apply (LinearMap.toMatrix b c).injective
    ext r s
    rw [← block_toMatrix, hp]
    simp [M, polynomialMatrix, Matrix.sum_apply]
  rw [he, ← hs]
  exact Submodule.sum_mem _ fun l _ => Submodule.smul_mem _ _
    (Submodule.subset_span (Set.mem_range_self l))

end
end SubspaceLength.Linear.Maximum

/-! Block evaluation of a linear pencil after extension of scalars. -/
namespace SubspaceLength.Linear.Maximum
open Module Matrix TensorProduct
noncomputable section

variable {K F V W Λ m n : Type*} [Field K] [Field F] [Algebra K F]
  [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
  [Fintype Λ] {J : Type} [Fintype J]

def blow (A : Λ → V →ₗ[K] W) (y : Λ × J × J → F) :
    (J → F ⊗[K] V) →ₗ[F] (J → F ⊗[K] W) where
  toFun x i := ∑ j, ∑ l, y (l,i,j) • (A l).baseChange F (x j)
  map_add' x z := by
    funext i
    simp [smul_add, Finset.sum_add_distrib]
  map_smul' c x := by
    funext i
    simp only [Pi.smul_apply, map_smul, RingHom.id_apply, Finset.smul_sum]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => smul_comm _ _ _

theorem blow_apply (A : Λ → V →ₗ[K] W) (y : Λ × J × J → F)
    (x : J → F ⊗[K] V) (i : J) :
    blow A y x i = ∑ j, ∑ l, y (l,i,j) • (A l).baseChange F (x j) := rfl

variable [DecidableEq J] [Fintype m] [Fintype n] [DecidableEq n]

theorem blow_coord (A : Λ → V →ₗ[K] W) (y : Λ × J × J → F) (i j : J) :
    coord (blow A y) i j = ∑ l, y (l,i,j) • (A l).baseChange F := by
  apply LinearMap.ext
  intro x
  change blow A y (Pi.single j x) i = _
  rw [blow_apply, Finset.sum_eq_single j]
  · simp [LinearMap.sum_apply]
  · intro a _ ha
    simp [ha]
  · simp

theorem blow_matrix (b : Basis n K V) (c : Basis m K W)
    (A : Λ → V →ₗ[K] W) (y : Λ × J × J → F) :
    LinearMap.toMatrix (productBasis J (b.baseChange F)) (productBasis J (c.baseChange F))
      (blow A y) =
        (polynomialMatrix J (LinearMap.toMatrix b c ∘ A)).map (MvPolynomial.aeval y) := by
  ext ⟨i,r⟩ ⟨j,s⟩
  rw [block_toMatrix, blow_coord, map_sum]
  simp only [Matrix.sum_apply, map_smul, Matrix.smul_apply, smul_eq_mul, LinearMap.toMatrix_apply,
    Basis.baseChange_apply, LinearMap.baseChange_tmul, Basis.baseChange_repr_tmul,
    polynomialMatrix, Matrix.map_apply, of_apply, Function.comp_apply, map_sum, map_mul,
    MvPolynomial.aeval_X, MvPolynomial.aeval_C, Algebra.smul_def, mul_one]

theorem blow_rank (b : Basis n K V) (c : Basis m K W)
    (A : Λ → V →ₗ[K] W) (y : Λ × J × J → F) :
    finrank F (LinearMap.range (blow A y)) =
      ((polynomialMatrix J (LinearMap.toMatrix b c ∘ A)).map (MvPolynomial.aeval y)).rank := by
  rw [← blow_matrix, block_rank]

end
end SubspaceLength.Linear.Maximum

/-! Equality of the generic rank with the maximum rank over an infinite
base field. Compression to an identity matrix avoids choosing minors. -/
namespace SubspaceLength.Linear.Maximum
open Module Matrix MvPolynomial

variable {K F σ m n : Type*} [Field K] [Field F] [Algebra K F]
  [Fintype m] [Fintype n] [DecidableEq m]

/-- Two-sided compression for arbitrary finite types. -/
theorem identity_compression (M : Matrix m n K) :
    ∃ (L : Matrix (Fin M.rank) m K) (R : Matrix n (Fin M.rank) K),
      L * M * R = 1 := by
  let U := LinearMap.range M.mulVecLin
  let e : U ≃ₗ[K] (Fin M.rank → K) := (finBasis K U).equivFun
  obtain ⟨l, hl⟩ := U.subtype.exists_leftInverse_of_injective U.ker_subtype
  obtain ⟨r, hr⟩ := M.mulVecLin.rangeRestrict.exists_rightInverse_of_surjective
    M.mulVecLin.range_rangeRestrict
  refine ⟨LinearMap.toMatrix' (e.toLinearMap.comp l),
    LinearMap.toMatrix' (r.comp e.symm.toLinearMap), Matrix.mulVec_injective ?_⟩
  funext v
  rw [← mulVec_mulVec, ← mulVec_mulVec, one_mulVec, LinearMap.toMatrix'_mulVec,
    LinearMap.toMatrix'_mulVec, LinearMap.comp_apply, LinearMap.comp_apply]
  have h₁ : M *ᵥ r (e.symm v) = U.subtype (e.symm v) :=
    congrArg U.subtype (LinearMap.congr_fun hr (e.symm v))
  have h₂ : l (U.subtype (e.symm v)) = e.symm v := LinearMap.congr_fun hl (e.symm v)
  change e (l (M *ᵥ r (e.symm v))) = v
  rw [h₁, h₂, e.apply_symm_apply]

omit [DecidableEq m] in
private theorem compression_bound {d : ℕ}
    {A : Matrix m n K} {L : Matrix (Fin d) m K} {R : Matrix n (Fin d) K}
    (h : (L*A*R).det ≠ 0) : d ≤ A.rank := by
  have h₁ := rank_of_det_ne_zero h
  rw [Fintype.card_fin] at h₁
  exact h₁.ge.trans ((rank_mul_le_left _ _).trans (rank_mul_le_right _ _))

/-- Specialization cannot increase rank at an algebraically independent point. -/
theorem rank_le_generic (A : Matrix m n (MvPolynomial σ K))
    {y : σ → F} (hy : AlgebraicIndependent K y) (x : σ → K) :
    (A.map (eval x)).rank ≤ (A.map (aeval y)).rank := by
  let M := A.map (eval x)
  obtain ⟨L,R,he⟩ := identity_compression M
  let N := L.map (C (σ := σ)) * A * R.map (C (σ := σ))
  have hx : N.map (eval x) = 1 := by
    unfold N
    rw [Matrix.map_mul, Matrix.map_mul]
    have hl : (L.map (C (σ := σ))).map (eval x) = L := by ext; simp
    have hr : (R.map (C (σ := σ))).map (eval x) = R := by ext; simp
    rw [hl, hr]
    exact he
  have hd : N.det ≠ 0 := by
    intro hz
    have heq : eval x N.det = (N.map (eval x)).det := RingHom.map_det _ _
    rw [hz, map_zero, hx, det_one] at heq
    exact zero_ne_one heq
  have hh : (N.map (aeval y)).det ≠ 0 := by
    have heq : aeval y N.det = (N.map (aeval y)).det := AlgHom.map_det _ _
    rw [← heq]
    exact fun h => hd (hy.eq_zero_of_aeval_eq_zero _ h)
  unfold N at hh
  rw [Matrix.map_mul, Matrix.map_mul] at hh
  exact compression_bound hh

/-- The converse over an infinite field uses auxiliary variables for the
two compression matrices, so neither of them needs to descend to K. -/
theorem generic_specialization [Infinite K] (A : Matrix m n (MvPolynomial σ K))
    (y : σ → F) :
    ∃ x : σ → K, (A.map (aeval y)).rank ≤ (A.map (eval x)).rank := by
  let M := A.map (aeval y)
  let d := M.rank
  let I := σ ⊕ (Fin d × m) ⊕ (n × Fin d)
  let inc : σ → I := Sum.inl
  let L : Matrix (Fin d) m (MvPolynomial I K) :=
    Matrix.of fun i j => X (.inr (.inl (i,j)))
  let R : Matrix n (Fin d) (MvPolynomial I K) :=
    Matrix.of fun i j => X (.inr (.inr (i,j)))
  let B := L * A.map (rename inc) * R
  obtain ⟨P,Q,he⟩ := identity_compression M
  let z : I → F := Sum.elim y (Sum.elim (fun ij => P ij.1 ij.2) (fun ij => Q ij.1 ij.2))
  have hl : L.map (aeval z) = P := by ext; simp [L,z]
  have hr : R.map (aeval z) = Q := by ext; simp [R,z]
  have ha : (A.map (rename inc)).map (aeval z) = M := by
    ext i j
    exact aeval_rename inc z (A i j)
  have hn : B.det ≠ 0 := by
    have hh : aeval z B.det = (B.map (aeval z)).det := AlgHom.map_det _ _
    intro hz
    rw [hz, map_zero] at hh
    unfold B at hh
    rw [Matrix.map_mul, Matrix.map_mul, hl, hr, ha, he, det_one] at hh
    exact zero_ne_one hh
  have hex : ∃ w : I → K, eval w B.det ≠ 0 := by
    by_contra! h
    exact hn (MvPolynomial.funext fun w => by rw [h, map_zero])
  obtain ⟨w,hw⟩ := hex
  have heq : eval w B.det = (B.map (eval w)).det := RingHom.map_det _ _
  rw [heq] at hw
  have hA : (A.map (rename inc)).map (eval w) = A.map (eval (w ∘ inc)) := by
    ext i j
    exact eval_rename inc w (A i j)
  unfold B at hw
  rw [Matrix.map_mul, Matrix.map_mul, hA] at hw
  exact ⟨w ∘ inc, compression_bound hw⟩

end SubspaceLength.Linear.Maximum

/-! A generic evaluation of a block pencil has the maximum rank computed
over the infinite base field. The extension field may be arbitrary. -/

namespace SubspaceLength.Linear.Maximum
open Module Matrix TensorProduct

variable {K F V W Λ : Type*} [Field K] [Infinite K] [Field F] [Algebra K F]
  [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
  [Fintype Λ] {q : ℕ} [FiniteDimensional K V] [FiniteDimensional K W]

theorem blow_rank_eq {L : Submodule K (V →ₗ[K] W)} {A : Λ → V →ₗ[K] W}
    (hs : Submodule.span K (Set.range A) = L)
    {y : Λ × Fin q × Fin q → F} (hy : AlgebraicIndependent K y) :
    finrank F (LinearMap.range (blow A y)) = blockRank L q := by
  classical
  let b := finBasis K V
  let c := finBasis K W
  let M := polynomialMatrix (Fin q) (LinearMap.toMatrix b c ∘ A)
  rw [blow_rank b c]
  apply le_antisymm
  · obtain ⟨x,hx⟩ := generic_specialization M y
    obtain ⟨P,hp,he⟩ := legal_of_eval b c hs x
    change (M.map (MvPolynomial.aeval y)).rank ≤ _
    apply hx.trans
    change (M.map (MvPolynomial.eval x)).rank ≤ _
    have hh : LinearMap.toMatrix (productBasis (Fin q) b) (productBasis (Fin q) c) P =
        M.map (MvPolynomial.eval x) := he
    rw [← hh, block_rank]
    exact finrank_le_blockRank hp
  · obtain ⟨P,hp,he⟩ := blockRank_attained L q
    obtain ⟨x,hx⟩ := toMatrix_of_legal b c hs hp
    rw [← he, ← block_rank b c P, hx]
    exact rank_le_generic _ hy x

theorem shift_rank_eq {L : Submodule K (V →ₗ[K] W)} {A : Λ → V →ₗ[K] W}
    (hs : Submodule.span K (Set.range A) = L) (q : ℕ) :
    finrank (Shift.FieldOf K Λ q) (LinearMap.range (blow A (Shift.entry K Λ q))) =
      blockRank L q :=
  blow_rank_eq hs (Shift.independent K Λ q)

end SubspaceLength.Linear.Maximum

/-! The cyclic shift on scalar extensions, natural for all maps defined
over the base field. Right multiplication by the generic pencil commutes
with this shift. -/

namespace SubspaceLength.Linear.Shift
open Module TensorProduct
noncomputable section

variable {K : Type*} [Field K] {Λ : Type*} {q : ℕ}

theorem sigma_base (a : K) :
    (twist K Λ q).σ (algebraMap K (FieldOf K Λ q) a) = algebraMap K (FieldOf K Λ q) a := by
  have he : algebraMap K (FieldOf K Λ q) a =
      RatFunc.C (inc K Λ q (MvPolynomial.C a)) := rfl
  rw [he]
  change Rational.lift (back K Λ q) _ = _
  rw [Rational.lift_C]
  have hh : rotate K Λ q (inc K Λ q (MvPolynomial.C a)) = inc K Λ q (MvPolynomial.C a) := by
    rw [rotate_poly, MvPolynomial.rename_C]
  exact congrArg RatFunc.C ((congrArg (back K Λ q) hh.symm).trans (back_rotate K Λ q _))

def coeffMap (K : Type*) [Field K] (Λ : Type*) (q : ℕ) :
    FieldOf K Λ q →ₗ[K] FieldOf K Λ q where
  toFun := (twist K Λ q).σ
  map_add' := map_add _
  map_smul' c x := by rw [RingHom.id_apply, Algebra.smul_def, Algebra.smul_def, map_mul, sigma_base]

variable {V W : Type*} [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]

def tensorMap (K : Type*) [Field K] (Λ : Type*) (q : ℕ)
    (V : Type*) [AddCommGroup V] [Module K V] :
    (FieldOf K Λ q ⊗[K] V) →ₗ[K] (FieldOf K Λ q ⊗[K] V) :=
  TensorProduct.map (coeffMap K Λ q) LinearMap.id

theorem tensor_tmul (a : FieldOf K Λ q) (x : V) :
    tensorMap K Λ q V (a ⊗ₜ[K] x) = (twist K Λ q).σ a ⊗ₜ[K] x := rfl

theorem tensor_smul (a : FieldOf K Λ q) (x : FieldOf K Λ q ⊗[K] V) :
    tensorMap K Λ q V (a • x) = (twist K Λ q).σ a • tensorMap K Λ q V x := by
  induction x using TensorProduct.inductionOn with
  | add x y hx hy => rw [smul_add, map_add, map_add, smul_add, hx, hy]
  | tmul b y =>
    rw [smul_tmul', tensor_tmul, tensor_tmul, smul_tmul', smul_eq_mul, smul_eq_mul, map_mul]

theorem tensor_natural (B : V →ₗ[K] W) (x : FieldOf K Λ q ⊗[K] V) :
    tensorMap K Λ q W (B.baseChange (FieldOf K Λ q) x) =
      B.baseChange (FieldOf K Λ q) (tensorMap K Λ q V x) := by
  induction x using TensorProduct.inductionOn with
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul a v => rfl

def tensorShift (K : Type*) [Field K] (Λ : Type*) (q : ℕ)
    (V : Type*) [AddCommGroup V] [Module K V] :
    (Fin q → FieldOf K Λ q ⊗[K] V) →+ (Fin q → FieldOf K Λ q ⊗[K] V) where
  toFun x i := weight (twist K Λ q).u i • tensorMap K Λ q V (x (turn i))
  map_zero' := by funext i; simp
  map_add' := by intros; funext i; simp [smul_add]

theorem tensorShift_apply (x : Fin q → FieldOf K Λ q ⊗[K] V) (i : Fin q) :
    tensorShift K Λ q V x i = weight (twist K Λ q).u i • tensorMap K Λ q V (x (turn i)) := rfl

theorem tensor_repr {α : Type*} (b : Basis α K V) (x : FieldOf K Λ q ⊗[K] V) (i : α) :
    (b.baseChange (FieldOf K Λ q)).repr (tensorMap K Λ q V x) i =
      (twist K Λ q).σ ((b.baseChange (FieldOf K Λ q)).repr x i) := by
  induction x using TensorProduct.inductionOn with
  | add x y hx hy => simp only [map_add, Finsupp.add_apply, hx, hy]
  | tmul a v =>
    rw [tensor_tmul, Basis.baseChange_repr_tmul, Basis.baseChange_repr_tmul,
      Algebra.smul_def, Algebra.smul_def, map_mul, sigma_base]

theorem tensor_twisted (K : Type*) [Field K] (Λ : Type*) (q : ℕ)
    (V : Type*) [AddCommGroup V] [Module K V] [FiniteDimensional K V] :
    Twisted (twist K Λ q) (tensorShift K Λ q V) := by
  constructor
  · intro c x
    funext i
    rw [tensorShift_apply, Pi.smul_apply, tensor_smul, Pi.smul_apply, tensorShift_apply,
      smul_comm]
  · intro x
    let b := finBasis K V
    let β := b.baseChange (FieldOf K Λ q)
    let z := fun j a => β.repr (x j) a
    have ht (k : ℕ) (j : Fin q) (a : Fin (finrank K V)) :
        β.repr ((tensorShift K Λ q V)^[k] x j) a = (block (twist K Λ q))^[k] z j a := by
      induction k generalizing j with
      | zero => rfl
      | succ k ih =>
        rw [Function.iterate_succ_apply', Function.iterate_succ_apply', tensorShift_apply,
          block_apply, map_smul, Finsupp.smul_apply, smul_eq_mul, ← ih]
        exact congrArg (_ * ·) (tensor_repr b _ _)
    funext j
    apply β.repr.injective
    ext a
    rw [ht, (twist_block K Λ q _).cycle]
    simp only [Pi.smul_apply, map_smul, Finsupp.smul_apply, z]

theorem tensorShift_blow [Fintype Λ] (A : Λ → V →ₗ[K] W)
    (x : Fin q → FieldOf K Λ q ⊗[K] V) :
    tensorShift K Λ q W (Maximum.blow A (entry K Λ q) x) =
      Maximum.blow A (entry K Λ q) (tensorShift K Λ q V x) := by
  funext i
  rw [tensorShift_apply, Maximum.blow_apply, Maximum.blow_apply, map_sum, Finset.smul_sum]
  have bij : Function.Bijective (turn (q := q)) := Finite.injective_iff_bijective.mp turn_inj
  refine Fintype.sum_bijective turn bij _ _ ?_ |>.symm
  intro j
  rw [map_sum, Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro l _
  rw [tensorShift_apply, map_smul, tensor_smul, tensor_natural, smul_smul, smul_smul, covariance]

end
end SubspaceLength.Linear.Shift
