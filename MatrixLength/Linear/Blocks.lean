module

public import MatrixLength.Linear.Projection
public import MatrixLength.Linear.Realization

@[expose] public section

namespace SubspaceLength.Linear

open Module Matrix
open scoped Pointwise

variable {K J σ τ ι : Type*} [Field K] {n : ℕ} {S : Submodule K (Mat K n)}

/-- Block matrices with independently chosen entries in the letter space S. -/
def blocks (J : Type*) (S : Submodule K (Mat K n)) :
    Submodule K (Matrix (J × Fin n) (J × Fin n) K) where
  carrier := {M | ∀ i j : J, M.submatrix (Prod.mk i) (Prod.mk j) ∈ S}
  zero_mem' := fun _ _ => S.zero_mem
  add_mem' := fun hx hy i j => S.add_mem (hx i j) (hy i j)
  smul_mem' := fun c _ hx i j => S.smul_mem c (hx i j)

section Generation

variable [DecidableEq J]

theorem one_mem_blocks (J : Type*) [DecidableEq J] (hs : (1 : Mat K n) ∈ S) :
    (1 : Matrix (J × Fin n) (J × Fin n) K) ∈ blocks J S := by
  intro i j
  change Realization.cell 1 i j ∈ S
  rw [Realization.cell_one]
  split
  · exact hs
  · exact S.zero_mem

variable [Fintype J]

/-- Products of single blocks yield all matrix units. -/
theorem blocks_full (hs : Generates S)
    (L : Subalgebra K (Matrix (J × Fin n) (J × Fin n) K))
    (hL : ∀ M ∈ blocks J S, M ∈ L) : L = ⊤ := by
  let place (i j : J) (A : Mat K n) : Matrix (J × Fin n) (J × Fin n) K :=
    Matrix.of fun x y => if x.1 = i ∧ y.1 = j then A x.2 y.2 else 0
  have cell_place (i j : J) (A : Mat K n) (u v : J) :
      Realization.cell (place i j A) u v = if u = i ∧ v = j then A else 0 := by
    ext x y
    by_cases h : u = i ∧ v = j <;> simp [Realization.cell, place, h]
  have mem (i j : J) {A : Mat K n} (ha : A ∈ S) : place i j A ∈ L := by
    apply hL
    intro u v
    change Realization.cell _ _ _ ∈ S
    rw [cell_place]
    split
    · exact ha
    · exact S.zero_mem
  have hp (k : ℕ) (A : Mat K n) (ha : A ∈ S ^ k) (i j : J) : place i j A ∈ L := by
    induction k generalizing A i j with
    | zero =>
      have h₀ : S ^ 0 ≤ S := (word_mono hs.1 (Nat.zero_le 1)).trans (pow_one S).le
      exact mem i j (h₀ ha)
    | succ k ih =>
      rw [pow_succ] at ha
      refine Submodule.mul_induction_on (C := fun A => place i j A ∈ L) ha ?_ ?_
      · intro B hb C hc
        have he : place i j (B * C) = place i i B * place i j C := by
          apply Realization.cell_ext
          intro u v
          rw [Realization.cell_mul]
          by_cases hu : u = i <;> by_cases hv : v = j <;>
            simp [cell_place, hu, hv, ite_mul, mul_ite]
        rw [he]
        exact L.mul_mem (ih B hb i i) (mem i j hc)
      · intro B C hb hc
        have he : place i j (B + C) = place i j B + place i j C := by
          ext x y
          simp only [place, Matrix.of_apply, Matrix.add_apply]
          split <;> simp
        rw [he]
        exact L.add_mem hb hc
  obtain ⟨k, hk⟩ := hs.2
  apply top_unique
  intro M _
  rw [Matrix.matrix_eq_sum_single M]
  refine L.sum_mem fun ⟨i,a⟩ _ => L.sum_mem fun ⟨j,b⟩ _ => ?_
  have he : Matrix.single (i,a) (j,b) (M (i,a) (j,b)) =
      place i j (Matrix.single a b (M (i,a) (j,b))) := by
    ext ⟨u,x⟩ ⟨v,y⟩
    simp only [place, Matrix.of_apply, Matrix.single_apply, Prod.mk.injEq]
    split_ifs <;> grind
  rw [he]
  exact hp k _ (by rw [hk]; exact Submodule.mem_top) i j

variable {D : blocks J S}

/-- A finite dimensional subalgebra containing the inverse contains D itself. -/
private theorem mem_of_inverse {L : Subalgebra K (Matrix (J × Fin n) (J × Fin n) K)}
    (hd : IsUnit D.val.det) (h : D.val⁻¹ ∈ L) : D.val ∈ L := by
  let f := (LinearMap.mulLeft K D.val⁻¹).restrict
    (show ∀ x ∈ L.toSubmodule, D.val⁻¹ * x ∈ L.toSubmodule from fun _ hx => L.mul_mem h hx)
  have hinj : Function.Injective f := by
    intro x y he
    have he' : D.val⁻¹ * x.val = D.val⁻¹ * y.val := congrArg Subtype.val he
    have he'' := congrArg (fun z => D.val * z) he'
    rw [Matrix.mul_nonsing_inv_cancel_left _ _ hd, Matrix.mul_nonsing_inv_cancel_left _ _ hd] at he''
    exact Subtype.ext he''
  obtain ⟨x, hx⟩ := (LinearMap.injective_iff_surjective.mp hinj) ⟨1, L.one_mem⟩
  have he : D.val⁻¹ * x.val = 1 := congrArg Subtype.val hx
  have hx' : x.val = D.val := by
    have := congrArg (fun z => D.val * z) he
    rwa [Matrix.mul_nonsing_inv_cancel_left _ _ hd, Matrix.mul_one] at this
  exact hx' ▸ x.property

noncomputable def principal (D M : blocks J S) := M.val * D.val⁻¹

theorem principal_full (hs : Generates S) (hd : IsUnit D.val.det) :
    Algebra.adjoin K (Set.range (principal D)) = ⊤ := by
  let L := Algebra.adjoin K (Set.range (principal D))
  have hmem (M : blocks J S) : M.val * D.val⁻¹ ∈ L :=
    Algebra.subset_adjoin (Set.mem_range_self M)
  have hI := hmem ⟨1, one_mem_blocks J hs.1⟩
  change 1 * D.val⁻¹ ∈ L at hI
  rw [Matrix.one_mul] at hI
  have hD := mem_of_inverse hd hI
  apply blocks_full hs
  intro M hM
  have he : M * D.val⁻¹ * D.val ∈ L := L.mul_mem (hmem ⟨M,hM⟩) hD
  rwa [Matrix.nonsing_inv_mul_cancel_right _ _ hd] at he

theorem principal_corner_full (hs : Generates S) (hd : IsUnit D.val.det) :
    Algebra.adjoin K (Set.range (fun M : blocks J S =>
      principal D ⟨1, one_mem_blocks J hs.1⟩ * principal D M)) = ⊤ := by
  let L := Algebra.adjoin K (Set.range (fun M : blocks J S => D.val⁻¹ * (M.val * D.val⁻¹)))
  have hmem (M : blocks J S) : D.val⁻¹ * (M.val * D.val⁻¹) ∈ L :=
    Algebra.subset_adjoin (Set.mem_range_self M)
  have hI := hmem D
  rw [Matrix.mul_nonsing_inv _ hd, Matrix.mul_one] at hI
  have hD := mem_of_inverse hd hI
  have hle : Algebra.adjoin K (Set.range (principal D)) ≤ L := by
    apply Algebra.adjoin_le_iff.mpr
    rintro _ ⟨M, rfl⟩
    have he := L.mul_mem hD (hmem M)
    rw [Matrix.mul_nonsing_inv_cancel_left _ _ hd] at he
    exact he
  rw [principal_full hs hd] at hle
  simp only [principal, Matrix.one_mul]
  exact top_unique hle

end Generation

section Separation

variable [Fintype σ] [DecidableEq σ] [Fintype τ] [DecidableEq τ]

private noncomputable def cornerSubst (K : Type*) [Field K] (b : ι) :
    FreeAlgebra K ι →ₐ[K] FreeAlgebra K ι :=
  FreeAlgebra.lift K (fun i => FreeAlgebra.ι K b * FreeAlgebra.ι K i)

private theorem lift_corner (A : ι → Matrix σ σ K) (b : ι) (p : FreeAlgebra K ι) :
    FreeAlgebra.lift K A (cornerSubst K b p) =
      FreeAlgebra.lift K (fun i => A b * A i) p := by
  have he : (FreeAlgebra.lift K A).comp (cornerSubst K b) =
      FreeAlgebra.lift K (fun i => A b * A i) := by
    ext i
    simp [cornerSubst]
  exact DFunLike.congr_fun he p

private noncomputable def cornerAction (B : ι → Matrix τ τ K) (b : ι) :
    FreeAlgebra K ι →ₐ[K] Module.End K (τ → K) :=
  Matrix.toLinAlgEquiv'.toAlgHom.comp (FreeAlgebra.lift K (fun i => B b * B i))

private theorem stable_corner (B : ι → Matrix τ τ K) (b : ι) :
    ActionStable (cornerAction B b).toRingHom (LinearMap.range (B b).mulVecLin) := by
  let ρ := cornerAction B b
  let H := LinearMap.range (B b).mulVecLin
  intro p
  change ∀ x ∈ H, ρ p x ∈ H
  induction p using FreeAlgebra.induction with
  | grade0 c =>
    intro x hx
    rw [Algebra.algebraMap_eq_smul_one, map_smul, map_one]
    exact H.smul_mem c hx
  | grade1 i =>
    intro x _
    change Matrix.toLinAlgEquiv' (FreeAlgebra.lift K (fun i => B b * B i)
      (FreeAlgebra.ι K i)) x ∈ H
    rw [FreeAlgebra.lift_ι_apply, Matrix.toLinAlgEquiv'_apply]
    exact ⟨B i *ᵥ x, Matrix.mulVec_mulVec _ _ _⟩
  | add p q hp hq =>
    intro x hx
    rw [map_add]
    exact H.add_mem (hp x hx) (hq x hx)
  | mul p q hp hq =>
    intro x hx
    rw [map_mul]
    exact hp _ (hq x hx)

/-- If the products A b * A i generate, then an image of b of smaller
    rank can be annihilated while retaining any prescribed multiple of A b. -/
theorem separate_rank_letter (A : ι → Matrix σ σ K) (B : ι → Matrix τ τ K) (b : ι)
    (hA : Algebra.adjoin K (Set.range (fun i => A b * A i)) = ⊤)
    (hr : (B b).rank < Fintype.card σ) (T : Matrix σ σ K) :
    ∃ f : List ι →₀ K, [] ∉ f.support ∧
      Finsupp.linearCombination K (fun w : List ι => (w.map A).prod) f = T * A b ∧
      Finsupp.linearCombination K (fun w : List ι => (w.map B).prod) f = 0 := by
  let e := Matrix.reindexAlgEquiv K K (Fintype.equivFin σ)
  let X := FreeAlgebra.lift K (fun i => A b * A i)
  have hx : Function.Surjective X := by
    rw [Algebra.adjoin_range_eq_range_freeAlgebra_lift] at hA
    intro M
    exact (show M ∈ X.range from hA.ge (show M ∈ (⊤ : Subalgebra K (Matrix σ σ K)) from trivial))
  let H := LinearMap.range (B b).mulVecLin
  have hdim : finrank K H < Fintype.card σ := hr
  have hs : SmallFactorsOn (cornerAction B b).toRingHom H (Fintype.card σ) := by
    intro U W hU _ _ _ _
    have := Submodule.finrank_mono hU
    omega
  obtain ⟨p, hp, hq⟩ := separate_small_factors (by omega : 0 < Fintype.card σ)
    (e.toAlgHom.comp X).toRingHom (e.surjective.comp hx) hs (stable_corner B b) (e T)
  have hp' : X p = T := e.injective hp
  obtain ⟨f, hf, hpol⟩ := positive_mul_letter (cornerSubst K b p) b
  refine ⟨f, hf, ?_, ?_⟩
  · rw [← lift_wordPolynomial, hpol, map_mul, lift_corner, FreeAlgebra.lift_ι_apply]
    exact congrArg (fun M => M * A b) hp'
  · rw [← lift_wordPolynomial, hpol, map_mul, lift_corner, FreeAlgebra.lift_ι_apply]
    apply Matrix.mulVec_injective
    funext x
    rw [← Matrix.mulVec_mulVec, Matrix.zero_mulVec]
    exact hq _ ⟨x,rfl⟩

variable [Fintype J] [DecidableEq J]

/-- Positive simultaneous separation in the principal block system. -/
theorem principal_separate (hs : Generates S) (D : blocks J S) (hd : IsUnit D.val.det)
    (R : blocks J S → Matrix τ τ K)
    (hr : (R ⟨1, one_mem_blocks J hs.1⟩).rank < Fintype.card J * n)
    (M₀ : Matrix (J × Fin n) (J × Fin n) K) :
    ∃ f : List (blocks J S) →₀ K, [] ∉ f.support ∧
      Finsupp.linearCombination K (fun w : List (blocks J S) => (w.map (principal D)).prod) f = M₀ ∧
      Finsupp.linearCombination K (fun w : List (blocks J S) => (w.map R).prod) f = 0 := by
  have hcard : (R ⟨1, one_mem_blocks J hs.1⟩).rank < Fintype.card (J × Fin n) := by
    rwa [Fintype.card_prod, Fintype.card_fin]
  obtain ⟨f, hf, h₁, h₂⟩ := separate_rank_letter (principal D) R
    ⟨1, one_mem_blocks J hs.1⟩ (principal_corner_full hs hd) hcard (M₀ * D.val)
  refine ⟨f, hf, ?_, h₂⟩
  rw [h₁]
  change M₀ * D.val * (1 * D.val⁻¹) = M₀
  rw [Matrix.one_mul, Matrix.mul_nonsing_inv_cancel_right _ _ hd]

end Separation

end SubspaceLength.Linear

/-! A single repeated pencil with two evaluations. On the principal
    system an arbitrary idempotent crosses the whole chain. On the
    second system the inverse vanishes beyond the first superdiagonal. -/

namespace SubspaceLength.Linear

open Matrix Realization

variable {K ι m J τ : Type*} [Field K] {n : ℕ} {S : Submodule K (Mat K n)}

/-- Each cell and each link use the same base letter d. -/
noncomputable def Realization.repeated {L : Type} [DecidableEq L]
    (C : Realization K ι L) (r : ℕ) (d : ι) (A : ι → Matrix m m K) :=
  C.cascade r (C.pencil (A d) A) (A d)

theorem Realization.repeated_unit {L : Type} [Fintype L] [DecidableEq L]
    [Fintype m] [DecidableEq m] (C : Realization K ι L) (r : ℕ) (d : ι)
    (A : ι → Matrix m m K) (hd : IsUnit (A d).det) : IsUnit (C.repeated r d A).det :=
  C.cascade_det_unit r (C.pencil_det_unit hd A) (A d)

variable [Fintype J] [DecidableEq J] [Fintype τ] [DecidableEq τ]

/-- Both evaluations of a cell on exactly the same alphabet and states. -/
structure PrincipalRealization (D : blocks J S) (R : blocks J S → Matrix τ τ K)
    (M₀ : Matrix (J × Fin n) (J × Fin n) K) {L : Type} [Fintype L] [DecidableEq L]
    (C : Realization K (blocks J S) L) : Prop where
  source_unit : ∀ r, IsUnit (C.repeated r D Subtype.val).det
  target_unit : ∀ r, IsUnit (C.repeated r D R).det
  through : ∀ {r} {i j : Fin r}, i ≤ j →
    cell (cell (C.repeated r D Subtype.val)⁻¹ i j) C.first C.last = D.val⁻¹ * M₀
  band : ∀ {r} {i j : Fin r}, i.val + 1 < j.val ∨ j < i →
    cell (C.repeated r D R)⁻¹ i j = 0

theorem principal_realize (hs : Generates S) (D : blocks J S) (hd : IsUnit D.val.det)
    (R : blocks J S → Matrix τ τ K) (hu : IsUnit (R D).det)
    (hr : (R ⟨1, one_mem_blocks J hs.1⟩).rank < Fintype.card J * n)
    (M₀ : Matrix (J × Fin n) (J × Fin n) K) (hm : M₀ * M₀ = M₀) :
    ∃ q : ℕ, ∃ C : Realization K (blocks J S) (Option (Fin q)),
      PrincipalRealization D R M₀ C := by
  let B := fun M => R M * (R D)⁻¹
  have hb : (B ⟨1, one_mem_blocks J hs.1⟩).rank < Fintype.card J * n :=
    (Matrix.rank_mul_le_left _ _).trans_lt hr
  obtain ⟨f, hf, he, hz⟩ := principal_separate hs D hd B hb M₀
  obtain ⟨q, C, hc⟩ := realize f hf
  refine ⟨q, C, fun r => C.repeated_unit r D Subtype.val hd, fun r => C.repeated_unit r D R hu,
    ?_, ?_⟩
  · intro r i j hij
    exact hc.pencil_through (A := Subtype.val) hd he hm hij
  · intro r i j hij
    exact hc.pencil_band (A := R) hu hz hij

end SubspaceLength.Linear

namespace SubspaceLength.Linear

open Matrix Module Maximum
open scoped Pointwise

noncomputable section

variable {K : Type*} [Field K] {n d : ℕ} {S V Z V' Z' : Submodule K (Mat K n)}
  {J : Type}

/-- Right multiplication restricted to two nested pairs and passed to their quotients. -/
def rightFactor (h : V * S ≤ Z) (h' : V' * S ≤ Z') :
    S →ₗ[K] Slice V' V →ₗ[K] Slice Z' Z where
  toFun A := (V.comap V'.subtype).mapQ (Z.comap Z'.subtype)
    (((LinearMap.mulRight K A.val).domRestrict V').codRestrict Z'
      (fun x => h' (Submodule.mul_mem_mul x.property A.property)))
    (fun _ hx => h (Submodule.mul_mem_mul hx A.property))
  map_add' A B := by
    apply LinearMap.ext
    rintro ⟨x⟩
    change Submodule.Quotient.mk (⟨x.val * (A.val + B.val), _⟩ : Z') =
      Submodule.Quotient.mk ((⟨x.val * A.val, _⟩ : Z') + ⟨x.val * B.val, _⟩)
    apply congrArg
    exact Subtype.ext (Matrix.mul_add _ _ _)
  map_smul' c A := by
    apply LinearMap.ext
    rintro ⟨x⟩
    change Submodule.Quotient.mk (⟨x.val * (c • A.val), _⟩ : Z') =
      Submodule.Quotient.mk (c • (⟨x.val * A.val, _⟩ : Z'))
    apply congrArg
    exact Subtype.ext (Matrix.mul_smul _ _ _)

theorem rightFactor_apply (h : V * S ≤ Z) (h' : V' * S ≤ Z') (A : S) (x : V') :
    rightFactor h h' A (Submodule.Quotient.mk x) =
      Submodule.Quotient.mk (⟨x.val * A.val, h' (Submodule.mul_mem_mul x.property A.property)⟩ : Z') :=
  rfl

/-- Read one block with its membership certificate. -/
def blockEntry (i j : J) : blocks J S →ₗ[K] S where
  toFun M := ⟨M.val.submatrix (Prod.mk i) (Prod.mk j), M.property i j⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def blockMap (J : Type) (F : S →ₗ[K] Mat K d) :
    blocks J S →ₗ[K] Matrix (J × Fin d) (J × Fin d) K where
  toFun M := Matrix.of fun i j => F (blockEntry i.1 j.1 M) i.2 j.2
  map_add' A B := by
    ext x y
    simp only [of_apply, map_add, Matrix.add_apply]
  map_smul' c A := by
    ext x y
    simp only [of_apply, map_smul, Matrix.smul_apply, RingHom.id_apply]

variable {P Q : Type*} [AddCommGroup P] [Module K P] [AddCommGroup Q] [Module K Q]

/-- Row matrix of a family of arrows. The input basis indexes the rows. -/
def rowMatrices (b : Basis (Fin d) K P) (c : Basis (Fin d) K Q) (F : S →ₗ[K] P →ₗ[K] Q) :
    S →ₗ[K] Mat K d where
  toFun A := (LinearMap.toMatrix b c (F A))ᵀ
  map_add' _ _ := by rw [map_add, map_add, Matrix.transpose_add]
  map_smul' _ _ := by rw [map_smul, map_smul, Matrix.transpose_smul, RingHom.id_apply]

abbrev deltaMatrix (h : V * S ≤ Z) (h' : V' * S ≤ Z') (b : Basis (Fin d) K (Slice V' V))
    (c : Basis (Fin d) K (Slice Z' Z)) : S →ₗ[K] Mat K d :=
  rowMatrices b c (rightFactor h h')

variable [Fintype J]

def blockApply (F : S →ₗ[K] P →ₗ[K] Q) (M : blocks J S) : (J → P) →ₗ[K] (J → Q) where
  toFun x i := ∑ j, F (blockEntry j i M) (x j)
  map_add' x y := by funext i; simp only [Pi.add_apply, map_add, Finset.sum_add_distrib]
  map_smul' c x := by funext i; simp only [Pi.smul_apply, map_smul, Finset.smul_sum, RingHom.id_apply]

theorem blockApply_apply (F : S →ₗ[K] P →ₗ[K] Q) (M : blocks J S) (x : J → P) (i : J) :
    blockApply F M x i = ∑ j, F (blockEntry j i M) (x j) := rfl

variable [DecidableEq J]

theorem coord_blockApply (F : S →ₗ[K] P →ₗ[K] Q) (M : blocks J S) (i j : J) :
    coord (blockApply F M) i j = F (blockEntry j i M) := by
  apply LinearMap.ext
  intro x
  change blockApply F M (Pi.single j x) i = _
  rw [blockApply_apply, Finset.sum_eq_single j]
  · simp
  · intro a _ ha
    simp [ha]
  · simp

theorem blockMap_rowMatrices (b : Basis (Fin d) K P) (c : Basis (Fin d) K Q)
    (F : S →ₗ[K] P →ₗ[K] Q) (M : blocks J S) :
    blockMap J (rowMatrices b c F) M =
      (LinearMap.toMatrix (productBasis J b) (productBasis J c) (blockApply F M))ᵀ := by
  ext ⟨i,x⟩ ⟨j,y⟩
  rw [Matrix.transpose_apply, block_toMatrix, coord_blockApply]
  rfl

theorem blockMap_rank (b : Basis (Fin d) K P) (c : Basis (Fin d) K Q)
    (F : S →ₗ[K] P →ₗ[K] Q) (M : blocks J S) :
    (blockMap J (rowMatrices b c F) M).rank = finrank K (LinearMap.range (blockApply F M)) := by
  rw [blockMap_rowMatrices, Matrix.rank_transpose, block_rank]

theorem blockMap_vecMul (b : Basis (Fin d) K P) (c : Basis (Fin d) K Q)
    (F : S →ₗ[K] P →ₗ[K] Q) (M : blocks J S) (x : J → P) :
    flat J b x ᵥ* blockMap J (rowMatrices b c F) M = flat J c (blockApply F M x) := by
  rw [blockMap_rowMatrices, Matrix.vecMul_transpose]
  exact LinearMap.toMatrix_mulVec_repr (productBasis J b) (productBasis J c) (blockApply F M) x

end
end SubspaceLength.Linear

/-! The underlying right action and the flattened row coordinates.
    The first tensor index is the input block index. -/

namespace SubspaceLength.Linear

open Module Matrix

noncomputable section

variable {K : Type*} [Field K] {n : ℕ} {S : Submodule K (Mat K n)}
  {J : Type} [Fintype J]

def rightLetters (S : Submodule K (Mat K n)) : S →ₗ[K] Module.End K (Mat K n) where
  toFun A := LinearMap.mulRight K A.val
  map_add' A B := LinearMap.ext fun X => Matrix.mul_add X A.val B.val
  map_smul' c A := LinearMap.ext fun X => Matrix.mul_smul X c A.val

def rightBlock (M : blocks J S) : Module.End K (J → Mat K n) :=
  blockApply (rightLetters S) M

theorem rightBlock_apply (M : blocks J S) (x : J → Mat K n) (i : J) :
    rightBlock M x i = ∑ j, x j * (blockEntry j i M).val := rfl

omit [Fintype J] in
def readRow (x : J → Mat K n) (a : Fin n) (p : J × Fin n) : K := x p.1 a p.2

theorem rightBlock_row (M : blocks J S) (x : J → Mat K n) (a : Fin n) :
    readRow (rightBlock M x) a = readRow x a ᵥ* M.val := by
  funext ⟨i,b⟩
  rw [readRow, rightBlock_apply, Matrix.sum_apply, Matrix.vecMul, dotProduct, Fintype.sum_prod_type]
  exact Finset.sum_congr rfl fun _ _ => rfl

variable [DecidableEq J]

theorem rightBlock_injective_iff (hn : 0 < n) (M : blocks J S) :
    Function.Injective (rightBlock M) ↔ IsUnit M.val.det := by
  rw [← Matrix.isUnit_iff_isUnit_det, ← Matrix.vecMul_injective_iff_isUnit]
  constructor
  · intro h x y he
    let fill := fun v : J × Fin n → K => fun i => Matrix.of fun _ b : Fin n => v (i,b)
    have he' : rightBlock M (fill x) = rightBlock M (fill y) := by
      funext i
      ext a b
      change readRow (rightBlock M (fill x)) a (i,b) = readRow (rightBlock M (fill y)) a (i,b)
      rw [rightBlock_row, rightBlock_row]
      exact congrFun he (i,b)
    have hx := h he'
    funext ⟨i,b⟩
    exact congrArg (fun z : J → Mat K n => z i ⟨0,hn⟩ b) hx
  · intro h x y he
    funext i
    ext a b
    have he' := congrArg (fun z => readRow z a) he
    rw [rightBlock_row, rightBlock_row] at he'
    exact congrFun (h he') (i,b)

theorem rightBlock_row_solve {M : blocks J S} (hm : IsUnit M.val.det)
    {x y : J → Mat K n} (he : rightBlock M x = y) (a : Fin n) :
    readRow x a = readRow y a ᵥ* M.val⁻¹ := by
  rw [← he, rightBlock_row, Matrix.vecMul_vecMul, Matrix.mul_nonsing_inv _ hm, Matrix.vecMul_one]

end
end SubspaceLength.Linear

/-! The rank induced by the identity on the two quotients is the dimension of (V' + Z) / Z. -/

namespace SubspaceLength.Linear

open Matrix Module Maximum
open scoped Pointwise

variable {K : Type*} [Field K] {n d : ℕ} {S V Z V' Z' : Submodule K (Mat K n)}
  {J : Type} [DecidableEq J]

theorem rightFactor_one_rank (hs : (1 : Mat K n) ∈ S) (h : V * S ≤ Z) (h' : V' * S ≤ Z') :
    finrank K (LinearMap.range (rightFactor h h' ⟨1,hs⟩)) + finrank K Z =
      finrank K ↥(V' ⊔ Z) := by
  let p := (V.comap V'.subtype).mkQ
  let f := rightFactor h h' ⟨1,hs⟩
  have hk : LinearMap.ker (f.comp p) = Z.comap V'.subtype := by
    ext x
    rw [LinearMap.mem_ker, LinearMap.comp_apply]
    change rightFactor h h' ⟨1,hs⟩ (Submodule.Quotient.mk x) = 0 ↔ _
    rw [rightFactor_apply, Submodule.Quotient.mk_eq_zero]
    change x.val * 1 ∈ Z ↔ x.val ∈ Z
    rw [Matrix.mul_one]
  have h₁ := (f.comp p).finrank_range_add_finrank_ker
  have hp : LinearMap.range p = ⊤ := Submodule.range_mkQ _
  rw [LinearMap.range_comp, hp, Submodule.map_top, hk,
    ← Submodule.finrank_map_subtype_eq V', Submodule.map_comap_subtype] at h₁
  have h₂ := Submodule.finrank_sup_add_finrank_inf_eq V' Z
  change finrank K (LinearMap.range f) + finrank K Z = _
  omega

theorem blockEntry_one (hs : (1 : Mat K n) ∈ S) (i j : J) :
    blockEntry i j (⟨1, one_mem_blocks J hs⟩ : blocks J S) =
      if i = j then (⟨1,hs⟩ : S) else 0 := by
  apply Subtype.ext
  change Realization.cell (1 : Matrix (J × Fin n) (J × Fin n) K) i j = _
  rw [Realization.cell_one]
  split <;> rfl

variable [Fintype J]

theorem blockApply_one {P Q : Type*} [AddCommGroup P] [Module K P] [AddCommGroup Q] [Module K Q]
    (hs : (1 : Mat K n) ∈ S) (F : S →ₗ[K] P →ₗ[K] Q) (x : J → P) (i : J) :
    blockApply F ⟨1, one_mem_blocks J hs⟩ x i = F ⟨1,hs⟩ (x i) := by
  rw [blockApply_apply, Finset.sum_eq_single i]
  · rw [blockEntry_one hs, ite_eq_left rfl]
  · intro j _ hj
    rw [blockEntry_one hs, ite_eq_right hj, map_zero, LinearMap.zero_apply]
  · simp

theorem blockMap_delta_rank_lt [Nonempty J] (hs : (1 : Mat K n) ∈ S)
    (h : V * S ≤ Z) (h' : V' * S ≤ Z')
    (b : Basis (Fin d) K (Slice V' V)) (c : Basis (Fin d) K (Slice Z' Z))
    (hsup : finrank K ↥(V' ⊔ Z) < n + finrank K Z) :
    (blockMap J (deltaMatrix h h' b c) ⟨1, one_mem_blocks J hs⟩).rank < Fintype.card J * n := by
  let L := LinearMap.range (rightFactor h h' ⟨1,hs⟩)
  have hdim : finrank K L < n :=
    Nat.lt_of_add_lt_add_right ((rightFactor_one_rank hs h h').trans_lt hsup)
  have hr : LinearMap.range (blockApply (rightFactor h h') ⟨1, one_mem_blocks J hs⟩) ≤ copies J L := by
    rintro _ ⟨x, rfl⟩
    apply mem_copies.mpr
    intro i
    rw [blockApply_one hs]
    exact ⟨x i, rfl⟩
  rw [deltaMatrix, blockMap_rank]
  refine (Submodule.finrank_mono hr).trans_lt ?_
  rw [dim_copies]
  exact Nat.mul_lt_mul_of_pos_left hdim Fintype.card_pos

end SubspaceLength.Linear
