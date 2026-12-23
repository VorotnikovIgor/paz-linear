module

public import MatrixLength.Linear.Copies

@[expose] public section

/-! Affine linear systems at independent parameters. If a fixed right
hand side is attainable generically, it remains attainable at every
specialization at which the homogeneous linear map is injective. -/

namespace SubspaceLength.Linear.Affine
open Module TensorProduct Matrix
noncomputable section

variable {K F U W σ : Type*} [Field K] [Field F] [Algebra K F]
  [AddCommGroup U] [Module K U] [AddCommGroup W] [Module K W] [Fintype σ]

/-- An affine family after scalar extension. -/
def pencil (A : U →ₗ[K] W) (B : σ → U →ₗ[K] W) (y : σ → F) :
    (F ⊗[K] U) →ₗ[F] (F ⊗[K] W) :=
  A.baseChange F + ∑ i, y i • (B i).baseChange F

theorem pencil_tmul (A : U →ₗ[K] W) (B : σ → U →ₗ[K] W) (y : σ → F)
    (c : F) (u : U) :
    pencil A B y (c ⊗ₜ[K] u) =
      (c ⊗ₜ[K] A u) + ∑ i, y i • (c ⊗ₜ[K] B i u) := by
  simp only [pencil, LinearMap.add_apply, LinearMap.sum_apply, LinearMap.smul_apply,
    LinearMap.baseChange_tmul]

section
variable {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]

private def entries (b : Basis n K U) (c : Basis m K W) (A : U →ₗ[K] W)
    (B : σ → U →ₗ[K] W) : Matrix m n (MvPolynomial σ K) :=
  Matrix.of fun i j => MvPolynomial.C (c.repr (A (b j)) i) +
    ∑ t, MvPolynomial.X t * MvPolynomial.C (c.repr (B t (b j)) i)

private theorem eval_entries (b : Basis n K U) (c : Basis m K W)
    (A : U →ₗ[K] W) (B : σ → U →ₗ[K] W) (x : σ → K) :
    (entries b c A B).map (MvPolynomial.eval x) =
      LinearMap.toMatrix b c (A + ∑ i, x i • B i) := by
  ext i j
  simp [entries, LinearMap.toMatrix_apply, LinearMap.sum_apply]

private theorem aeval_entries (b : Basis n K U) (c : Basis m K W)
    (A : U →ₗ[K] W) (B : σ → U →ₗ[K] W) (y : σ → F) :
    (entries b c A B).map (MvPolynomial.aeval y) =
      LinearMap.toMatrix (b.baseChange F) (c.baseChange F) (pencil A B y) := by
  ext i j
  simp only [entries, Matrix.map_apply, Matrix.of_apply, map_add, map_sum, map_mul,
    MvPolynomial.aeval_C, MvPolynomial.aeval_X, LinearMap.toMatrix_apply,
    Basis.baseChange_apply, pencil_tmul, Finsupp.add_apply, Finsupp.finsetSum_apply,
    map_smul, Finsupp.smul_apply, Basis.baseChange_repr_tmul,
    Algebra.smul_def, mul_one]
  rfl

end

variable [FiniteDimensional K U] [FiniteDimensional K W]

/-- The rank comparison uses the polynomial matrix in any pair of bases. -/
theorem rank_le_generic (A : U →ₗ[K] W) (B : σ → U →ₗ[K] W)
    {y : σ → F} (hy : AlgebraicIndependent K y) (x : σ → K) :
    finrank K (LinearMap.range (A + ∑ i, x i • B i)) ≤
      finrank F (LinearMap.range (pencil A B y)) := by
  let b := finBasis K U
  let c := finBasis K W
  have h := Maximum.rank_le_generic (entries b c A B) hy x
  rw [eval_entries, aeval_entries, Matrix.rank_eq_finrank_range_toLin _ c b,
    Matrix.toLin_toMatrix, Matrix.rank_eq_finrank_range_toLin _ (c.baseChange F) (b.baseChange F),
    Matrix.toLin_toMatrix] at h
  exact h

omit [FiniteDimensional K U] [FiniteDimensional K W] in
/-- Adding the fixed right hand side as one extra column does not enlarge
the generic image when the system is consistent. -/
private theorem augment_le (A : U →ₗ[K] W) (B : σ → U →ₗ[K] W) (b : W) (y : σ → F)
    (hb : (1 : F) ⊗ₜ[K] b ∈ LinearMap.range (pencil A B y)) :
    LinearMap.range (pencil (A.coprod (LinearMap.id.smulRight b))
      (fun i => (B i).comp (LinearMap.fst K U K)) y) ≤ LinearMap.range (pencil A B y) := by
  rintro _ ⟨z,rfl⟩
  induction z using TensorProduct.inductionOn with
  | add a b ha hb => rw [map_add]; exact Submodule.add_mem _ ha hb
  | tmul t u =>
    have hcol : t ⊗ₜ[K] (u.2 • b) ∈ LinearMap.range (pencil A B y) := by
      rw [TensorProduct.tmul_smul, ← IsScalarTower.algebraMap_smul F u.2,
        TensorProduct.tmul_eq_smul_one_tmul t b]
      exact Submodule.smul_mem _ _ (Submodule.smul_mem _ _ hb)
    have hz := Submodule.add_mem _ (LinearMap.mem_range_self (pencil A B y) (t ⊗ₜ[K] u.1)) hcol
    rw [pencil_tmul] at hz
    rw [pencil_tmul, LinearMap.coprod_apply, LinearMap.smulRight_apply,
      LinearMap.id_apply, TensorProduct.tmul_add, add_right_comm]
    exact hz

/-- Consistency descends to a specialization with trivial kernel.
There is no infinitude assumption on K. -/
theorem specialize (A : U →ₗ[K] W) (B : σ → U →ₗ[K] W) (b : W)
    {y : σ → F} (hy : AlgebraicIndependent K y) (x : σ → K)
    (hx : Function.Injective (A + ∑ i, x i • B i : U →ₗ[K] W))
    (hb : (1 : F) ⊗ₜ[K] b ∈ LinearMap.range (pencil A B y)) :
    b ∈ LinearMap.range (A + ∑ i, x i • B i : U →ₗ[K] W) := by
  let A' : U × K →ₗ[K] W := A.coprod (LinearMap.id.smulRight b)
  let B' : σ → U × K →ₗ[K] W := fun i => (B i).comp (LinearMap.fst K U K)
  have hle : LinearMap.range (A + ∑ i, x i • B i) ≤ LinearMap.range (A' + ∑ i, x i • B' i) := by
    rintro _ ⟨u,rfl⟩
    exact ⟨(u,0), by simp [A', B', LinearMap.sum_apply]⟩
  have he : LinearMap.range (A + ∑ i, x i • B i) = LinearMap.range (A' + ∑ i, x i • B' i) := by
    apply Submodule.eq_of_le_of_finrank_le hle
    rw [LinearMap.finrank_range_of_inj hx]
    have hdim := ((rank_le_generic A' B' hy x).trans
      (Submodule.finrank_mono (augment_le A B b y hb))).trans (pencil A B y).finrank_range_le
    rwa [Module.finrank_baseChange] at hdim
  rw [he]
  exact ⟨(0,1), by simp [A', B', LinearMap.sum_apply]⟩

end
end SubspaceLength.Linear.Affine

namespace SubspaceLength.Linear.Affine
open Module TensorProduct
noncomputable section

universe u
variable {K F σ : Type*} [Field K] [Field F] [Algebra K F] [Fintype σ]
  {V V' U U' W W' : Type u} [AddCommGroup V] [Module K V]
  [AddCommGroup V'] [Module K V'] [AddCommGroup U] [Module K U]
  [AddCommGroup U'] [Module K U'] [AddCommGroup W] [Module K W]
  [AddCommGroup W'] [Module K W']

/-- The same observation of two solutions of a fixed affine system,
one at y and one at x. Only the second system must be injective. -/
def At (y : σ → F) (x : σ → K) (z : F ⊗[K] V) (v : V) : Prop :=
  ∃ (U W : Type u) (_ : AddCommGroup U) (_ : Module K U) (_ : FiniteDimensional K U)
    (_ : AddCommGroup W) (_ : Module K W) (_ : FiniteDimensional K W)
    (A : U →ₗ[K] W) (B : σ → U →ₗ[K] W) (b : W) (P : U →ₗ[K] V)
    (a : F ⊗[K] U) (a₀ : U),
    Function.Injective (A + ∑ i, x i • B i : U →ₗ[K] W) ∧
    pencil A B y a = (1 : F) ⊗ₜ[K] b ∧ (A + ∑ i, x i • B i : U →ₗ[K] W) a₀ = b ∧
    P.baseChange F a = z ∧ P a₀ = v

namespace At

variable {y : σ → F} {x : σ → K} {z z' : F ⊗[K] V} {v v' : V}

theorem const [FiniteDimensional K V] (y : σ → F) (x : σ → K) (v : V) :
    At y x ((1 : F) ⊗ₜ[K] v) v := by
  refine ⟨V,V,inferInstance,inferInstance,inferInstance,inferInstance,inferInstance,inferInstance,LinearMap.id,fun _ => 0,v,
    LinearMap.id,1 ⊗ₜ[K] v,v,?_,?_,?_,?_,rfl⟩
  · simpa using (Function.injective_id : Function.Injective (id : V → V))
  · simp [pencil_tmul]
  · simp
  · rfl

theorem map (h : At y x z v) (M : V →ₗ[K] V') :
    At y x (M.baseChange F z) (M v) := by
  obtain ⟨U,W,iU,mU,dU,iW,mW,dW,A,B,b,P,a,a₀,hi,ha,h₀,rfl,rfl⟩ := h
  refine ⟨U,W,iU,mU,dU,iW,mW,dW,A,B,b,M.comp P,a,a₀,hi,ha,h₀,?_,rfl⟩
  rw [LinearMap.baseChange_comp, LinearMap.comp_apply]

private def pair (a : F ⊗[K] U) (c : F ⊗[K] U') : F ⊗[K] (U × U') :=
  (LinearMap.inl K U U').baseChange F a + (LinearMap.inr K U U').baseChange F c

private theorem pair_tmul (b : W) (d : W') :
    pair ((1 : F) ⊗ₜ[K] b) ((1 : F) ⊗ₜ[K] d) = (1 : F) ⊗ₜ[K] (b,d) := by
  simp [pair, ← TensorProduct.tmul_add]

private theorem coprod_pair (P : U →ₗ[K] V) (Q : U' →ₗ[K] V)
    (a : F ⊗[K] U) (c : F ⊗[K] U') :
    (P.coprod Q).baseChange F (pair a c) = P.baseChange F a + Q.baseChange F c := by
  unfold pair
  rw [map_add, ← LinearMap.comp_apply, ← LinearMap.comp_apply,
    ← LinearMap.baseChange_comp, ← LinearMap.baseChange_comp,
    LinearMap.coprod_inl, LinearMap.coprod_inr]

private def tri (A : U →ₗ[K] W) (C : U' →ₗ[K] W') (P : U →ₗ[K] W') :
    U × U' →ₗ[K] W × W' :=
  ((LinearMap.inl K W W').comp A - (LinearMap.inr K W W').comp P).coprod
    ((LinearMap.inr K W W').comp C)

private def diag (B : σ → U →ₗ[K] W) (D : σ → U' →ₗ[K] W') (i : σ) :=
  tri (B i) (D i) 0

private theorem tri_apply (A : U →ₗ[K] W) (C : U' →ₗ[K] W') (P : U →ₗ[K] W')
    (u : U × U') : tri A C P u = (A u.1, C u.2 - P u.1) := by
  ext <;> simp [tri, sub_eq_add_neg, add_comm]

private theorem tri_spec (A : U →ₗ[K] W) (C : U' →ₗ[K] W') (P : U →ₗ[K] W')
    (B : σ → U →ₗ[K] W) (D : σ → U' →ₗ[K] W') (x : σ → K) (u : U × U') :
    (tri A C P + ∑ i, x i • diag B D i) u =
      ((A + ∑ i, x i • B i) u.1, (C + ∑ i, x i • D i) u.2 - P u.1) := by
  ext <;> simp [diag, tri_apply, LinearMap.sum_apply, Prod.fst_sum, Prod.snd_sum,
    sub_add_eq_add_sub]

private theorem tri_inj {A : U →ₗ[K] W} {C : U' →ₗ[K] W'} (P : U →ₗ[K] W')
    {B : σ → U →ₗ[K] W} {D : σ → U' →ₗ[K] W'}
    (hA : Function.Injective (A + ∑ i, x i • B i : U →ₗ[K] W))
    (hC : Function.Injective (C + ∑ i, x i • D i : U' →ₗ[K] W')) :
    Function.Injective (tri A C P + ∑ i, x i • diag B D i : U × U' →ₗ[K] W × W') := by
  intro u v he
  rw [tri_spec, tri_spec, Prod.mk.injEq] at he
  have h₁ := hA he.1
  have h₂ := he.2
  rw [h₁] at h₂
  exact Prod.ext h₁ (hC (by simpa using h₂))

private theorem tri_pair (A : U →ₗ[K] W) (C : U' →ₗ[K] W') (P : U →ₗ[K] W')
    (a : F ⊗[K] U) (c : F ⊗[K] U') :
    (tri A C P).baseChange F (pair a c) =
      pair (A.baseChange F a) (C.baseChange F c - P.baseChange F a) := by
  rw [tri, coprod_pair, LinearMap.baseChange_sub, LinearMap.sub_apply,
    LinearMap.baseChange_comp, LinearMap.baseChange_comp, LinearMap.baseChange_comp]
  simp only [LinearMap.comp_apply, pair, map_sub]
  simp only [sub_eq_add_neg, add_comm, add_left_comm]

private theorem tri_pencil (A : U →ₗ[K] W) (C : U' →ₗ[K] W') (P : U →ₗ[K] W')
    (B : σ → U →ₗ[K] W) (D : σ → U' →ₗ[K] W') (y : σ → F)
    (a : F ⊗[K] U) (c : F ⊗[K] U') :
    pencil (tri A C P) (diag B D) y (pair a c) =
      pair (pencil A B y a) (pencil C D y c - P.baseChange F a) := by
  simp only [pencil, LinearMap.add_apply, LinearMap.sum_apply, LinearMap.smul_apply,
    diag, tri_pair, LinearMap.baseChange_zero, LinearMap.zero_apply, sub_zero]
  simp only [pair, smul_add, Finset.sum_add_distrib, map_add, map_sub, map_sum, map_smul]
  simp only [sub_eq_add_neg, add_assoc, add_comm, add_left_comm]

theorem add (h : At y x z v) (h' : At y x z' v') : At y x (z+z') (v+v') := by
  obtain ⟨U,W,iU,mU,dU,iW,mW,dW,A,B,b,P,a,a₀,hi,ha,h₀,rfl,rfl⟩ := h
  obtain ⟨U',W',iU',mU',dU',iW',mW',dW',C,D,d,Q,c,c₀,hj,hc,h₁,rfl,rfl⟩ := h'
  refine ⟨U × U',W × W',inferInstance,inferInstance,inferInstance,inferInstance,inferInstance,inferInstance,tri A C 0,diag B D,
    (b,d),P.coprod Q,pair a c,(a₀,c₀),tri_inj _ hi hj,?_,?_,coprod_pair P Q a c,rfl⟩
  · rw [tri_pencil, ha, hc, LinearMap.baseChange_zero, LinearMap.zero_apply, sub_zero, pair_tmul]
  · rw [tri_spec]
    simp only [h₀, h₁, LinearMap.zero_apply, sub_zero]

variable [FiniteDimensional K U'] [FiniteDimensional K V]

theorem solve (h : At y x z v) (C : U' →ₗ[K] V) (D : σ → U' →ₗ[K] V)
    (hx : Function.Injective (C + ∑ i, x i • D i : U' →ₗ[K] V))
    {w : F ⊗[K] U'} {w₀ : U'} (hw : pencil C D y w = z)
    (hw₀ : (C + ∑ i, x i • D i : U' →ₗ[K] V) w₀ = v) : At y x w w₀ := by
  obtain ⟨U,W,iU,mU,dU,iW,mW,dW,A,B,b,P,a,a₀,hi,ha,h₀,rfl,rfl⟩ := h
  refine ⟨U × U',W × V,inferInstance,inferInstance,inferInstance,inferInstance,inferInstance,inferInstance,tri A C P,diag B D,
    (b,0),(0 : U →ₗ[K] U').coprod LinearMap.id,pair a w,(a₀,w₀),tri_inj _ hi hx,?_,?_,?_,?_⟩
  · rw [tri_pencil, ha, hw, sub_self]
    simpa only [TensorProduct.tmul_zero] using (pair_tmul (F := F) b (0 : V))
  · rw [tri_spec]
    simp only [h₀, hw₀, sub_self]
  · rw [coprod_pair, LinearMap.baseChange_zero, LinearMap.zero_apply, zero_add,
      LinearMap.baseChange_id, LinearMap.id_apply]
  · simp

theorem range (h : At y x z v) (hy : AlgebraicIndependent K y) (C : U' →ₗ[K] V)
    (D : σ → U' →ₗ[K] V) (hx : Function.Injective (C + ∑ i, x i • D i : U' →ₗ[K] V))
    (hz : z ∈ LinearMap.range (pencil C D y)) :
    v ∈ LinearMap.range (C + ∑ i, x i • D i : U' →ₗ[K] V) := by
  obtain ⟨U,W,iU,mU,dU,iW,mW,dW,A,B,b,P,a,a₀,hi,ha,h₀,rfl,rfl⟩ := h
  obtain ⟨w,hw⟩ := hz
  have hb : (1 : F) ⊗ₜ[K] (b,(0 : V)) ∈ LinearMap.range (pencil (tri A C P) (diag B D) y) := by
    refine ⟨pair a w, ?_⟩
    rw [tri_pencil, ha, hw, sub_self]
    simpa only [TensorProduct.tmul_zero] using (pair_tmul (F := F) b (0 : V))
  obtain ⟨u,hu⟩ := specialize _ _ _ hy x (tri_inj _ hi hx) hb
  rw [tri_spec, Prod.mk.injEq] at hu
  have he := hi (hu.1.trans h₀.symm)
  exact ⟨u.2,(sub_eq_zero.mp hu.2).trans (congrArg P he)⟩

end At
end
end SubspaceLength.Linear.Affine

namespace SubspaceLength.Linear.Affine.At
open Module TensorProduct

universe u
variable {K F σ : Type*} [Field K] [Field F] [Algebra K F] [Fintype σ]
  {V W : Type u} [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
  {y : σ → F} {x : σ → K} {z z' : F ⊗[K] V} {v v' : V}

theorem smul (h : At y x z v) (c : K) :
    At y x (algebraMap K F c • z) (c • v) := by
  have hm := h.map (c • (LinearMap.id : V →ₗ[K] V))
  rw [LinearMap.baseChange_smul, LinearMap.baseChange_id, LinearMap.smul_apply,
    LinearMap.smul_apply, LinearMap.id_apply, LinearMap.id_apply] at hm
  rwa [IsScalarTower.algebraMap_smul]

variable [FiniteDimensional K V]

theorem sum {ι : Type*} {Z : ι → F ⊗[K] V} {a : ι → V} (s : Finset ι)
    (h : ∀ i ∈ s, At y x (Z i) (a i)) :
    At y x (∑ i ∈ s, Z i) (∑ i ∈ s, a i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using At.const y x (0 : V)
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact (h _ (Finset.mem_insert_self _ _)).add (ih fun j hj =>
      h _ (Finset.mem_insert_of_mem hj))

end SubspaceLength.Linear.Affine.At

namespace SubspaceLength.Linear.Affine
open Module Maximum TensorProduct
noncomputable section

universe u
variable {K F σ Λ : Type*} [Field K] [Field F] [Algebra K F]
  {V W U : Type u} [AddCommGroup V] [Module K V]
  [AddCommGroup W] [Module K W] [AddCommGroup U] [Module K U]
  {J : Type} {n : ℕ} [Fintype σ]

/-- Each coordinate is a specialization at the same base point. -/
def AtCopies (y : σ → F) (x : σ → K) (z : J → F ⊗[K] V) (v : J → V) : Prop :=
  ∀ j, At y x (z j) (v j)

namespace AtCopies

section
variable {y : σ → F} {x : σ → K} {z z' : J → F ⊗[K] V} {v v' : J → V}

theorem const [FiniteDimensional K V] (y : σ → F) (x : σ → K) (v : J → V) :
    AtCopies y x (fun j => (1 : F) ⊗ₜ[K] v j) v :=
  fun j => At.const y x (v j)

theorem left {z : J → F ⊗[K] Mat K n} {v : J → Mat K n}
    (h : AtCopies y x z v) (a : Mat K n) :
    AtCopies y x (leftAction F J a z) (fun j => a * v j) :=
  fun j => (h j).map (LinearMap.mulLeft K a)

variable [Fintype J]

theorem of_at {w : F ⊗[K] (J → V)} (h : At y x w v) :
    AtCopies y x (copiesEquiv K F V J w) v := by
  intro i
  rw [copiesEquiv_proj]
  exact h.map (LinearMap.proj i : (J → V) →ₗ[K] V)

private theorem single_tensor [DecidableEq J] (i : J) (w : F ⊗[K] V) :
    copiesEquiv K F V J ((LinearMap.single K (fun _ : J => V) i).baseChange F w) =
      Pi.single i w := by
  induction w using TensorProduct.inductionOn with
  | add a b ha hb => rw [map_add,map_add,ha,hb,Pi.single_add]
  | tmul a v =>
    rw [LinearMap.baseChange_tmul,copiesEquiv_tmul]
    funext j
    by_cases h : j = i
    · subst j; simp
    · simp [h]

theorem to_at [FiniteDimensional K V] (h : AtCopies y x z v) :
    At y x ((copiesEquiv K F V J).symm z) v := by
  classical
  let L := fun i => LinearMap.single K (fun _ : J => V) i
  have hs (s : Finset J) :
      At y x (∑ i ∈ s, (L i).baseChange F (z i)) (∑ i ∈ s, L i (v i)) := by
    exact At.sum s fun i _ => (h i).map (L i)
  have hv : ∑ i, L i (v i) = v := by
    funext i
    simp [L, Finset.sum_apply, Pi.single_apply]
  have hz : ∑ i, (L i).baseChange F (z i) = (copiesEquiv K F V J).symm z := by
    apply (copiesEquiv K F V J).injective
    rw [map_sum,LinearEquiv.apply_symm_apply]
    funext i
    simp [L, single_tensor, Finset.sum_apply, Pi.single_apply]
  simpa only [hv,hz] using hs Finset.univ

end

variable [Fintype J] [Fintype Λ]

section
variable [DecidableEq J]

private theorem augmented_base (A : Λ → V →ₗ[K] W) (x : Λ × J × J → K)
    (L : U →ₗ[K] (J → W)) (D : U →ₗ[K] (J → V)) :
    L + ∑ s, x s • (blockCoeff A s).comp D = L + (baseBlow A x).comp D := by
  rw [baseBlow_eq_sum]
  apply LinearMap.ext
  intro u
  simp only [LinearMap.add_apply, LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.comp_apply]

private theorem augmented_pencil (A : Λ → V →ₗ[K] W) (y : Λ × J × J → F)
    (L : U →ₗ[K] (J → W)) (D : U →ₗ[K] (J → V)) (w : F ⊗[K] U) :
    copiesEquiv K F W J (pencil L (fun s => (blockCoeff A s).comp D) y w) =
      copiesEquiv K F W J (L.baseChange F w) + blow A y (copiesEquiv K F V J (D.baseChange F w)) := by
  rw [pencil, LinearMap.add_apply, map_add, ← copiesEquiv_blow]
  simp only [LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.baseChange_comp, LinearMap.comp_apply]

end

variable [FiniteDimensional K V] [FiniteDimensional K W]
  {x : Λ × J × J → K} {y : Λ × J × J → F} {A : Λ → V →ₗ[K] W}
  {b : J → F ⊗[K] W} {b₀ : J → W} {Z : Submodule K W} {C : Submodule K V}

omit [Fintype Λ] in
private theorem lift_component {z : J → F ⊗[K] V} (hz : z ∈ extCopies F J C) :
    ∃ a : F ⊗[K] copies J C, copiesEquiv K F V J ((copies J C).subtype.baseChange F a) = z := by
  rw [← copiesEquiv_submodule] at hz
  obtain ⟨_,⟨a,rfl⟩,ha⟩ := hz
  exact ⟨a,ha⟩

set_option maxHeartbeats 1200000 in
/-- Specialize both constrained components of a solution of z + T u = b. -/
theorem solve_pair (h : AtCopies y x b b₀) (hT : Function.Injective (pairMap Z C A x))
    {z : J → F ⊗[K] W} {u : J → F ⊗[K] V} {z₀ : J → W} {u₀ : J → V}
    (hz : z ∈ extCopies F J Z) (hu : u ∈ extCopies F J C)
    (hz₀ : z₀ ∈ copies J Z) (hu₀ : u₀ ∈ copies J C)
    (he : z + blow A y u = b) (he₀ : z₀ + baseBlow A x u₀ = b₀) :
    AtCopies y x z z₀ ∧ AtCopies y x u u₀ := by
  classical
  let H := copies J Z
  let G := copies J C
  let L : (H × G) →ₗ[K] (J → W) := H.subtype.comp (LinearMap.fst K H G)
  let D : (H × G) →ₗ[K] (J → V) := G.subtype.comp (LinearMap.snd K H G)
  obtain ⟨a,ha⟩ := lift_component hz
  obtain ⟨c,hc⟩ := lift_component hu
  let w : F ⊗[K] (H × G) :=
    (LinearMap.inl K H G).baseChange F a + (LinearMap.inr K H G).baseChange F c
  let w₀ : H × G := (⟨z₀,hz₀⟩,⟨u₀,hu₀⟩)
  have hL : copiesEquiv K F W J (L.baseChange F w) = z := by
    have hl : L.comp (LinearMap.inl K H G) = H.subtype := rfl
    have hr : L.comp (LinearMap.inr K H G) = 0 := rfl
    unfold w
    rw [map_add, ← LinearMap.comp_apply, ← LinearMap.comp_apply,
      ← LinearMap.baseChange_comp, ← LinearMap.baseChange_comp, hl, hr,
      LinearMap.baseChange_zero, LinearMap.zero_apply, add_zero]
    exact ha
  have hD : copiesEquiv K F V J (D.baseChange F w) = u := by
    have hl : D.comp (LinearMap.inl K H G) = 0 := rfl
    have hr : D.comp (LinearMap.inr K H G) = G.subtype := rfl
    unfold w
    rw [map_add, ← LinearMap.comp_apply, ← LinearMap.comp_apply,
      ← LinearMap.baseChange_comp, ← LinearMap.baseChange_comp, hl, hr,
      LinearMap.baseChange_zero, LinearMap.zero_apply, zero_add]
    exact hc
  have hw : At y x w w₀ := by
    apply h.to_at.solve L (fun s => (blockCoeff A s).comp D)
    · rw [augmented_base]
      exact hT
    · apply (copiesEquiv K F W J).injective
      rw [LinearEquiv.apply_symm_apply, augmented_pencil, hL, hD, he]
    · rw [augmented_base]
      exact he₀
  constructor
  · rw [← hL]
    exact of_at (hw.map L)
  · rw [← hD]
    exact of_at (hw.map D)

set_option maxHeartbeats 650000 in
/-- Specialization retains membership in the image of any prescribed
subspace if the base map is injective. -/
theorem range (h : AtCopies y x b b₀) (hy : AlgebraicIndependent K y)
    (hT : Function.Injective (baseBlow A x)) (hb : b ∈ (extCopies F J C).map (blow A y)) :
    b₀ ∈ (copies J C).map (baseBlow A x) := by
  classical
  let G := copies J C
  let L : G →ₗ[K] (J → W) := 0
  let D := G.subtype
  have hT' : Function.Injective (L + ∑ s, x s • (blockCoeff A s).comp D : G →ₗ[K] (J → W)) := by
    rw [augmented_base, show L = 0 from rfl, zero_add]
    exact hT.comp G.subtype_injective
  have hm : (copiesEquiv K F W J).symm b ∈
      LinearMap.range (pencil L (fun s => (blockCoeff A s).comp D) y) := by
    obtain ⟨u,hu,he⟩ := hb
    obtain ⟨a,ha⟩ := lift_component hu
    refine ⟨a,?_⟩
    apply (copiesEquiv K F W J).injective
    rw [LinearEquiv.apply_symm_apply, augmented_pencil, show L = 0 from rfl,
      LinearMap.baseChange_zero, LinearMap.zero_apply, map_zero, zero_add]
    change blow A y (copiesEquiv K F V J ((copies J C).subtype.baseChange F a)) = b
    rw [ha,he]
  obtain ⟨u,hu⟩ := h.to_at.range hy L (fun s => (blockCoeff A s).comp D) hT' hm
  rw [augmented_base, show L = 0 from rfl, zero_add] at hu
  exact ⟨u.val,u.property,hu⟩

end AtCopies
end
end SubspaceLength.Linear.Affine

namespace SubspaceLength.Linear.LeastChain
open Module Maximum TensorProduct Affine

universe u
variable {K : Type u} [Field K] {F : Type*} [Field F] [Algebra K F]
  {J Λ : Type} [Fintype J] [Fintype Λ] {n i k s t g : ℕ} {S C : Submodule K (Mat K n)}
  {A : Λ → Mat K n} {X U W V Z : ℕ → Submodule K (Mat K n)}
  {y : Λ × J × J → F} {x : Λ × J × J → K} {f r : List Λ →₀ K}

theorem specialize_zero (h : LeastChain S X U W V Z i k s)
    (ht : t < s-k+1) (hd : Disjoint (V t) C) (hc : V t ⊔ C = V (t+1))
    (ha : ∀ l, A l ∈ S) (hy : AlgebraicIndependent K y)
    (hi : Function.Injective (rightBlow A y))
    (hr : CutDimension S (X i) (X (s+1)) (rightBlow A y))
    (hf : CorrectedZero (fun l => leftAction F J (A l)) (extCopies F J (X 0))
      (extCopies F J (Z t)) ((extCopies F J C).map (rightBlow A y))
      ((extCopies F J (V t)).map (rightBlow A y)) f)
    (hx : RegularBlock (V t) (V (t+1)) (Z t)
      (baseBlow (fun l => LinearMap.mulRight K (A l)) x)) :
    BlockZero A (X 0) (Z t) C (V t) f (baseBlow (fun l => LinearMap.mulRight K (A l)) x) := by
  intro v hv hZ hstep
  have h₀ : (fun j => (1 : F) ⊗ₜ[K] v [] j) ∈ extCopies F J (X 0) :=
    mem_copies.mpr fun j => Submodule.tmul_mem_baseChange_of_mem _ (mem_copies.mp hv j)
  obtain ⟨z,hz,hzZ,hzstep⟩ := h.corrections ht hc ha hi hr h₀
  have hp := hx.pair_inj hd (le_sup_right.trans hc.le)
  have hw (w : List Λ) : AtCopies y x (z w) (v w) := by
    induction w with
    | nil => rw [hz]; exact AtCopies.const _ _ _
    | cons a w ih =>
      obtain ⟨u,hu,he⟩ := hzstep a w
      obtain ⟨u₀,hu₀,he₀⟩ := hstep a w
      exact ((ih.left (A a)).solve_pair hp (hzZ _) hu (hZ _) hu₀
        ((congrArg (z (a :: w) + ·) he).trans ((add_comm _ _).trans (sub_add_cancel _ _)))
        ((congrArg (v (a :: w) + ·) he₀).trans ((add_comm _ _).trans (sub_add_cancel _ _)))).1
  have hsum : AtCopies y x (∑ w ∈ f.support, algebraMap K F (f w) • z w)
      (∑ w ∈ f.support, f w • v w) := by
    intro j
    rw [Finset.sum_apply, Finset.sum_apply]
    exact At.sum _ (fun w _ => (hw w j).smul _)
  have he := hf z (hz.symm ▸ h₀) hzZ hzstep
  exact hsum.range hy hx.inj he

end SubspaceLength.Linear.LeastChain
