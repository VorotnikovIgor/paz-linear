module

public import MatrixLength.Linear.Copies
public import MatrixLength.Linear.Cyclic

@[expose] public section

/-!
# Simple factor tests for a cyclic action

After splitting the cyclic shift, the relations in the last test are over the original field.
-/

namespace SubspaceLength.Linear
open Module

universe u z

/-- Every generating tuple satisfying all the relations of an action
over the ground field has bounded order. -/
def ActionLimit (K Ω : Type u) [Field K] [Field Ω] [Algebra K Ω]
    {F : Type*} [Field F] [Algebra K F]
    {V : Type z} [AddCommGroup V] [Module F V] {ι : Type}
    (B : ι → Module.End F V) (cap : ℕ) : Prop :=
  ∀ {d : ℕ} {A : ι → Mat Ω d},
    (∀ f : List ι →₀ K, (∑ w ∈ f.support, algebraMap K F (f w) • (w.map B).prod) = 0 →
      (∑ w ∈ f.support, algebraMap K Ω (f w) • (w.map A).prod) = 0) →
    Generates (Normal.letters A) → d ≤ cap

/-- A test at dimension h after division by the prime block size.
The orbit fills the space for the first time at m and the seed
satisfies the original relations of degree up to c. -/
def SimpleFactorBound {K : Type u} [Field K] {Λ : Type} {n : ℕ}
    (A : Λ → Mat K n) (c h m cap : ℕ) : Prop :=
  ∀ {F : Type u} [Field F] [Algebra K F] {Ω : Type u} [Field Ω] [Algebra K Ω]
    [Algebra F Ω] [IsScalarTower K F Ω] [IsAlgClosed Ω]
    {V : Type u} [AddCommGroup V] [Module F V] [FiniteDimensional F V]
    {q : ℕ} {p : TwistData F q} {T : V →+ V} {Φ : Λ → Module.End F V} {C : Submodule F V},
    Twisted p T → Nat.Prime q → cap < q →
    (∀ c : K, p.σ (algebraMap K F c) = algebraMap K F c) →
    (∀ a x, T (Φ a x) = Φ a (T x)) → (∀ x ∈ C, T x ∈ C) →
    finrank F V = h*q → Cyclic.orbit Φ C m = ⊤ →
    (∀ j < m, Cyclic.orbit Φ C j ≠ ⊤) →
    (∀ f : List Λ →₀ K, (∀ w ∈ f.support, w.length ≤ c) →
      Finsupp.linearCombination K (Normal.eval A) f = 0 →
      ∀ x ∈ C, (∑ w ∈ f.support, algebraMap K F (f w) • (w.map Φ).prod) x = 0) →
    ActionLimit K Ω Φ cap

end SubspaceLength.Linear

/-!
# Dimensions of the cyclic spaces of a repeated cut

The first attainment of a cut value is also the first index at which
the corresponding cyclic orbit fills the projected space. This uses
the generic rank formula for each lower index up to the attainment.
-/
namespace SubspaceLength.Linear
open Module Maximum TensorProduct
open scoped Pointwise

variable {K F : Type*} [Field K] [Field F] [Algebra K F]
  {J Λ : Type} [Fintype J] [Fintype Λ] {n i j s : ℕ}
  {S : Submodule K (Mat K n)} {A : Λ → Mat K n}

private theorem extCopies_le [DecidableEq J] {P : Submodule K (Mat K n)}
    {Y : Submodule F (J → F ⊗[K] Mat K n)}
    (h : ∀ r : J, ∀ x ∈ P, Pi.single r ((1 : F) ⊗ₜ[K] x) ∈ Y) :
    extCopies F J P ≤ Y := by
  have hs (r : J) : P.baseChange F ≤
      Y.comap (LinearMap.single F (fun _ : J => F ⊗[K] Mat K n) r) := by
    rw [Submodule.baseChange_le_iff_le_comap]
    exact h r
  intro x hx
  have he : ∑ r : J, Pi.single r (x r) = x := by
    ext r
    simp [Finset.sum_apply, Pi.single_apply]
  rw [← he]
  exact Y.sum_mem fun r _ => hs r (mem_copies.mp hx r)

omit [Fintype J] in
private theorem leftAction_single [DecidableEq J] (x : Mat K n) (r : J) :
    leftAction F J x (Pi.single r ((1 : F) ⊗ₜ[K] (1 : Mat K n))) =
      Pi.single r ((1 : F) ⊗ₜ[K] x) := by
  funext a
  rw [leftAction_apply]
  by_cases he : a = r
  · subst a
    rw [Pi.single_eq_same, Pi.single_eq_same, LinearMap.baseChange_tmul,
      LinearMap.mulLeft_apply, mul_one]
  simp [Pi.single_eq_of_ne he]

/-- On the identity seed, the projected orbit through length j is exactly
the image of all copies of the word space, whenever the intermediate
letters can be evaluated on representatives. -/
theorem projected_orbit {W D : Submodule F (J → F ⊗[K] Mat K n)}
    {π : (J → F ⊗[K] Mat K n) →ₗ[F] Slice W D}
    {B : Λ → Module.End F (Slice W D)} (hA : Normal.letters A = S)
    (hπB : ∀ a x, x ∈ W → B a (π x) = π (leftAction F J (A a) x))
    (hshort : ∀ w : List Λ, w.length < j → ∀ x ∈ extCopies F J (S^0),
        leftAction F J (Normal.eval A w) x ∈ W) :
    Cyclic.orbit B ((extCopies F J (S^0)).map π) j = (extCopies F J (S^j)).map π := by
  classical
  have hp {x : J → F ⊗[K] Mat K n} (hx : x ∈ extCopies F J (S^0)) := Cyclic.projected_word (A := A) (L := leftAction F J) hπB hshort hx
  refine le_antisymm (Submodule.span_le.mpr ?_) (Submodule.map_le_iff_le_comap.mpr ?_)
  · rintro _ ⟨w,hw,_,⟨x,hx,rfl⟩,rfl⟩
    rw [hp hx w hw]
    refine ⟨_, leftAction_mem ?_ hx, rfl⟩
    have he := word_mono (Normal.one_mem A) hw (Normal.eval_mem A w)
    rw [hA] at he
    intro y hy
    simpa only [pow_zero, mul_one] using Submodule.mul_mem_mul he hy
  · apply extCopies_le
    intro r
    let _ := LinearOrder.lift' (Fintype.equivFin Λ) (Fintype.equivFin Λ).injective
    let u : Mat K n →ₗ[K] (J → F ⊗[K] Mat K n) :=
      (LinearMap.single K (fun _ : J => F ⊗[K] Mat K n) r).comp
        (TensorProduct.mk K F (Mat K n) 1)
    let Y := (Cyclic.orbit B ((extCopies F J (S^0)).map π) j).comap π
    suffices hh : S^j ≤ (Y.restrictScalars K).comap u from fun _ hx => hh hx
    rw [← hA, Normal.span_normal]
    apply Submodule.span_le.mpr
    rintro _ ⟨w,hw,rfl⟩
    change π (Pi.single r ((1 : F) ⊗ₜ[K] Normal.eval A w)) ∈
      Cyclic.orbit B ((extCopies F J (S^0)).map π) j
    have hw' := (Finset.mem_filter.mp hw).2
    have hx : Pi.single r ((1 : F) ⊗ₜ[K] (1 : Mat K n)) ∈ extCopies F J (S^0) := by
      apply mem_copies.mpr
      intro a
      by_cases ha : a = r
      · subst a
        rw [Pi.single_eq_same, pow_zero]
        exact Submodule.tmul_mem_baseChange_of_mem _ (Submodule.one_le.mp le_rfl)
      rw [Pi.single_eq_of_ne ha]
      exact Submodule.zero_mem _
    rw [← leftAction_single, ← hp hx w hw']
    exact Cyclic.word_mem hw' ⟨_,hx,rfl⟩

/-- The rank of a projected subspace can be read directly from the
dimension equation for the whole pencil. -/
theorem Presents.projected_dim {P R : Submodule K (Mat K n)}
    {W : Submodule F (J → F ⊗[K] Mat K n)}
    {M : Module.End F (J → F ⊗[K] Mat K n)}
    {π : (J → F ⊗[K] Mat K n) →ₗ[F] Slice W ((extCopies F J R).map M)}
    (hπ : Presents W ((extCopies F J R).map M) π)
    (hP : extCopies F J P ≤ W) (hi : Function.Injective M)
    (hc : CutDimension S P R M) :
    finrank F ((extCopies F J P).map π) = cutRank S P R * Fintype.card J := by
  let E := extCopies F J P
  let D := (extCopies F J R).map M
  have hk : E ⊓ LinearMap.ker π = E ⊓ D := by
    apply le_antisymm
    · exact fun _ hx => ⟨hx.1,(hπ.ker_iff (hP hx.1)).mp hx.2⟩
    exact fun _ hx => ⟨hx.1,hπ.zero _ hx.2⟩
  have hr := dim_map_ker E π
  rw [hk] at hr
  have hs := Submodule.finrank_sup_add_finrank_inf_eq E D
  have hd : finrank F D = Fintype.card J * finrank K R := by
    unfold D
    rw [← (Submodule.equivMapOfInjective M hi _).finrank_eq, dim_extCopies]
  change finrank F ↥(E ⊔ D) = _ at hc
  rw [hc, Nat.mul_add] at hs
  change finrank F (E.map π) = _
  rw [Nat.mul_comm]
  omega

/-- With lower word spaces in the domain of representatives the orbit
dimensions are the unscaled cut minima times the block size. -/
theorem Presents.orbit_dim {W : Submodule F (J → F ⊗[K] Mat K n)}
    {M : Module.End F (J → F ⊗[K] Mat K n)}
    {π : (J → F ⊗[K] Mat K n) →ₗ[F] Slice W ((extCopies F J (S^(s+1))).map M)}
    {B : Λ → Module.End F (Slice W ((extCopies F J (S^(s+1))).map M))}
    (hπ : Presents W ((extCopies F J (S^(s+1))).map M) π)
    (hA : Normal.letters A = S)
    (hπB : ∀ a x, x ∈ W → B a (π x) = π (leftAction F J (A a) x))
    (hW : extCopies F J (S^i) ≤ W)
    (hi : Function.Injective M)
    (hr : ∀ j ≤ i, CutDimension S (S^j) (S^(s+1)) M)
    (he : wordCut S i s = wordCut S i (s+1)) (hji : j ≤ i) :
    finrank F (Cyclic.orbit B ((extCopies F J (S^0)).map π) j) =
      wordCut S j s * Fintype.card J := by
  have hs : (1 : Mat K n) ∈ S := hA ▸ Normal.one_mem A
  have hm : Monotone (fun t : ℕ => S^t) := fun _ _ h => word_mono hs h
  have heq : wordCut S j s = wordCut S j (s+1) :=
    minCutRank_eq_cols hs hm hji (Nat.le_succ s) he
  have hshort (w : List Λ) (hw : w.length < j) (x) (hx : x ∈ extCopies F J (S^0)) :
      leftAction F J (Normal.eval A w) x ∈ W := by
    apply hW
    refine leftAction_mem ?_ hx
    have hm' := Normal.eval_mem A w
    rw [hA] at hm'
    intro y hy
    simpa only [pow_zero, mul_one] using Submodule.mul_mem_mul
      (word_mono hs (hw.le.trans hji) hm') hy
  rw [projected_orbit hA hπB hshort,heq]
  exact hπ.projected_dim ((extCopies_mono F J (hm hji)).trans hW) hi (hr j hji)

end SubspaceLength.Linear

/-!
# Separators from the complete space of relations of the twisted action

A bound on the sizes of absolutely simple representations is used only
after passing twice to invariant factors and extending scalars. It suffices
to impose the identities that actually vanish on the twisted action.
-/

namespace SubspaceLength.Linear
open Module
open scoped Pointwise

universe w z
variable {F R : Type*} {K : Type w} {ι : Type} [Field F] [Field K] [Ring R]
  {V : Type z} [AddCommGroup V] [Module F V]
  {ρ : R →+* Module.End F V} {a : ι → R} {f : List ι →₀ K}
  {q : ℕ} {p : TwistData F q} {T : V →+ V} {n cap : ℕ}

section
variable [Algebra K F] {U W : Submodule F V}

/-- A word sum on an arbitrary ring action, evaluated after extension of coefficients. -/
private def ActionRelation (a : ι → R) (ρ : R →+* Module.End F V)
    (f : List ι →₀ K) : Prop :=
  (∑ w ∈ f.support, algebraMap K F (f w) • ρ ((w.map a).prod)) = 0

private theorem ActionRelation.factor (h : ActionRelation a ρ f)
    (hu : ActionStable ρ U) (hw : ActionStable ρ W) :
    ActionRelation a (factorAction hu hw) f := by
  apply LinearMap.ext
  rintro ⟨x⟩
  let y : List ι → U := fun w => ⟨ρ ((w.map a).prod) x, hu _ x x.property⟩
  have hz : (∑ w ∈ f.support, algebraMap K F (f w) • y w) = 0 := by
    apply Subtype.ext
    change U.subtype (∑ w ∈ f.support, algebraMap K F (f w) • y w) = U.subtype 0
    rw [map_sum, map_zero]
    unfold ActionRelation at h
    have hh := DFunLike.congr_fun h (x : V)
    simp only [LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.zero_apply] at hh
    simp only [map_smul]
    exact hh
  have hm := congrArg (W.comap U.subtype).mkQ hz
  rw [map_sum, map_zero] at hm
  simp only [map_smul] at hm
  change (∑ w ∈ f.support, algebraMap K F (f w) • factorAction hu hw ((w.map a).prod))
    (Submodule.Quotient.mk x) = 0
  rw [LinearMap.sum_apply]
  exact hm

private theorem ActionRelation.extend (Ω : Type w) [Field Ω] [Algebra F Ω] [Algebra K Ω]
    [IsScalarTower K F Ω] (h : ActionRelation a ρ f) :
    ActionRelation a (extAction Ω ρ) f := by
  unfold ActionRelation at h ⊢
  let E := Module.End.baseChangeHom F Ω V
  have hm := congrArg E h
  rw [map_sum, map_zero] at hm
  rw [← hm]
  apply Finset.sum_congr rfl
  intro w _
  rw [map_smul, ← IsScalarTower.algebraMap_smul Ω (algebraMap K F (f w)),
    ← IsScalarTower.algebraMap_apply K F Ω]
  rfl

private theorem ActionRelation.matrix [FiniteDimensional F V] (h : ActionRelation a ρ f)
    (hu : ActionStable ρ U) (hw : ActionStable ρ W) :
    (∑ w ∈ f.support, algebraMap K F (f w) • (w.map (factorMatrix hu hw ∘ a)).prod) = 0 := by
  let e := LinearMap.toMatrixAlgEquiv (Module.finBasis F (U ⧸ W.comap U.subtype))
  have hf := h.factor hu hw
  unfold ActionRelation at hf
  have hm := congrArg e hf
  rw [map_sum, map_zero] at hm
  rw [← hm]
  apply Finset.sum_congr rfl
  intro w _
  rw [map_smul]
  have hev : (w.map (factorMatrix hu hw ∘ a)).prod = factorMatrix hu hw ((w.map a).prod) := by
    rw [map_list_prod, List.map_map]
  rw [hev]
  rfl

end

variable [Algebra K F] [FiniteDimensional F V]

/-- A jointly simple factor of the twisted action requires only one
application of the separator. The proof tests the bound on the
absolutely simple factors obtained after scalar extension. -/
private theorem Twisted.separator_all_power_zero
    (Ω : Type w) [Field Ω] [Algebra F Ω] [Algebra K Ω]
    [IsScalarTower K F Ω] [IsAlgClosed Ω]
    (h : Twisted p T) (hq : Nat.Prime q) (hD : cap < q)
    (hsize : ActionLimit K Ω (ρ ∘ a) cap)
    (hgen : ∀ r : R, ρ r ∈ Algebra.adjoin F (Set.range (ρ ∘ a)))
    (hc : ∀ r x, T (ρ r x) = ρ r (T x))
    (hd : finrank F V < q*n) {s : R}
    (hs : ∀ (B : Type (max w z)) [Ring B] [Algebra Ω B] [FiniteDimensional Ω B]
      (f : R →+* B), finrank Ω B < n*n → f s = 0) :
    ρ (s^n) = 0 := by
  suffices hnil : ∀ d : ℕ, ∀ U : Submodule F V, ActionStable ρ U → (∀ x ∈ U, T x ∈ U) →
      finrank F U ≤ q*d → ∀ x ∈ U, ρ (s^d) x = 0 by
    apply LinearMap.ext
    intro x
    exact hnil n ⊤ (fun _ _ _ => Submodule.mem_top) (fun _ _ => Submodule.mem_top)
      (by rw [finrank_top]; exact hd.le) x Submodule.mem_top
  intro d
  induction d with
  | zero =>
    intro U _ _ hu x hx
    rw [Nat.mul_zero] at hu
    rw [Submodule.finrank_eq_zero.mp (Nat.eq_zero_of_le_zero hu), Submodule.mem_bot] at hx
    rw [hx, map_zero]
  | succ d ih =>
    intro U hu tu hu' x hx
    by_cases hz : U = ⊥
    · rw [hz, Submodule.mem_bot] at hx
      rw [hx, map_zero]
    obtain ⟨W,hw,tw,hwU,hdiv,hmax⟩ := h.maximal_joint ρ tu hz
    have hadd := factor_finrank_add hwU.le
    have hlt := Submodule.finrank_lt_finrank_of_lt hwU
    have hdim : finrank F (U ⧸ W.comap U.subtype) < q*n := by
      have := Submodule.finrank_le U
      omega
    have hq' : q ≤ finrank F (U ⧸ W.comap U.subtype) :=
      Nat.le_of_dvd (by omega) hdiv
    have hzero : factorAction hu hw s = 0 := by
      apply (extAction_eq_zero_iff Ω s).mp
      have he := (h.factor_sandwich hc hu hw tu tw hwU.le hmax).extend Ω
      apply he.zero_of_small_factors _ hs
      apply he.small_factors hq (by rw [Module.finrank_baseChange]; exact hdiv)
        (by rw [Module.finrank_baseChange]; exact hdim) hD
      intro _ _ hU hW hWU hsimple
      refine hsize ?_ (factorMatrix_generates
        (extAction_mem_adjoin Ω (factorAction_mem_adjoin hu hw hgen)) hU hW hWU.le hsimple)
      intro f hf
      have hr : ActionRelation a ρ f := by
        unfold ActionRelation
        simp only [map_list_prod, List.map_map]
        exact hf
      exact ((hr.factor hu hw).extend Ω).matrix hU hW
    have hm := (factorAction_zero_iff hu hw s).mp hzero x hx
    rw [Nat.mul_succ] at hu'
    rw [pow_succ, map_mul]
    exact ih W hw tw (by omega) _ hm

variable {B : ι → Module.End F V}

section
variable [Module K V] [IsScalarTower K F V]

omit [FiniteDimensional F V] in
private theorem lift_adjoin_all (B : ι → Module.End F V) (r : FreeAlgebra K ι) :
    FreeAlgebra.lift K B r ∈ Algebra.adjoin F (Set.range B) := by
  let D := Algebra.adjoin F (Set.range B)
  induction r using FreeAlgebra.induction with
  | grade0 c =>
    rw [AlgHom.commutes, Algebra.algebraMap_eq_smul_one, ← IsScalarTower.algebraMap_smul F c]
    exact D.toSubmodule.smul_mem _ D.one_mem
  | grade1 i =>
    rw [FreeAlgebra.lift_ι_apply]
    exact Algebra.subset_adjoin (Set.mem_range_self i)
  | add r s hr hs => rw [map_add]; exact D.add_mem hr hs
  | mul r s hr hs => rw [map_mul]; exact D.mul_mem hr hs

omit [FiniteDimensional F V] in
private theorem Twisted.lift_commute_all (h : Twisted p T)
    (hσ : ∀ c : K, p.σ (algebraMap K F c) = algebraMap K F c)
    (hB : ∀ i x, T (B i x) = B i (T x)) (r : FreeAlgebra K ι) :
    ∀ x, T (FreeAlgebra.lift K B r x) = FreeAlgebra.lift K B r (T x) := by
  induction r using FreeAlgebra.induction with
  | grade0 c =>
    intro x
    rw [AlgHom.commutes, Module.algebraMap_end_apply, Module.algebraMap_end_apply,
      ← IsScalarTower.algebraMap_smul F c, h.scalar, hσ, IsScalarTower.algebraMap_smul]
  | grade1 i => rw [FreeAlgebra.lift_ι_apply]; exact hB i
  | add r s hr hs =>
    intro x
    rw [map_add, LinearMap.add_apply, map_add, hr, hs, LinearMap.add_apply]
  | mul r s hr hs =>
    intro x
    rw [map_mul, mul_apply_eq_comp, hr, hs, mul_apply_eq_comp]

end

/-- All ground-field relations of the twisted action can be used to bound
the simple factors. No word-length truncation is needed for this test. -/
theorem Twisted.separator_all_words_zero
    (Ω : Type w) [Field Ω] [Algebra F Ω] [Algebra K Ω]
    [IsScalarTower K F Ω] [IsAlgClosed Ω]
    (h : Twisted p T) (hq : Nat.Prime q) (hD : cap < q)
    (hsize : ActionLimit K Ω B cap)
    (hσ : ∀ c : K, p.σ (algebraMap K F c) = algebraMap K F c)
    (hB : ∀ i x, T (B i x) = B i (T x)) (hd : finrank F V < q*n)
    (hs : ∀ (D : Type (max w z)) [Ring D] [Algebra Ω D] [FiniteDimensional Ω D]
      (φ : FreeAlgebra K ι →+* D), finrank Ω D < n*n → φ (wordPolynomial f) = 0) :
    (∑ w ∈ f.support, algebraMap K F (f w) • (w.map B).prod) ^ n = 0 := by
  let : Module K V := Module.compHom V (algebraMap K F)
  let : IsScalarTower K F V := IsScalarTower.of_algebraMap_smul fun _ _ => rfl
  let ρ := (FreeAlgebra.lift K B).toRingHom
  have he : ρ ∘ FreeAlgebra.ι K = B := funext fun i => FreeAlgebra.lift_ι_apply (R := K) B i
  have hgen : ∀ r, ρ r ∈ Algebra.adjoin F (Set.range (ρ ∘ FreeAlgebra.ι K)) := by
    rw [he]
    exact lift_adjoin_all B
  have hz := h.separator_all_power_zero Ω hq hD (he.symm ▸ hsize) hgen
    (h.lift_commute_all hσ hB) hd hs
  change FreeAlgebra.lift K B (wordPolynomial f ^ n) = 0 at hz
  rw [map_pow, lift_wordPolynomial, Finsupp.linearCombination_apply, Finsupp.sum] at hz
  simp only [IsScalarTower.algebraMap_smul]
  exact hz

end SubspaceLength.Linear

/-!
# Simultaneous dimensions for the generic cyclic shift

The shift at block size q is fixed before choosing the cut. For a finite
interval of rows we can use the maximum of their individual thresholds.
-/

namespace SubspaceLength.Linear
open scoped Pointwise

variable {K : Type*} [Field K] {Λ : Type} [Fintype Λ] {n : ℕ}
  {S : Submodule K (Mat K n)} {A : Λ → Mat K n}

theorem shift_all_dimension [Infinite K] (ha : Submodule.span K (Set.range A) = S)
    (hs : (1 : Mat K n) ∈ S) (i s : ℕ) :
    ∃ N : ℕ, ∀ q ≥ N, ∀ j ≤ i, CutDimension S (S^j) (S^(s+1))
      (rightBlow A (Shift.entry K Λ q)) := by
  choose N hN using fun j : ℕ => shift_cut_dimension ha hs (S^j) (S^(s+1))
  refine ⟨(Finset.range (i+1)).sup N, fun q hq j hj => ?_⟩
  exact hN j q ((Finset.le_sup (f := N) (Finset.mem_range.mpr (Nat.lt_succ_of_le hj))).trans hq)

end SubspaceLength.Linear

/-!
# A separator certificate from the cyclic spaces of a repeated cut

The orbit dimensions computed at the same pencil identify the first
saturation point without changing the separator.
-/
namespace SubspaceLength.Linear
open Module Maximum TensorProduct
open scoped Pointwise

universe u
variable {K F : Type u} [Field K] [Field F] [Algebra K F]
  {Λ : Type} [Fintype Λ] {n i s c h m cap q : ℕ}
  {S : Submodule K (Mat K n)} {A : Λ → Mat K n}
  {p : TwistData F q} {T : (Fin q → F ⊗[K] Mat K n) →+ (Fin q → F ⊗[K] Mat K n)}
  {M : Module.End F (Fin q → F ⊗[K] Mat K n)}
  {W Z R E : Submodule F (Fin q → F ⊗[K] Mat K n)}
  {f r : List Λ →₀ K}

set_option maxHeartbeats 1200000 in
/-- The seed is the full block space over the identity, so its orbit
through j is the projection of all copies of the j-th word space.
The separator annihilates the entire projected action. -/
theorem Twisted.repeated_cut_corrected_zero
    (Ω : Type u) [Field Ω] [Algebra F Ω] [Algebra K Ω]
    [IsScalarTower K F Ω] [IsAlgClosed Ω]
    (ht : Twisted p T) (hq : Nat.Prime q) (hD : cap < q)
    (hsize : SimpleFactorBound A c h m cap)
    (hA : Normal.letters A = S) (hn : h < n)
    (hmi : m ≤ i) (hm : wordCut S m s = h)
    (hmin : ∀ j < m, wordCut S j s ≠ h)
    (heq : wordCut S i s = wordCut S i (s+1))
    (hi : Function.Injective M)
    (hcut : ∀ j ≤ i, CutDimension S (S^j) (S^(s+1)) M)
    (hw : ∀ x ∈ W, T x ∈ W)
    (hd : ∀ x ∈ (extCopies F (Fin q) (S^(s+1))).map M,
      T x ∈ (extCopies F (Fin q) (S^(s+1))).map M)
    (hC : ∀ x ∈ extCopies F (Fin q) (S^0), T x ∈ extCopies F (Fin q) (S^0))
    (hW : extCopies F (Fin q) (S^i) ≤ W)
    (hk : ∀ a x, x ∈ W → x ∈ (extCopies F (Fin q) (S^(s+1))).map M →
      leftAction F (Fin q) (A a) x ∈ (extCopies F (Fin q) (S^(s+1))).map M)
    (hc : ∀ a x, T (leftAction F (Fin q) (A a) x) = leftAction F (Fin q) (A a) (T x))
    (hl : ∀ a x, x ∈ W →
      leftAction F (Fin q) (A a) x ∈ W ⊔ (extCopies F (Fin q) (S^(s+1))).map M)
    (hshort : ∀ w : List Λ, w.length < c → ∀ x ∈ extCopies F (Fin q) (S^0),
      leftAction F (Fin q) (Normal.eval A w) x ∈ W)
    (hσ : ∀ c : K, p.σ (algebraMap K F c) = algebraMap K F c)
    (hdim : finrank F (Slice W ((extCopies F (Fin q) (S^(s+1))).map M)) = h*q)
    (hz : Z ≤ W) (hr : R ≤ (extCopies F (Fin q) (S^(s+1))).map M)
    (he : Z ⊓ (extCopies F (Fin q) (S^(s+1))).map M ≤ E)
    (hpow : wordPolynomial f = wordPolynomial r ^ n)
    (hs : ∀ (B : Type u) [Ring B] [Algebra Ω B] [FiniteDimensional Ω B]
      (φ : FreeAlgebra K Λ →+* B), finrank Ω B < n*n → φ (wordPolynomial r) = 0) :
    CorrectedZero (fun a => leftAction F (Fin q) (A a))
      (extCopies F (Fin q) (S^0)) Z R E f := by
  let D := (extCopies F (Fin q) (S^(s+1))).map M
  let C := extCopies F (Fin q) (S^0)
  obtain ⟨π,hπ⟩ := exists_presents W D
  obtain ⟨B,hB⟩ := hπ.action (fun a => leftAction F (Fin q) (A a)) hk
  have hcom := hπ.commute ht hw hd hB hc hl
  have hcw : C ≤ W := (extCopies_mono F (Fin q)
    (word_mono (hA ▸ Normal.one_mem A) (Nat.zero_le i))).trans hW
  have hseed : ∀ y ∈ C.map π, ht.induced hw hd y ∈ C.map π := by
    rintro _ ⟨x,hx,rfl⟩
    exact ⟨T x,hC x hx,(hπ.project_shift ht hw hd (Submodule.mem_sup_left (hcw hx))).symm⟩
  have hrank (j : ℕ) (hj : j ≤ i) :
      finrank F (Cyclic.orbit B (C.map π) j) = wordCut S j s * q := by
    have hyrank := hπ.orbit_dim hA hB hW hi hcut heq hj
    rw [Fintype.card_fin] at hyrank
    exact hyrank
  have hfull : Cyclic.orbit B (C.map π) m = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    exact (hrank m hmi).trans ((congrArg (· * q) hm).trans hdim.symm)
  have hbefore (j : ℕ) (hj : j < m) : Cyclic.orbit B (C.map π) j ≠ ⊤ := by
    intro hj'
    have hdj := hrank j (hj.le.trans hmi)
    rw [hj',finrank_top] at hdj
    exact hmin _ hj (Nat.eq_of_mul_eq_mul_right hq.pos (hdj.symm.trans hdim))
  have ht' := ht.twist_induced hw hd
  have hcap : ActionLimit K Ω B cap :=
    hsize (Ω := Ω) ht' hq hD hσ hcom hseed hdim hfull hbefore
      (Cyclic.projected_relations (A := A) (L := leftAction F (Fin q)) hB hshort)
  have hlt : finrank F (Slice W D) < q*n := by
    rw [Nat.mul_comm]
    exact hdim.trans_lt (Nat.mul_lt_mul_of_pos_right hn hq.pos)
  have hzero := ht'.separator_all_words_zero Ω hq hD hcap hσ hcom hlt hs
  apply hπ.corrected_zero hz hr he hB
  intro x _
  rw [Cyclic.power_eval B hpow, hzero, LinearMap.zero_apply]

end SubspaceLength.Linear
