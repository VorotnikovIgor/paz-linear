module

public import MatrixLength.Linear.Blowup
public import MatrixLength.Linear.Chains

@[expose] public section

namespace SubspaceLength.Linear

open Module Maximum
open scoped Pointwise

variable {K : Type*} [Field K] {n : ℕ} {S P R U W : Submodule K (Mat K n)}
  {J : Type} [Fintype J] [DecidableEq J]

/-- Right multiplication on R, followed by the quotient by P. -/
def cutArrow (P R : Submodule K (Mat K n)) :
    Mat K n →ₗ[K] (R →ₗ[K] (Mat K n ⧸ P)) where
  toFun A := P.mkQ.comp ((LinearMap.mulRight K A).domRestrict R)
  map_add' A B := by
    apply LinearMap.ext
    intro x
    change P.mkQ (x.val * (A+B)) = P.mkQ (x.val * A) + P.mkQ (x.val * B)
    rw [mul_add, map_add]
  map_smul' c A := by
    apply LinearMap.ext
    intro x
    change P.mkQ (x.val * (c • A)) = c • P.mkQ (x.val * A)
    rw [mul_smul_comm, map_smul]

def cutSpace (S P R : Submodule K (Mat K n)) :
    Submodule K (R →ₗ[K] (Mat K n ⧸ P)) :=
  S.map (cutArrow P R)

/-- The minimum between two arbitrary spaces. -/
noncomputable def cutRank (S P R : Submodule K (Mat K n)) : ℕ :=
  sInf (minCutCost S P '' Set.Iic R)

theorem cutRank_layers (S : Submodule K (Mat K n))
    (X : ℕ → Submodule K (Mat K n)) (i s : ℕ) :
    cutRank S (X i) (X s) = minCutRank S X i s := rfl

theorem OptimalCut.cutRank_eq (ho : OptimalCut S P R U W) :
    cutRank S P R = finrank K W - finrank K U := by
  let X := fun i : ℕ => if i = 0 then P else R
  exact (OptimalCut.rank_eq (X := X) (i := 0) (s := 1) ho).symm

private theorem cut_quot_dim (hPW : P ≤ W) :
    finrank K (W.map P.mkQ) + finrank K P = finrank K W := by
  have h := dim_map_ker W P.mkQ
  rwa [Submodule.ker_mkQ, inf_eq_right.mpr hPW] at h

private theorem cut_dom_dim (hUR : U ≤ R) :
    finrank K (U.comap R.subtype) = finrank K U := by
  rw [← Submodule.finrank_map_subtype_eq R (U.comap R.subtype),
    Submodule.map_comap_subtype, inf_eq_right.mpr hUR]

private theorem cut_dim_le (hs : (1 : Mat K n) ∈ S) (hr : U * S ≤ W) :
    finrank K U ≤ finrank K W := by
  apply Submodule.finrank_mono
  intro x hx
  exact hr (by simpa only [mul_one] using Submodule.mul_mem_mul hx hs)

variable {G : (J → R) →ₗ[K] (J → (Mat K n ⧸ P))}

/-- Every legal map satisfies the upper bound obtained by substituting
an optimal cut. No divisibility hypothesis is used. -/
theorem cut_bound (hs : (1 : Mat K n) ∈ S) (hg : Legal (cutSpace S P R) G) :
    finrank K (LinearMap.range G) + Fintype.card J * finrank K P ≤
      Fintype.card J * (finrank K R + cutRank S P R) := by
  obtain ⟨U,W,ho⟩ := exists_optimalCut S P R
  have hmaps : ∀ B ∈ cutSpace S P R, (U.comap R.subtype).map B ≤ W.map P.mkQ := by
    rintro _ ⟨A,hA,rfl⟩ _ ⟨x,hx,rfl⟩
    exact ⟨x.val * A,ho.right (Submodule.mul_mem_mul hx hA),rfl⟩
  have hker := hg.lower _ _ hmaps
  rw [cut_dom_dim ho.inside] at hker
  have hnull := G.finrank_range_add_finrank_ker
  rw [finrank_pi_fintype K (M := fun _ : J => R)] at hnull
  simp only [Finset.sum_const, Finset.card_univ, smul_eq_mul] at hnull
  have hdim : finrank K W = finrank K U + cutRank S P R := by
    rw [ho.cutRank_eq]
    exact (Nat.add_sub_of_le (cut_dim_le hs ho.right)).symm
  have he := congrArg (fun d => Fintype.card J * d) ((cut_quot_dim ho.lower).trans hdim)
  simp only [Nat.mul_add] at he ⊢
  omega

/-- Maximality produces the matching bound by lifting an optimal
dimension defect from the compressed space. -/
theorem cut_bound_eq (hs : (1 : Mat K n) ∈ S)
    (hg : Maximal (legalSpace (cutSpace S P R) J) G) :
    finrank K (LinearMap.range G) + Fintype.card J * finrank K P =
      Fintype.card J * (finrank K R + cutRank S P R) := by
  apply le_antisymm (cut_bound hs hg.1)
  obtain ⟨D,Z,hm,hker⟩ := hg.cut
  let U := D.map R.subtype
  let W := Z.comap P.mkQ
  have hUR : U ≤ R := by
    rintro _ ⟨x,_,rfl⟩
    exact x.property
  have hPW : P ≤ W := by
    intro x hx
    change P.mkQ x ∈ Z
    rw [show P.mkQ x = 0 from (Submodule.Quotient.mk_eq_zero P).mpr hx]
    exact Z.zero_mem
  have hr : U * S ≤ W := by
    apply Submodule.mul_le.mpr
    rintro _ ⟨x,hx,rfl⟩ A hA
    exact hm (cutArrow P R A) ⟨A,hA,rfl⟩ ⟨x,hx,rfl⟩
  have hZ : finrank K Z + finrank K P = finrank K W := by
    have he := cut_quot_dim hPW
    have heq : W.map P.mkQ = Z := Submodule.map_comap_eq_of_surjective
      (LinearMap.range_eq_top.mp P.range_mkQ) Z
    rwa [heq] at he
  have hD : finrank K U = finrank K D := Submodule.finrank_map_subtype_eq R D
  obtain ⟨U',W',ho⟩ := exists_optimalCut S P R
  have hmin : finrank K D + cutRank S P R ≤ finrank K Z + finrank K P := by
    rw [← hD, hZ, ho.cutRank_eq]
    have hl := ho.minimal U W hUR hPW hr
    have hb := cut_dim_le hs hr
    omega
  have he := Nat.mul_le_mul_left (Fintype.card J) hmin
  have hnull := G.finrank_range_add_finrank_ker
  rw [finrank_pi_fintype K (M := fun _ : J => R)] at hnull
  simp only [Finset.sum_const, Finset.card_univ, smul_eq_mul] at hnull
  simp only [Nat.mul_add] at he ⊢
  omega

/-- At every sufficiently large size the block maximum recovers the
dimension minimum between P and R, including the case of zero minimum. -/
theorem cut_formula (hs : (1 : Mat K n) ∈ S)
    (hdiv : ∀ q, q ∣ blockRank (cutSpace S P R) q) :
    ∃ N : ℕ, ∀ q ≥ N, blockRank (cutSpace S P R) q + q * finrank K P =
      q * (finrank K R + cutRank S P R) := by
  obtain ⟨h,N,hm⟩ := blockRank_eventual _ hdiv
  refine ⟨N,fun q hq => ?_⟩
  obtain ⟨G,hg,he⟩ := blockRank_attained (cutSpace S P R) q
  have htop := maximal_of_top_rank hg (h := h)
    (by rw [Fintype.card_fin, he]; exact (hm q).2 hq) (fun a => (hm a).1)
  have hc := cut_bound_eq hs htop
  rwa [he, Fintype.card_fin] at hc

end SubspaceLength.Linear

/-! Divisibility at every block size and the dimension minimum.
No rank-regularity hypothesis remains in the eventual formula. -/
namespace SubspaceLength.Linear
open Module Maximum
variable {K V W Λ : Type*} [Field K] [Infinite K]
  [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
  [FiniteDimensional K V] [FiniteDimensional K W] [Fintype Λ] {n : ℕ}

theorem Maximum.blockRank_dvd_of_span {L : Submodule K (V →ₗ[K] W)}
    {A : Λ → V →ₗ[K] W} (hs : Submodule.span K (Set.range A) = L) (q : ℕ) :
    q ∣ blockRank L q := by
  rw [← shift_rank_eq hs]
  refine (Shift.tensor_twisted K Λ q W).dvd_stable _ ?_
  rintro _ ⟨x,rfl⟩
  exact ⟨_, (Shift.tensorShift_blow A x).symm⟩

theorem Maximum.blockRank_dvd (L : Submodule K (V →ₗ[K] W)) (q : ℕ) :
    q ∣ blockRank L q := by
  let b := finBasis K L
  apply blockRank_dvd_of_span (A := L.subtype ∘ b)
  rw [Set.range_comp, ← Submodule.map_span, b.span_eq, Submodule.map_top, Submodule.range_subtype]

theorem Maximum.blockRank_stable (L : Submodule K (V →ₗ[K] W)) :
    ∃ h N : ℕ, ∀ q, blockRank L q ≤ q*h ∧ (N ≤ q → blockRank L q = q*h) :=
  blockRank_eventual L (blockRank_dvd L)

theorem cut_formula_eventual {S : Submodule K (Mat K n)} (hs : (1 : Mat K n) ∈ S)
    (P R : Submodule K (Mat K n)) :
    ∃ N, ∀ q ≥ N, blockRank (cutSpace S P R) q + q * finrank K P =
      q * (finrank K R + cutRank S P R) :=
  cut_formula hs (blockRank_dvd (cutSpace S P R))

end SubspaceLength.Linear

/-! Interpreting the rank of a compressed block matrix after scalar
extension as the dimension of a sum of two spaces of block vectors. -/

namespace SubspaceLength.Linear

open Module Maximum TensorProduct

variable {K F V W Λ : Type*} [Field K] [Field F] [Algebra K F]
  [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
  {J : Type} {n : ℕ}

theorem inj_extend_subtype (F : Type*) [Field F] [Algebra K F] (P : Submodule K V) :
    Function.Injective (P.subtype.baseChange F) := by
  obtain ⟨g,hg⟩ := P.subtype.exists_leftInverse_of_injective P.ker_subtype
  have he : (g.baseChange F).comp (P.subtype.baseChange F) = LinearMap.id := by
    rw [← LinearMap.baseChange_comp, hg, LinearMap.baseChange_id]
  have hl : Function.LeftInverse (g.baseChange F) (P.subtype.baseChange F) :=
    fun x => LinearMap.congr_fun he x
  exact hl.injective

theorem finrank_extend (F : Type*) [Field F] [Algebra K F] (P : Submodule K V) :
    finrank F (P.baseChange F) = finrank K P := by
  rw [Submodule.baseChange, LinearMap.finrank_range_of_inj (inj_extend_subtype F P),
    finrank_baseChange]

theorem ker_extend_mkQ (F : Type*) [Field F] [Algebra K F] [FiniteDimensional K V]
    (P : Submodule K V) :
    LinearMap.ker (P.mkQ.baseChange F) = P.baseChange F := by
  have hs : LinearMap.range (P.mkQ.baseChange F) = ⊤ :=
    LinearMap.range_eq_top.mpr
      (LinearMap.baseChange_surjective F (LinearMap.range_eq_top.mp P.range_mkQ))
  have hd := (P.mkQ.baseChange F).finrank_range_add_finrank_ker
  rw [hs, finrank_top, finrank_baseChange, finrank_baseChange] at hd
  symm
  apply Submodule.eq_of_le_of_finrank_le
  · rintro _ ⟨x,rfl⟩
    apply LinearMap.mem_ker.mpr
    change ((P.mkQ.baseChange F).comp (P.subtype.baseChange F)) x = 0
    have hzero : P.mkQ.comp P.subtype = 0 := by
      apply LinearMap.ext
      intro y
      exact (Submodule.Quotient.mk_eq_zero P).mpr y.property
    rw [← LinearMap.baseChange_comp, hzero, LinearMap.baseChange_zero]
    rfl
  · rw [finrank_extend]
    have he := P.finrank_quotient_add_finrank
    omega

/-- Apply a linear map independently to each block. -/
def mapCopies (J : Type) (f : V →ₗ[K] W) : (J → V) →ₗ[K] (J → W) where
  toFun x i := f (x i)
  map_add' x y := funext fun i => map_add f (x i) (y i)
  map_smul' c x := funext fun i => map_smul f c (x i)

theorem ker_mapCopies (J : Type) (f : V →ₗ[K] W) :
    LinearMap.ker (mapCopies J f) = copies J (LinearMap.ker f) := by
  ext x
  rw [LinearMap.mem_ker, mem_copies]
  exact ⟨fun h i => LinearMap.mem_ker.mpr (congrFun h i),
    fun h => funext fun i => LinearMap.mem_ker.mp (h i)⟩

theorem range_mapCopies (J : Type) (f : V →ₗ[K] W) :
    LinearMap.range (mapCopies J f) = copies J (LinearMap.range f) := by
  ext y
  rw [mem_copies]
  constructor
  · rintro ⟨x,rfl⟩ i
    exact ⟨x i,rfl⟩
  · intro hy
    choose x hx using fun i => LinearMap.mem_range.mp (hy i)
    exact ⟨x,funext hx⟩

section
variable [Fintype Λ] [Fintype J]

set_option maxHeartbeats 750000 in
/-- Compression commutes with block evaluation over an arbitrary extension. -/
theorem cut_blow_comp (P R : Submodule K (Mat K n)) (A : Λ → Mat K n)
    (y : Λ × J × J → F) :
    blow (fun l => cutArrow P R (A l)) y =
      (mapCopies J (P.mkQ.baseChange F)).comp
        ((blow (fun l => LinearMap.mulRight K (A l)) y).comp
          (mapCopies J (R.subtype.baseChange F))) := by
  apply LinearMap.ext
  intro x
  funext i
  change blow (fun l => cutArrow P R (A l)) y x i = P.mkQ.baseChange F
    (blow (fun l => LinearMap.mulRight K (A l)) y (mapCopies J (R.subtype.baseChange F) x) i)
  rw [blow_apply, blow_apply, map_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro l _
  rw [map_smul]
  have he : cutArrow P R (A l) =
      P.mkQ.comp ((LinearMap.mulRight K (A l)).comp R.subtype) := rfl
  rw [he, LinearMap.baseChange_comp, LinearMap.baseChange_comp]
  rfl

/-- The rank identity is valid at every point y. Genericity is needed
only to identify the rank with the maximum at this block count. -/
theorem cut_blow_rank (P R : Submodule K (Mat K n)) (A : Λ → Mat K n)
    (y : Λ × J × J → F) :
    finrank F (LinearMap.range (blow (fun l => cutArrow P R (A l)) y)) +
      Fintype.card J * finrank K P =
    finrank F (copies J (P.baseChange F) ⊔
      (copies J (R.baseChange F)).map (blow (fun l => LinearMap.mulRight K (A l)) y) :
        Submodule F (J → F ⊗[K] Mat K n)) := by
  let U := (copies J (R.baseChange F)).map (blow (fun l => LinearMap.mulRight K (A l)) y)
  let Z := copies J (P.baseChange F)
  let π := mapCopies J (P.mkQ.baseChange F)
  have hk : LinearMap.ker π = Z := by
    rw [show π = mapCopies J (P.mkQ.baseChange F) from rfl, ker_mapCopies, ker_extend_mkQ]
  have hd := dim_map_ker U π
  rw [hk] at hd
  have he := Submodule.finrank_sup_add_finrank_inf_eq Z U
  rw [inf_comm Z U] at he
  have hz : finrank F Z = Fintype.card J * finrank K P := by
    rw [show Z = copies J (P.baseChange F) from rfl, dim_copies, finrank_extend]
  rw [cut_blow_comp, LinearMap.range_comp, LinearMap.range_comp, range_mapCopies]
  change finrank F (U.map π) + Fintype.card J * finrank K P =
    finrank F (Z ⊔ U : Submodule F (J → F ⊗[K] Mat K n))
  omega

end

/-- A space of block vectors after extension of scalars. -/
abbrev extCopies (F : Type*) [Field F] [Algebra K F] (J : Type) (P : Submodule K V) :
    Submodule F (J → F ⊗[K] V) :=
  copies (K := F) (V := F ⊗[K] V) J (P.baseChange F)

theorem extCopies_mono (F : Type*) [Field F] [Algebra K F] (J : Type)
    {P Q : Submodule K V} (h : P ≤ Q) : extCopies F J P ≤ extCopies F J Q := by
  intro x hx
  apply mem_copies.mpr
  intro i
  apply (Submodule.baseChange_gc K V F).monotone_l h
  exact mem_copies.mp hx i

theorem dim_extCopies [FiniteDimensional K V] (F : Type*) [Field F] [Algebra K F]
    (J : Type) [Fintype J] (P : Submodule K V) :
    finrank F (extCopies F J P) = Fintype.card J * finrank K P := by
  rw [extCopies, dim_copies, finrank_extend]

theorem map_extend_le (F : Type*) [Field F] [Algebra K F] {P : Submodule K V}
    {Q : Submodule K W} {f : V →ₗ[K] W} (h : P.map f ≤ Q) :
    (P.baseChange F).map (f.baseChange F) ≤ Q.baseChange F := by
  rw [Submodule.map_le_iff_le_comap, Submodule.baseChange_le_iff_le_comap]
  intro x hx
  change (f.baseChange F) ((1 : F) ⊗ₜ[K] x) ∈ Q.baseChange F
  rw [LinearMap.baseChange_tmul]
  exact Submodule.tmul_mem_baseChange_of_mem _ (h ⟨x,hx,rfl⟩)

theorem map_extCopies_blow_le [Fintype Λ] [Fintype J] {P : Submodule K V}
    {Q : Submodule K W} {B : Λ → V →ₗ[K] W} (y : Λ × J × J → F)
    (h : ∀ l, P.map (B l) ≤ Q) :
    (extCopies F J P).map (blow B y) ≤ extCopies F J Q := by
  rintro _ ⟨x,hx,rfl⟩
  apply mem_copies.mpr
  intro i
  rw [blow_apply]
  exact Submodule.sum_mem _ fun j _ => Submodule.sum_mem _ fun l _ =>
    Submodule.smul_mem _ _ (map_extend_le F (h l) ⟨x j, mem_copies.mp hx j,rfl⟩)

variable {S P R U W₀ : Submodule K (Mat K n)}
  {T : Module.End F (J → F ⊗[K] Mat K n)}

/-- The dimension equation used at a generic point. -/
def CutDimension [Fintype J] (S P R : Submodule K (Mat K n))
    (T : Module.End F (J → F ⊗[K] Mat K n)) : Prop :=
  finrank F (extCopies F J P ⊔ (extCopies F J R).map T :
    Submodule F (J → F ⊗[K] Mat K n)) =
      Fintype.card J * (finrank K R + cutRank S P R)

theorem cutDimension_of_blow [Fintype Λ] [Fintype J]
    (A : Λ → Mat K n) (y : Λ × J × J → F)
    (hr : finrank F (LinearMap.range (blow (fun l => cutArrow P R (A l)) y)) +
      Fintype.card J * finrank K P = Fintype.card J * (finrank K R + cutRank S P R)) :
    CutDimension S P R (blow (fun l => LinearMap.mulRight K (A l)) y) :=
  (cut_blow_rank P R A y).symm.trans hr

private theorem dim_extCopies_map [Fintype J] (hi : Function.Injective T)
    (P : Submodule K (Mat K n)) :
    finrank F ((extCopies F J P).map T) = Fintype.card J * finrank K P := by
  rw [← (Submodule.equivMapOfInjective T hi (extCopies F J P)).finrank_eq, dim_extCopies]

/-- For an optimal pair, one dimension equation suffices for both
the spanning and the intersection statements. -/
theorem OptimalCut.exact_copies [Fintype J] (ho : OptimalCut S P R U W₀)
    (hs : (1 : Mat K n) ∈ S) (hi : Function.Injective T) (hr : CutDimension S P R T)
    (hm : (extCopies F J U).map T ≤ extCopies F J W₀) :
    extCopies F J W₀ = extCopies F J P ⊔ (extCopies F J U).map T ∧
    extCopies F J W₀ ⊓ (extCopies F J R).map T = (extCopies F J U).map T := by
  let X := extCopies F J P
  let Y := (extCopies F J R).map T
  let Z := (extCopies F J U).map T
  let D := extCopies F J W₀
  have hx : X ≤ D := extCopies_mono F J ho.lower
  have hz : Z ≤ Y := Submodule.map_mono (extCopies_mono F J ho.inside)
  have hsub : X ⊔ Z ≤ D := sup_le hx hm
  have hsub' : Z ≤ (X ⊔ Z) ⊓ Y := le_inf le_sup_right hz
  have hdim : finrank K W₀ = finrank K U + cutRank S P R := by
    rw [ho.cutRank_eq]
    have hle : U ≤ W₀ := by
      intro x hx
      exact ho.right (by simpa only [mul_one] using Submodule.mul_mem_mul hx hs)
    exact (Nat.add_sub_of_le (Submodule.finrank_mono hle)).symm
  have hsum := Submodule.finrank_sup_add_finrank_inf_eq (X ⊔ Z) Y
  rw [sup_assoc, sup_eq_right.mpr hz] at hsum
  have htotal : finrank F (X ⊔ Y : Submodule F (J → F ⊗[K] Mat K n)) +
      finrank F Z = finrank F D + finrank F Y := by
    change finrank F (X ⊔ Y : Submodule F (J → F ⊗[K] Mat K n)) =
      Fintype.card J * (finrank K R + cutRank S P R) at hr
    rw [hr, show finrank F Z = _ from dim_extCopies_map hi U,
      show finrank F Y = _ from dim_extCopies_map hi R,
      show finrank F D = _ from dim_extCopies F J W₀, hdim, Nat.mul_add, Nat.mul_add]
    omega
  have hxz := Submodule.finrank_mono hsub
  have hyz := Submodule.finrank_mono hsub'
  have he : D = X ⊔ Z := (Submodule.eq_of_le_of_finrank_le hsub (by omega)).symm
  change D = X ⊔ Z ∧ D ⊓ Y = Z
  refine ⟨he,?_⟩
  rw [he]
  exact (Submodule.eq_of_le_of_finrank_le hsub' (by omega)).symm

theorem OptimalCut.exact_blow [Fintype Λ] [Fintype J]
    (ho : OptimalCut S P R U W₀) (hs : (1 : Mat K n) ∈ S)
    {A : Λ → Mat K n} {y : Λ × J × J → F} (ha : ∀ l, A l ∈ S)
    (hi : Function.Injective (blow (fun l => LinearMap.mulRight K (A l)) y))
    (hr : CutDimension S P R (blow (fun l => LinearMap.mulRight K (A l)) y)) :
    extCopies F J W₀ = extCopies F J P ⊔
      (extCopies F J U).map (blow (fun l => LinearMap.mulRight K (A l)) y) ∧
    extCopies F J W₀ ⊓ (extCopies F J R).map (blow (fun l => LinearMap.mulRight K (A l)) y) =
      (extCopies F J U).map (blow (fun l => LinearMap.mulRight K (A l)) y) := by
  apply ho.exact_copies hs hi hr
  apply map_extCopies_blow_le
  rintro l _ ⟨x,hx,rfl⟩
  exact ho.right (Submodule.mul_mem_mul hx (ha l))

end SubspaceLength.Linear
