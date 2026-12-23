module

public import MatrixLength.Degree.Pencil

@[expose] public section

noncomputable section
namespace MatrixLength.Interpolation
open Matrix Module Polynomial Filter

variable {F E W : Type*} [Field F] [AddCommGroup E] [Module F E]
    [AddCommGroup W] [Module F W]

/-- A vector-valued function whose linear coordinates are polynomials. -/
def PolyVec (f : F → E) : Prop :=
  ∀ φ : E →ₗ[F] F, ∃ p : F[X], ∀ t, p.eval t = φ (f t)

theorem PolyVec.const (v : E) : PolyVec (fun _ : F => v) :=
  fun φ => ⟨C (φ v),fun _ => eval_C⟩

theorem PolyVec.smul {f : F → E} (hf : PolyVec f) (p : F[X]) :
    PolyVec (fun t => p.eval t • f t) := by
  intro φ
  obtain ⟨q,hq⟩ := hf φ
  exact ⟨p*q,fun t => by rw [eval_mul,hq,map_smul,smul_eq_mul]⟩

theorem PolyVec.scale {f : F → E} (hf : PolyVec f) :
    PolyVec (fun t => t • f t) := by simpa only [eval_X] using hf.smul X

theorem PolyVec.add {f g : F → E} (hf : PolyVec f) (hg : PolyVec g) :
    PolyVec (fun t => f t + g t) := by
  intro φ
  obtain ⟨p,hp⟩ := hf φ
  obtain ⟨q,hq⟩ := hg φ
  exact ⟨p+q,fun t => by rw [eval_add,hp,hq,map_add]⟩

theorem PolyVec.sum {ι : Type*} [Fintype ι] {f : ι → F → E}
    (hf : ∀ i, PolyVec (f i)) : PolyVec (fun t => ∑ i, f i t) := by
  intro φ
  choose p hp using fun i => hf i φ
  exact ⟨∑ i, p i,fun t => by simp only [eval_finsetSum,hp,map_sum]⟩

variable [FiniteDimensional F E]

/-- Lift a vector in the varying image. Clearing the denominator preserves
the prescribed value at zero. -/
theorem path_lift (A : F → E →ₗ[F] W) (f : F → W)
    (hA : ∀ v, PolyVec (fun t => A t v)) (hf : PolyVec f) :
    ∃ (p : F[X]) (y : F → E), p.eval 0 = 1 ∧ PolyVec y ∧
      PolyVec (fun t => A t (y t)) ∧ ∀ᶠ t in cofinite,
      finrank F (LinearMap.range (A 0)) ≤ finrank F (LinearMap.range (A t)) ∧
      (finrank F (LinearMap.range (A t)) ≤ finrank F (LinearMap.range (A 0)) →
        f t ∈ LinearMap.range (A t) → A t (y t) = p.eval t • f t) := by
  classical
  let r := finrank F (LinearMap.range (A 0))
  let b := Module.finBasis F (LinearMap.range (A 0))
  obtain ⟨g,hg⟩ := b.equivFun.toLinearMap.exists_extend
  choose v hv using fun i : Fin r => (b i).property
  choose P hP using fun (i j : Fin r) => hA (v j) ((LinearMap.proj i).comp g)
  choose q hq using fun i : Fin r => hf ((LinearMap.proj i).comp g)
  let D : Mat F[X] r := Matrix.of P
  let M := fun t => (evalRingHom t).mapMatrix D
  have he (t : F) (i j : Fin r) : M t i j = g (A t (v j)) i := hP i j t
  have h₀ : M 0 = 1 := by
    ext i j
    rw [he,hv,Matrix.one_apply]
    have h := DFunLike.congr_fun hg (b j)
    have he' : g (b j) = b.equivFun (b j) := h
    rw [he',Basis.equivFun_self]
    exact if_congr eq_comm rfl rfl
  have hd (t : F) : D.det.eval t = (M t).det := RingHom.map_det (evalRingHom t) D
  have hd₀ : D.det.eval 0 = 1 := by rw [hd,h₀,det_one]
  have hn : D.det ≠ 0 := fun e => by rw [e,eval_zero] at hd₀; exact zero_ne_one hd₀
  let c := D.cramer q
  let y := fun t : F => ∑ i : Fin r, (c i).eval t • v i
  refine ⟨D.det,y,hd₀,PolyVec.sum (f := fun i t => (c i).eval t • v i)
    (fun i => (PolyVec.const _).smul _),?_,?_⟩
  · simp only [y,map_sum,map_smul]
    exact PolyVec.sum (f := fun i t => (c i).eval t • A t (v i))
      (fun i => (hA _).smul _)
  filter_upwards [eval_ne_cofinite hn] with t ht
  let G := g.domRestrict (LinearMap.range (A t))
  have hmul (w : Fin r → F) :
      g (A t (∑ i : Fin r, w i • v i)) = M t *ᵥ w := by
    funext i
    simp only [map_sum,map_smul,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,
      mulVec,dotProduct,he]
    exact Finset.sum_congr rfl fun j _ => mul_comm _ _
  have hs : Function.Surjective G := by
    have hu : IsUnit (M t) := (Matrix.isUnit_iff_isUnit_det _).mpr
      (isUnit_iff_ne_zero.mpr (by rwa [← hd]))
    intro u
    obtain ⟨w,hw⟩ := Matrix.mulVec_surjective_iff_isUnit.mpr hu u
    exact ⟨(A t).rangeRestrict _,(hmul w).trans hw⟩
  have hr := G.finrank_range_le
  rw [LinearMap.range_eq_top.mpr hs,finrank_top,finrank_pi,Fintype.card_fin] at hr
  refine ⟨hr,fun hr' hm => ?_⟩
  have hdim : finrank F (LinearMap.range (A t)) = finrank F (Fin r → F) := by
    rw [finrank_pi,Fintype.card_fin]
    exact le_antisymm hr' hr
  have hi := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim).mpr hs
  suffices h : g (A t (y t)) = g (D.det.eval t • f t) from
    congrArg Subtype.val (hi (a₁ := (A t).rangeRestrict (y t))
      (a₂ := ⟨_,(LinearMap.range (A t)).smul_mem _ hm⟩) h)
  rw [hmul,map_smul]
  funext i
  have hh := (evalRingHom t).map_mulVec D c i
  rw [show D *ᵥ c = D.det • q from Matrix.mulVec_cramer D q,Pi.smul_apply,smul_eq_mul,
    map_mul] at hh
  have heq : evalRingHom t (q i) = g (f t) i := hq i t
  rw [heq] at hh
  exact hh.symm

end MatrixLength.Interpolation

end

namespace SubspaceLength.Linear.OrbitPrefix
open Module Filter MatrixLength.Interpolation

variable {F E W : Type*} [Field F] [AddCommGroup E] [Module F E]
  [FiniteDimensional F E] [AddCommGroup W] [Module F W]

private theorem rank_open_of_injective {ι : Type*} {f : ι → F}
    (hf : Function.Injective f) (A B : E →ₗ[F] W) :
    ∀ᶠ t : ι in cofinite, finrank F (LinearMap.range A) ≤
      finrank F (LinearMap.range (A + f t • B)) := by
  obtain ⟨_, _, _, _, _, h⟩ := path_lift (fun t : F => A + t • B)
    (fun _ => 0) (fun v => (PolyVec.const (A v)).add (PolyVec.const (B v)).scale)
    (PolyVec.const _)
  filter_upwards [hf.tendsto_cofinite.eventually h] with t ht
  have hs := ht.1
  change finrank F (LinearMap.range (A + (0:F) • B)) ≤ _ at hs
  rwa [zero_smul, add_zero] at hs

/-- All but finitely many ground-field perturbations preserve a rank lower bound. -/
theorem rank_open (K : Type*) [Field K] [Algebra K F] (A B : E →ₗ[F] W) :
    ∀ᶠ t : K in cofinite, finrank F (LinearMap.range A) ≤
      finrank F (LinearMap.range (A + (algebraMap K F t) • B)) :=
  rank_open_of_injective (algebraMap K F).injective A B

end SubspaceLength.Linear.OrbitPrefix

/-!
# Descending a rank bound to ground-field coefficients

For a family of maps over an extension field, every attainable lower
bound on the rank of a finite linear combination can be attained using
coefficients from the infinite ground field. We replace one coefficient
at a time, using a cofinite set of admissible points on a line.
-/

namespace SubspaceLength.Linear.OrbitTransfer
open Module Filter

variable {K F ι U V : Type*} [Field K] [Infinite K] [Field F] [Algebra K F]
    [AddCommGroup U] [Module F U] [FiniteDimensional F U] [AddCommGroup V] [Module F V]

private theorem coeff_choice (K : Type*) [Field K] [Infinite K] [Algebra K F]
    (M A : U →ₗ[F] V) (c : F) :
    ∃ t : K, finrank F (LinearMap.range (M + c • A)) ≤
      finrank F (LinearMap.range (M + algebraMap K F t • A)) := by
  have hi : Function.Injective (fun t : K => algebraMap K F t - c) :=
    fun _ _ h => (algebraMap K F).injective (sub_left_injective h)
  have h := OrbitPrefix.rank_open F (M + c • A) A
  obtain ⟨t, ht⟩ := (hi.tendsto_cofinite.eventually h).exists
  refine ⟨t, ?_⟩
  have he : M + c • A + (algebraMap K F t - c) • A = M + algebraMap K F t • A := by
    rw [sub_smul, add_assoc, add_comm _ (_ - _), sub_add_cancel]
  rw [← he]
  exact ht

theorem rank_descent (A : ι → U →ₗ[F] V) {M : U →ₗ[F] V}
    (hM : M ∈ Submodule.span F (Set.range A)) :
    ∃ f : ι →₀ K, finrank F (LinearMap.range M) ≤
      finrank F (LinearMap.range (∑ i ∈ f.support, algebraMap K F (f i) • A i)) := by
  classical
  let : Module K V := Module.compHom V (algebraMap K F)
  let : IsScalarTower K F V := IsScalarTower.of_algebraMap_smul fun _ _ => rfl
  obtain ⟨c, rfl⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp hM
  have lower (s : Finset ι) (D : U →ₗ[F] V) :
      ∃ f : ι →₀ K, finrank F (LinearMap.range (D + ∑ i ∈ s, c i • A i)) ≤
        finrank F (LinearMap.range (D + Finsupp.linearCombination K A f)) := by
    induction s using Finset.induction_on generalizing D with
    | empty => exact ⟨0, by rw [Finset.sum_empty, map_zero]⟩
    | @insert i s hi ih =>
      obtain ⟨f, hf⟩ := ih (D + c i • A i)
      obtain ⟨t, ht⟩ := coeff_choice K (D + Finsupp.linearCombination K A f) (A i) (c i)
      refine ⟨f + Finsupp.single i t, ?_⟩
      rw [Finset.sum_insert hi, ← add_assoc, map_add, Finsupp.linearCombination_single,
        ← IsScalarTower.algebraMap_smul F t, ← add_assoc]
      rw [add_right_comm D (c i • A i) (Finsupp.linearCombination K A f)] at hf
      exact hf.trans ht
  obtain ⟨f, hf⟩ := lower c.support 0
  rw [zero_add,zero_add] at hf
  have he : Finsupp.linearCombination K A f = ∑ i ∈ f.support, algebraMap K F (f i) • A i := by
    simp only [Finsupp.linearCombination_apply, Finsupp.sum, IsScalarTower.algebraMap_smul F]
  rw [he] at hf
  exact ⟨f, hf⟩

/-- Surjectivity of a linear combination descends to the ground field. -/
theorem linear_descent [FiniteDimensional F V] (A : ι → U →ₗ[F] V)
    (h : ∃ M ∈ Submodule.span F (Set.range A), LinearMap.range M = ⊤) :
    ∃ f : ι →₀ K, LinearMap.range (∑ i ∈ f.support, algebraMap K F (f i) • A i) = ⊤ := by
  obtain ⟨M, hm, hr⟩ := h
  obtain ⟨f, hf⟩ := rank_descent (K := K) A hm
  rw [hr] at hf
  exact ⟨f, Submodule.eq_of_le_of_finrank_le le_top hf⟩

end SubspaceLength.Linear.OrbitTransfer
