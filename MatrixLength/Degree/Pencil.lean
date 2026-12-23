module

public import Mathlib.LinearAlgebra.Charpoly.Basic
public import MatrixLength.Degree.Orbit

@[expose] public section

noncomputable section
namespace MatrixLength
open Matrix Polynomial Filter
variable {F : Type*} [Field F] {n : ℕ}

theorem det_pencil (B Y : Mat F n) :
    ∃ R : F[X], R.natDegree ≤ Y.rank ∧ ∀ t : F, R.eval t = (B+t • Y).det := by
  by_cases h : ∀ t : F, (B+t • Y).det = 0
  · exact ⟨0,by simp,fun t => (eval_zero).trans (h t).symm⟩
  push Not at h
  obtain ⟨s,hs⟩ := h
  let D := B+s • Y
  have hd : IsUnit D.det := isUnit_iff_ne_zero.mpr hs
  obtain ⟨U,V,hY⟩ := rank_factorization Y
  let M := V * (D⁻¹*U)
  let I : Mat F Y.rank := 1
  let Q := ((X : F[X]) • M.map C + I.map C : Mat (Polynomial F) Y.rank).det
  have hq : Q.natDegree ≤ Y.rank := by
    simpa only [Fintype.card_fin] using natDegree_det_X_add_C_le M I
  have he (x : F) : Q.eval x = (x • M + I).det := by
    let f := evalRingHom x
    have he' : f.mapMatrix ((X : F[X]) • M.map C + I.map C) = x • M + I := by
      ext i j
      change (X * C (M i j) + C (I i j)).eval x = x * M i j + I i j
      rw [eval_add,eval_mul,eval_X,eval_C,eval_C]
    exact (RingHom.map_det f _).trans (congrArg Matrix.det he')
  refine ⟨C D.det * Q.comp (X-C s),?_,?_⟩
  · exact natDegree_mul_le.trans (by
      rw [natDegree_C,zero_add]
      apply natDegree_comp_le.trans
      simpa only [natDegree_X_sub_C,Nat.mul_one] using hq)
  intro t
  rw [eval_mul,eval_C,eval_comp,eval_sub,eval_X,eval_C,he]
  change D.det * ((t-s) • (V*(D⁻¹*U)) + 1).det = _
  rw [add_comm,← Matrix.mul_smul,det_one_add_mul_comm,← det_mul,Matrix.mul_add,Matrix.mul_one,
    ← Matrix.mul_assoc D,Matrix.mul_smul,← Matrix.mul_assoc,Matrix.mul_nonsing_inv D hd,
    Matrix.one_mul,Matrix.smul_mul,← hY,sub_smul]
  unfold D
  congr 1
  rw [add_assoc, add_comm _ (_ - _), sub_add_cancel]

theorem polynomial_ext_cofinite [Infinite F] {p q : F[X]}
    (h : ∀ᶠ t in (cofinite : Filter F), p.eval t = q.eval t) : p = q := by
  apply Polynomial.eq_of_infinite_eval_eq
  exact (eventually_cofinite.mp h).infinite_compl.mono fun _ hx => not_not.mp hx

theorem eval_ne_cofinite {d : F[X]} (hd : d ≠ 0) :
    ∀ᶠ t in (cofinite : Filter F), d.eval t ≠ 0 := by
  apply eventually_cofinite.mpr
  simpa only [not_not,Polynomial.IsRoot] using Polynomial.finite_setOfPred_isRoot hd

end MatrixLength

end

noncomputable section
namespace MatrixLength
open Matrix Module Polynomial Filter
variable {F : Type*} [Field F] {n d : ℕ}

theorem pencil_entry_eval (g : Mat F n →ₗ[F] Fin d → F)
    (Z : Matrix (Fin n) (Fin n) F[X]) (t : F) (i : Fin d) :
    (∑ a, ∑ b, Z a b * C (g (Matrix.single a b 1) i)).eval t =
      g ((evalRingHom t).mapMatrix Z) i := by
  conv_rhs => rw [Matrix.matrix_eq_sum_single ((evalRingHom t).mapMatrix Z)]
  simp only [eval_finsetSum,eval_mul,eval_C,map_sum,Finset.sum_apply]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  have he : Matrix.single a b (((evalRingHom t).mapMatrix Z) a b) =
      (Z a b).eval t • Matrix.single a b (1 : F) := by
    rw [Matrix.smul_single,smul_eq_mul,mul_one]
    rfl
  rw [he,map_smul,Pi.smul_apply,smul_eq_mul]

end MatrixLength

end

/-!
# Powers in the span of the resolvent

Over an infinite field, specializing at zero after clearing a determinant
is valid even when finitely many parameters have been discarded.
-/

noncomputable section
namespace MatrixLength
open Matrix Polynomial Filter

variable {F : Type*} [Field F] [Infinite F] {n : ℕ}
  {K U : Mat F n} {V : Submodule F (Mat F n)}

private theorem specialize_resolvent
    (h : ∀ᶠ t in (cofinite : Filter F),
      IsUnit (1 - t • K).det ∧ U * (1 - t • K)⁻¹ ∈ V) :
    U ∈ V := by
  by_contra hn
  obtain ⟨φ,hφ,hker⟩ := Submodule.exists_le_ker_of_notMem hn
  let g : Mat F n →ₗ[F] Fin 1 → F :=
    LinearMap.pi fun _ => φ.comp (LinearMap.mulLeft F U)
  let Z : Matrix (Fin n) (Fin n) F[X] := fun i j =>
    C ((1 : Mat F n) i j) - X * C (K i j)
  let p : F[X] := ∑ i, ∑ j, Z.adjugate i j * C (g (Matrix.single i j 1) 0)
  have he (t : F) : p.eval t = φ (U * (1 - t • K).adjugate) := by
    have hz : (evalRingHom t).mapMatrix Z = 1 - t • K := by
      ext i j
      change (C ((1 : Mat F n) i j) - X * C (K i j)).eval t = _
      rw [eval_sub,eval_C,eval_mul,eval_X,eval_C,Matrix.sub_apply,Matrix.smul_apply,
        smul_eq_mul]
    have ha : (evalRingHom t).mapMatrix Z.adjugate = (1 - t • K).adjugate :=
      (RingHom.map_adjugate (evalRingHom t) Z).trans (congrArg Matrix.adjugate hz)
    unfold p
    rw [pencil_entry_eval,ha]
    rfl
  have hp : p = 0 := by
    apply polynomial_ext_cofinite
    filter_upwards [h] with t ht
    rw [he,eval_zero]
    let A := 1 - t • K
    have hadj : A.adjugate = A.det • A⁻¹ := by
      calc
        _ = A.adjugate * (A * A⁻¹) := by rw [Matrix.mul_nonsing_inv A ht.1,Matrix.mul_one]
        _ = _ := by rw [← Matrix.mul_assoc,adjugate_mul,Matrix.smul_mul,Matrix.one_mul]
    rw [hadj,Matrix.mul_smul]
    exact hker (V.smul_mem _ ht.2)
  apply hφ
  change φ U = 0
  simpa only [hp,eval_zero,zero_smul,sub_zero,adjugate_one,Matrix.mul_one] using (he 0).symm

theorem powers_of_resolvent
    (h : ∀ t : F, IsUnit (1 - t • K).det → (1 - t • K)⁻¹ ∈ V)
    (j : ℕ) : K^j ∈ V := by
  obtain ⟨p,_,hp⟩ := det_pencil (1 : Mat F n) (-K)
  have hp' (t : F) : p.eval t = (1 - t • K).det := by
    rw [hp,smul_neg,sub_eq_add_neg]
  have h₀ : p ≠ 0 := by
    intro he
    have := hp' 0
    simp [he] at this
  have hunit : ∀ᶠ t in (cofinite : Filter F), IsUnit (1 - t • K).det := by
    filter_upwards [eval_ne_cofinite h₀] with t ht
    exact isUnit_iff_ne_zero.mpr (by rwa [← hp'])
  have hall (i : ℕ) : ∀ᶠ t in (cofinite : Filter F),
      IsUnit (1 - t • K).det ∧ K^i * (1 - t • K)⁻¹ ∈ V := by
    induction i with
    | zero =>
      filter_upwards [hunit] with t ht
      exact ⟨ht,by rw [pow_zero,Matrix.one_mul]; exact h t ht⟩
    | succ i ih =>
      have hi := specialize_resolvent ih
      filter_upwards [ih,eventually_cofinite_ne 0] with t ht ht₀
      refine ⟨ht.1, (V.smul_mem_iff ht₀).mp ?_⟩
      have he := congrArg (fun M : Mat F n => K^i * M)
        (Matrix.mul_nonsing_inv (1 - t • K) ht.1)
      simp only [Matrix.sub_mul,Matrix.one_mul,Matrix.mul_sub,Matrix.mul_one,
        Matrix.smul_mul,Matrix.mul_smul,← Matrix.mul_assoc,← pow_succ] at he
      have hswap {A B C : Mat F n} (eq : A-B=C) : B=A-C := by
        rw [← eq,sub_sub_cancel]
      rw [hswap he]
      exact V.sub_mem ht.2 hi
  exact specialize_resolvent (hall j)

end MatrixLength

end
