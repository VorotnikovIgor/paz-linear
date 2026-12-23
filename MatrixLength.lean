module

public import Mathlib.Analysis.Real.Sqrt
public import MatrixLength.Basic
import MatrixLength.Bounds

/-! # Three length bounds for generating sets of full matrix algebras -/

public section

namespace MatrixLength

variable {F : Type*} [Field F] {n : ℕ} [NeZero n] {S : Set (Mat F n)}

/-- The linear bound in every positive dimension. -/
theorem length_le_linear (hg : Algebra.adjoin F S = ⊤) :
    (length S : ℝ) ≤ 3 / Real.sqrt 2 * n - 2 := by
  have hr : 2 * ((length S : ℝ) + 2)^2 ≤ 9 * (n : ℝ)^2 := by
    exact_mod_cast length_sq_le hg
  rw [le_sub_iff_add_le, div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow, Real.sq_sqrt (by norm_num)]
  nlinarith only [hr]

/-- The bound 2n − 2 for matrices of order at most 33. -/
theorem length_le_of_dim_le_33 (hg : Algebra.adjoin F S = ⊤) (hn : n ≤ 33) :
    length S ≤ 2 * n - 2 :=
  length_le_small hg (.inl hn)

/-- The bound 2n − 2 for matrices of odd order at most 43. -/
theorem length_le_of_odd_dim_le_43 (hg : Algebra.adjoin F S = ⊤) (hn : n ≤ 43) (ho : Odd n) :
    length S ≤ 2 * n - 2 :=
  length_le_small hg (.inr ⟨hn, ho⟩)

end MatrixLength
