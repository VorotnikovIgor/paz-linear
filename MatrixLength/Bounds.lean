module

public import MatrixLength.Amplification.Companion
public import MatrixLength.Orbit.Area
public import MatrixLength.Orbit.Chain
public import MatrixLength.Orbit.Limit

@[expose] public section

/-!
# From the orbit estimate to bounds on generating sets

For each rational upper bound a/b on 3/√2, the orbit estimate implies
the asymptotic bound for pairs. A degree estimate over the algebraic
closure gives b(ℓ + 2) ≤ an. A weighted degree estimate yields the
bound ℓ ≤ 2n − 2 under the two additional conditions on n.
-/

namespace MatrixLength
open Amplification

variable {F : Type*} [Field F] {n : ℕ}

/-- The orbit estimate for a generating subspace containing the identity. -/
private theorem orbit_length_bound [Infinite F] (hn : 0 < n)
    {S : Submodule F (Mat F n)} {ℓ : ℕ} (hs : SubspaceLength.HasLength S ℓ) :
    2 * (ℓ - 1)^2 ≤ 9 * n^2 := by
  by_contra! h
  let M := ℓ - 1
  have hlarge : 9 * n^2 ≤ 2 * M^2 := h.le
  have hM : 21 * n ≤ 10 * M := by
    by_contra! he
    nlinarith only [hlarge, Nat.mul_self_lt_mul_self he, Nat.zero_le (n^2)]
  obtain ⟨_, _, _, _, _, _, _, _, _, _, d⟩ :=
    SubspaceLength.Linear.iter_data hn hM hs (by unfold M at *; omega)
  apply d.false_of_late_bound
  intro v A ha hc
  exact ⟨_, d.orbit_limit ha hc (d.orbit_impossible hc hlarge)⟩

/-- For each precision i, orders N ≥ ib absorb the one-letter error. -/
private theorem orbit_pair_slope [Infinite F] {a b : ℕ} (ha : 9 * b^2 ≤ 2 * a^2) :
    PairSlope F a b := by
  intro i _
  refine ⟨i * b, ?_⟩
  intro N _ hN P Q hg
  let S : Set (Mat F N) := {P, Q}
  have hl : SubspaceLength.HasLength (Submodule.span F (insert 1 S)) (length S) := by
    refine ⟨Submodule.subset_span (Set.mem_insert _ _), ?_, ?_⟩
    · rw [SubspaceLength.span_insert_one_pow_eq_words]
      exact at_length hg
    intro j hj
    rw [SubspaceLength.span_insert_one_pow_eq_words]
    exact fun he => hj.not_ge (length_le he)
  have hq := orbit_length_bound (NeZero.pos N) hl
  have hr : b * (length S - 1) ≤ a * N := by
    by_contra! he
    nlinarith only [Nat.mul_self_lt_mul_self he,
      Nat.mul_le_mul_right (N^2) ha, Nat.mul_le_mul_left (b^2) hq]
  rw [Nat.mul_sub] at hr
  have hl' : b * length S ≤ a * N + b := by omega
  change b * i * length S ≤ (a * i + 1) * N
  nlinarith only [Nat.mul_le_mul_left i hl', hN]

variable [NeZero n] {S : Set (Mat F n)}

/-- A rational majorant gives a bound with the shift already included. -/
private theorem rational_bound (hg : Algebra.adjoin F S = ⊤) {a b : ℕ}
    (ha : 9 * b^2 ≤ 2 * a^2) (hb : 0 < b) :
    b * (length S + 2) ≤ a * n := by
  have hab : 2 * b ≤ a := by
    by_contra! he
    nlinarith only [ha, Nat.mul_self_lt_mul_self he, Nat.zero_le (b^2)]
  have hn := NeZero.pos n
  by_cases he : words S (2 * n - 2) = ⊤
  · calc
      _ ≤ b * (2 * n) := Nat.mul_le_mul_left _ (by have := length_le he; omega)
      _ = 2 * b * n := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ hab
  let f := algebraMap F (AlgebraicClosure F)
  have hg' := lift_generates f hg
  have hf : words (liftSet f S) (2 * n - 2) ≠ ⊤ := fun h => he ((spans_iff_lift f).mpr h)
  obtain ⟨d, hd, hhalf, hD⟩ := maximum_degree hg' hf
  have hw := (orbit_pair_slope ha).degree hb hg' hD (show 1 * (d + 1) < n by omega)
  have hl := length_le ((spans_iff_lift f).mpr hw)
  have hc := (Nat.le_div_iff_mul_le hb).mp hl
  rw [Nat.mul_comm (length S), Nat.mul_sub] at hc
  rw [Nat.mul_add]
  have := Nat.mul_le_mul_left a (show 2 ≤ n by omega)
  omega

/-- If the squared estimate failed, the integer gap would provide a
rational majorant strictly below (length S + 2) / n. -/
theorem length_sq_le (hg : Algebra.adjoin F S = ⊤) :
    2 * (length S + 2)^2 ≤ 9 * n^2 := by
  by_contra! h
  let y := 18 * n + 9
  have hab : 9 * (n * y + 1)^2 ≤ 2 * ((length S + 2) * y)^2 := by
    have h₀ : 18 * n * y + 9 ≤ y^2 := by unfold y; nlinarith
    nlinarith only [h₀, Nat.mul_le_mul_right (y^2) (Nat.succ_le_of_lt h)]
  have ht := rational_bound hg hab (Nat.succ_pos _)
  have he : (n * y + 1) * (length S + 2) = (length S + 2) * y * n + (length S + 2) := by ring
  omega

/-- At slope 1061/500 a failure requires n ≥ 33. Up to order 43
it also requires n to equal twice the maximum degree. -/
theorem length_le_small (hg : Algebra.adjoin F S = ⊤)
    (hn : n ≤ 33 ∨ (n ≤ 43 ∧ Odd n)) : length S ≤ 2 * n - 2 := by
  let f := algebraMap F (AlgebraicClosure F)
  have hg' := lift_generates f hg
  apply length_le
  apply (spans_iff_lift f).mpr
  by_contra hf
  obtain ⟨d, hd, hhalf, hD⟩ := maximum_degree hg' hf
  have h : PairSlope (AlgebraicClosure F) 1061 500 := orbit_pair_slope (by decide)
  have hw := h.weighted_degree (by decide) (by omega : 0 < d) hg' hD hf
  have h₄ : 4 ≤ (2 * n - 2) / d := (Nat.le_div_iff_mul_le (by omega : 0 < d)).mpr (by omega)
  have he : n = 2 * (d + 1) := by
    by_contra hne
    have hw' := h.degree (by decide) hg' hD (show 2 * (d + 1) < n by omega)
    exact hf (top_unique (hw'.ge.trans (words_mono (by omega))))
  rcases hn with hn | ⟨hn, k, hk⟩ <;> omega

end MatrixLength
