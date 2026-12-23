module

public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import MatrixLength.Linear.Words

@[expose] public section

namespace SubspaceLength.Linear

/-- The first index where the jump does not exceed the index. -/
structure Narrow (X : ℕ → ℕ) (q : ℕ) : Prop where
  zero : X 0 = 1
  mono : Monotone X
  pos : 0 < q
  before : ∀ j, 0 < j → j < q → X (j-1) + (j+1) ≤ X j
  stop : X q ≤ X (q-1) + q

variable {X Y : ℕ → ℕ} {n ℓ q p g a k : ℕ}

theorem exists_narrow (h0 : X 0 = 1) (hm : Monotone X) (b : ℕ)
    (hb : ∀ j, X j ≤ b) : ∃ q, Narrow X q := by
  have hex : ∃ j, 0 < j ∧ X j ≤ X (j-1) + j :=
    ⟨b+1, by omega, by have := hb (b+1); omega⟩
  obtain ⟨hp, hs⟩ := Nat.find_spec hex
  refine ⟨Nat.find hex, h0, hm, hp, ?_, hs⟩
  intro j hj hjq
  have := Nat.find_min hex hjq
  omega

/-- Triangular growth up to, but excluding, the first narrow jump. -/
theorem Narrow.triangle (h : Narrow X q) (hk : k ≤ q) :
    k*(k+1) ≤ 2*X (k-1) := by
  induction k with
  | zero => simp
  | succ k ih =>
    cases k with
    | zero => simp [h.zero]
    | succ k =>
      have hprev := ih (by omega)
      have hstep := h.before (k+1) (by omega) (by omega)
      simp only [Nat.add_sub_cancel] at hprev hstep ⊢
      nlinarith

/-- A uniform lower bound on jumps along a consecutive stretch. -/
theorem interval_growth (hk : q ≤ k)
    (hw : ∀ j, q ≤ j → j ≤ k → X (j-1) + a ≤ X j) :
    X (q-1) + (k-q+1)*a ≤ X k := by
  induction k, hk using Nat.le_induction with
  | base => simpa using hw q le_rfl le_rfl
  | succ k hk ih =>
    have h₁ := ih (fun j h₁ h₂ => hw j h₁ (by omega))
    have h₂ := hw (k+1) (by omega) le_rfl
    rw [Nat.add_sub_cancel] at h₂
    rw [show k+1-q+1 = k-q+1+1 by omega, Nat.add_mul, Nat.one_mul]
    omega

end SubspaceLength.Linear

namespace SubspaceLength.Linear

variable {X Y : ℕ → ℕ} {n ℓ q p g k r i m : ℕ} {h : ℕ → ℕ}

/-- Existence of a last equality in a sequence that cannot grow strictly. -/
theorem last_flat {d : ℕ → ℕ} (hpos : 0 < d 0) (hmono : Monotone d)
    (hbound : d k ≤ r) (hsmall : r ≤ k) :
    ∃ i, i < k ∧ d i = d (i+1) ∧ k+d i ≤ i+1+r := by
  have hex : ∃ t, t < k ∧ d t = d (t+1) := by
    by_contra! h
    have hd (s : ℕ) (hs : s ≤ k) : s < d s := by
      induction s with
      | zero => exact hpos
      | succ s ih =>
        have := h s hs
        have : d s ≤ d (s+1) := hmono (Nat.le_succ s)
        have := ih (by omega)
        omega
    have := hd k le_rfl
    omega
  obtain ⟨t, ht, he⟩ := hex
  let P := fun t => t < k ∧ d t = d (t+1)
  let i := Nat.findGreatest P k
  have hspec : P i := Nat.findGreatest_spec ht.le (show P t from ⟨ht, he⟩)
  obtain ⟨hi, hei⟩ := hspec
  refine ⟨i, hi, hei, ?_⟩
  have hd (s : ℕ) (hs : i+1 ≤ s) (hs' : s ≤ k) : s+d i ≤ i+1+d s := by
    induction s, hs using Nat.le_induction with
    | base => omega
    | succ s hs ih =>
      have hn : ¬ P s := Nat.findGreatest_is_greatest (show i < s by omega) (by omega)
      have hne : d s ≠ d (s+1) := fun he => hn ⟨by omega, he⟩
      have : d s ≤ d (s+1) := hmono (Nat.le_succ s)
      have := ih (by omega)
      omega
  have := hd k hi le_rfl
  omega

end SubspaceLength.Linear

namespace SubspaceLength.Linear

open Matrix Module
open scoped Pointwise

variable {K : Type*} [Field K] {n ℓ i j : ℕ}
  {S : Submodule K (Mat K n)} {J : Mat K n}

noncomputable def wordDim (S : Submodule K (Mat K n)) (j : ℕ) :=
  finrank K ↥(S^j)

theorem word_narrow (hn : 0 < n) (hs : (1 : Mat K n) ∈ S) :
    ∃ g, Narrow (wordDim S) g := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  apply exists_narrow _ _ (finrank K (Mat K n))
  · exact fun j => Submodule.finrank_le _
  · unfold wordDim
    rw [pow_zero, Submodule.one_eq_span, finrank_span_singleton (one_ne_zero (α := Mat K n))]
  · exact fun _ _ hij => Submodule.finrank_mono (word_mono hs hij)

end SubspaceLength.Linear

namespace SubspaceLength.Linear

open Module
open scoped Pointwise

variable {K : Type*} [Field K] {n ℓ g i s : ℕ}
  {S U : Submodule K (Mat K n)} {X : ℕ → Submodule K (Mat K n)}

noncomputable def minCutCost (S Y U : Submodule K (Mat K n)) : ℕ :=
  finrank K ↥(U * S ⊔ Y) - finrank K U

/-- The minimum over all subspaces U of the upper layer X s. -/
noncomputable def minCutRank (S : Submodule K (Mat K n))
    (X : ℕ → Submodule K (Mat K n)) (i s : ℕ) : ℕ :=
  sInf (minCutCost S (X i) '' Set.Iic (X s))

theorem minCutRank_attained (S : Submodule K (Mat K n))
    (X : ℕ → Submodule K (Mat K n)) (i s : ℕ) :
    ∃ U ≤ X s, minCutCost S (X i) U = minCutRank S X i s := by
  have h : (Set.Iic (X s)).Nonempty := ⟨X s, Set.mem_Iic.mpr le_rfl⟩
  exact Nat.sInf_mem (h.image (minCutCost S (X i)))

theorem minCutRank_le (S : Submodule K (Mat K n)) (X : ℕ → Submodule K (Mat K n))
    (i : ℕ) (hU : U ≤ X s) :
    minCutRank S X i s ≤ minCutCost S (X i) U := by
  unfold minCutRank
  exact Nat.sInf_le ⟨U, hU, rfl⟩

theorem minCutRank_rows (S : Submodule K (Mat K n)) (hm : Monotone X) (s : ℕ) :
    Monotone (fun i => minCutRank S X i s) := by
  intro i j hij
  obtain ⟨U, hU, hmin⟩ := minCutRank_attained S X j s
  refine (minCutRank_le S X i hU).trans (le_trans ?_ hmin.le)
  exact Nat.sub_le_sub_right
    (Submodule.finrank_mono (sup_le_sup (le_refl (U * S)) (hm hij))) _

theorem minCutRank_cols (S : Submodule K (Mat K n)) (hm : Monotone X) (i : ℕ) :
    Antitone (minCutRank S X i) := by
  intro s t hst
  obtain ⟨U, hU, hmin⟩ := minCutRank_attained S X i s
  exact (minCutRank_le S X i (hU.trans (hm hst))).trans hmin.le

private theorem cut_le_prod (hs : (1 : Mat K n) ∈ S) (U : Submodule K (Mat K n)) :
    U ≤ U * S := by
  intro A hA
  simpa only [mul_one] using Submodule.mul_mem_mul hA hs

private theorem stable_right_pow (hU : U * S ≤ U) (k : ℕ) : U * S ^ k ≤ U := by
  induction k with
  | zero => rw [pow_zero, mul_one]
  | succ k ih =>
    rw [pow_succ, ← mul_assoc]
    exact Submodule.mul_le.mpr fun _ hA _ hB => hU (Submodule.mul_mem_mul (ih hA) hB)

/-- Zero is equivalent to containment of the whole right ideal generated
    by the lower layer. This works without a choice of a witness matrix. -/
theorem minCutRank_zero_iff (hs : Generates S) :
    minCutRank S X i s = 0 ↔ X i * ⊤ ≤ X s := by
  constructor
  · intro h
    obtain ⟨U, hU, hmin⟩ := minCutRank_attained S X i s
    unfold minCutCost at hmin
    have hle : U ≤ U * S ⊔ X i := (cut_le_prod hs.1 U).trans le_sup_left
    have he : U * S ⊔ X i ≤ U := (Submodule.eq_of_le_of_finrank_le hle (by omega)).ge
    have hstable : U * S ≤ U := le_sup_left.trans he
    have hstart : X i ≤ U := le_sup_right.trans he
    obtain ⟨k, hk⟩ := hs.2
    have htop := stable_right_pow hstable k
    rw [hk] at htop
    exact Submodule.mul_le.mpr fun _ hA _ hB =>
      hU (htop (Submodule.mul_mem_mul (hstart hA) hB))
  · intro h
    have hstable : (X i * ⊤) * S ≤ X i * ⊤ := by
      rw [mul_assoc]
      exact Submodule.mul_le.mpr fun _ hA _ _ => Submodule.mul_mem_mul hA Submodule.mem_top
    have hstart : X i ≤ X i * ⊤ := cut_le_prod Submodule.mem_top (X i)
    have hdim := Submodule.finrank_mono (sup_le hstable hstart)
    have hle := minCutRank_le S X i h
    unfold minCutCost at hle
    omega

theorem minCutRank_pos (hs : Generates S) (h : ¬ X 0 * ⊤ ≤ X s) :
    0 < minCutRank S X 0 s :=
  Nat.pos_of_ne_zero (fun hz => h ((minCutRank_zero_iff hs).mp hz))

theorem minCutRank_diag (hm : Monotone X) (hr : ∀ j, X j * S ≤ X (j+1))
    {k : ℕ} (hk : 0 < k) :
    finrank K (X (k-1)) + minCutRank S X k k ≤ finrank K (X k) := by
  have hprev := hm (Nat.sub_le k 1)
  have hdim := Submodule.finrank_mono hprev
  have hle := minCutRank_le S X k hprev
  have hstep := hr (k-1)
  rw [Nat.sub_add_cancel hk] at hstep
  unfold minCutCost at hle
  rw [sup_eq_right.mpr hstep] at hle
  omega

theorem minCutRank_jump (hm : Monotone X) (hr : ∀ j, X j * S ≤ X (j+1))
    (his : i ≤ s) :
    finrank K (X s) + minCutRank S X i s ≤ finrank K (X (s+1)) := by
  have hdim : finrank K (X s) ≤ finrank K (X (s+1)) :=
    Submodule.finrank_mono (hm (Nat.le_succ s))
  have hsup := Submodule.finrank_mono (sup_le (hr s) (hm (his.trans (Nat.le_succ s))))
  have hle := minCutRank_le S X i (le_refl (X s))
  unfold minCutCost at hle
  omega

/-- For nested lower layers, intersection and sum of the two test
    spaces do not increase their total dimension difference. -/
theorem minCutCost_submodular (hs : (1 : Mat K n) ∈ S)
    {P P' : Submodule K (Mat K n)} (hp : P ≤ P')
    (U V : Submodule K (Mat K n)) :
    minCutCost S P (U ⊓ V) + minCutCost S P' (U ⊔ V) ≤
      minCutCost S P' U + minCutCost S P V := by
  have hi : (U ⊓ V) * S ⊔ P ≤ (U * S ⊔ P') ⊓ (V * S ⊔ P) := by
    have hm : (U ⊓ V) * S ≤ U * S ⊓ V * S :=
      Submodule.mul_le.mpr fun _ hA _ hB =>
        ⟨Submodule.mul_mem_mul hA.1 hB, Submodule.mul_mem_mul hA.2 hB⟩
    exact le_inf (sup_le_sup (hm.trans inf_le_left) hp)
      (sup_le_sup (hm.trans inf_le_right) le_rfl)
  have hu : (U ⊔ V) * S ⊔ P' ≤ (U * S ⊔ P') ⊔ (V * S ⊔ P) := by
    rw [Submodule.sup_mul]
    exact sup_le (sup_le_sup le_sup_left le_sup_left) (le_sup_of_le_left le_sup_right)
  have hg (A B : Submodule K (Mat K n)) : finrank K A ≤ finrank K ↥(A * S ⊔ B) :=
    Submodule.finrank_mono ((cut_le_prod hs A).trans le_sup_left)
  have h₁ := hg (U ⊓ V) P
  have h₂ := hg (U ⊔ V) P'
  have h₃ := Submodule.finrank_mono hi
  have h₄ := Submodule.finrank_mono hu
  have h₅ := Submodule.finrank_sup_add_finrank_inf_eq U V
  have h₆ := Submodule.finrank_sup_add_finrank_inf_eq (U * S ⊔ P') (V * S ⊔ P)
  unfold minCutCost
  omega

/-- Submodularity of the minimum cut rank on an ordered rectangle. -/
theorem minCutRank_submodular (hs : (1 : Mat K n) ∈ S) (hm : Monotone X)
    {j t : ℕ} (hij : i ≤ j) (hst : s ≤ t) :
    minCutRank S X i s + minCutRank S X j t ≤ minCutRank S X j s + minCutRank S X i t := by
  obtain ⟨U, hU, hu⟩ := minCutRank_attained S X j s
  obtain ⟨V, hV, hv⟩ := minCutRank_attained S X i t
  have h₁ : U ⊓ V ≤ X s := inf_le_left.trans hU
  have h₂ : U ⊔ V ≤ X t := sup_le (hU.trans (hm hst)) hV
  rw [← hu, ← hv]
  exact (Nat.add_le_add (minCutRank_le S X i h₁) (minCutRank_le S X j h₂)).trans
    (minCutCost_submodular hs (hm hij) U V)

/-- Equality in the lower index persists when the upper layer grows. -/
theorem minCutRank_eq_rows (hs : (1 : Mat K n) ∈ S) (hm : Monotone X)
    {j t : ℕ} (hij : i ≤ j) (hst : s ≤ t)
    (he : minCutRank S X i s = minCutRank S X j s) :
    minCutRank S X i t = minCutRank S X j t := by
  have h₁ := minCutRank_submodular hs hm hij hst
  have h₂ : minCutRank S X i t ≤ minCutRank S X j t := minCutRank_rows S hm t hij
  omega

/-- Equality in the upper index persists when the lower layer shrinks. -/
theorem minCutRank_eq_cols (hs : (1 : Mat K n) ∈ S) (hm : Monotone X)
    {j t : ℕ} (hij : i ≤ j) (hst : s ≤ t)
    (he : minCutRank S X j s = minCutRank S X j t) :
    minCutRank S X i s = minCutRank S X i t := by
  have h₁ := minCutRank_submodular hs hm hij hst
  have h₂ := minCutRank_cols S hm i hst
  omega

end SubspaceLength.Linear

namespace SubspaceLength.Linear
open Module
open scoped Pointwise

variable {K : Type*} [Field K] {n : ℕ} {S : Submodule K (Mat K n)}

/-- Evaluate the minimum between two word spaces. -/
noncomputable def wordCut (S : Submodule K (Mat K n)) : ℕ → ℕ → ℕ :=
  minCutRank S (fun i => S^i)

end SubspaceLength.Linear
