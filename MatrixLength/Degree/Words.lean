module

public import MatrixLength.Basic

@[expose] public section

noncomputable section
namespace MatrixLength
open Matrix Module

variable {F : Type*} [Field F] {n : ℕ} {S : Set (Mat F n)} {k l : ℕ} {A B : Mat F n}

theorem prod_mem (w : List (Mat F n)) (hw : ∀ X ∈ w, X ∈ S) (hk : w.length ≤ k) :
    w.prod ∈ words S k :=
  Submodule.subset_span ⟨w, hw, hk, rfl⟩

theorem one_mem : (1 : Mat F n) ∈ words S k :=
  prod_mem [] (by simp) (Nat.zero_le _)

theorem letter_mem (h : A ∈ S) : A ∈ words S 1 := by
  simpa using prod_mem [A] (S := S) (by simpa) (le_refl _)

theorem words_mono (h : k ≤ l) : words S k ≤ words S l := by
  apply Submodule.span_le.mpr
  rintro _ ⟨w, hw, hk, rfl⟩
  exact prod_mem w hw (hk.trans h)

theorem mul_mem (ha : A ∈ words S k) (hb : B ∈ words S l) :
    A * B ∈ words S (k + l) := by
  induction ha using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨u, hu, hku, rfl⟩ := hx
    induction hb using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨v, hv, hlv, rfl⟩ := hy
      rw [← List.prod_append]
      apply prod_mem
      · intro X hX
        exact (List.mem_append.mp hX).elim (hu X) (hv X)
      · rw [List.length_append]
        exact Nat.add_le_add hku hlv
    | zero => simp
    | add x y _ _ hx hy => rw [mul_add]; exact Submodule.add_mem _ hx hy
    | smul a x _ hx => rw [mul_smul_comm]; exact Submodule.smul_mem _ _ hx
  | zero => simp
  | add x y _ _ hx hy => rw [add_mul]; exact Submodule.add_mem _ hx hy
  | smul a x _ hx => rw [smul_mul_assoc]; exact Submodule.smul_mem _ _ hx

theorem words_le_adjoin : words S k ≤ (Algebra.adjoin F S).toSubmodule := by
  apply Submodule.span_le.mpr
  rintro _ ⟨w, hw, _, rfl⟩
  exact (Algebra.adjoin F S).list_prod_mem fun X hX => Algebra.subset_adjoin (hw X hX)

theorem generates_of_top (h : words S k = ⊤) : Algebra.adjoin F S = ⊤ := by
  apply top_unique
  intro X _
  exact words_le_adjoin (S := S) (k := k) (show X ∈ words S k by rw [h]; trivial)

theorem stable (h : words S (k+1) ≤ words S k) :
    (Algebra.adjoin F S).toSubmodule ≤ words S k := by
  rw [Algebra.adjoin_eq_span]
  apply Submodule.span_le.mpr
  intro X hX
  change X ∈ Submonoid.closure S at hX
  induction hX using Submonoid.closure_induction_left with
  | one => exact one_mem
  | mul_left x hx y _ ih =>
    apply h
    rw [Nat.add_comm]
    exact mul_mem (letter_mem hx) ih

theorem strict_growth (hg : Algebra.adjoin F S = ⊤) (h : words S k ≠ ⊤) :
    words S k < words S (k+1) := by
  refine lt_of_le_not_ge (words_mono (Nat.le_succ _)) fun hh => h (top_unique ?_)
  have he := stable hh
  rw [hg] at he
  exact he

theorem finrank_words_ge [NeZero n] (hg : Algebra.adjoin F S = ⊤)
    (h : words S k ≠ ⊤) : k + 1 ≤ finrank F (words S k) := by
  induction k with
  | zero =>
    apply Module.finrank_pos_iff_exists_ne_zero.mpr
    exact ⟨⟨1, one_mem⟩, fun e => one_ne_zero (congrArg Subtype.val e)⟩
  | succ k ih =>
    have hk : words S k ≠ ⊤ := fun e => h (top_unique (e ▸ words_mono (S := S) (Nat.le_succ k)))
    exact Nat.succ_le_of_lt ((ih hk).trans_lt (Submodule.finrank_lt_finrank_of_lt (strict_growth hg hk)))

theorem dim_mat : finrank F (Mat F n) = n * n := by
  simp [Mat, Module.finrank_matrix]

theorem quadratic_bound [NeZero n] (hg : Algebra.adjoin F S = ⊤) :
    words S (n * n - 1) = ⊤ := by
  by_contra h
  have h₁ := finrank_words_ge hg h
  have h₂ := Submodule.finrank_lt_finrank_of_lt (lt_top_iff_ne_top.mpr h)
  rw [finrank_top, dim_mat] at h₂
  omega

theorem length_le (h : words S k = ⊤) : length S ≤ k :=
  Nat.sInf_le (s := {i | words S i = ⊤}) h

theorem at_length [NeZero n] (hg : Algebra.adjoin F S = ⊤) :
    words S (length S) = ⊤ :=
  Nat.sInf_mem (s := {i | words S i = ⊤}) ⟨_, quadratic_bound hg⟩

end MatrixLength

end
