module

public import Mathlib.Algebra.Algebra.Subalgebra.Lattice
public import Mathlib.LinearAlgebra.Basis.VectorSpace
public import Mathlib.LinearAlgebra.Matrix.Trace

@[expose] public section

namespace SubspaceLength
open Matrix
open scoped Pointwise

variable {K : Type*} [Field K] {n : ℕ}

abbrev Mat (K : Type*) (n : ℕ) := Matrix (Fin n) (Fin n) K

def Generates (S : Submodule K (Mat K n)) : Prop :=
  (1 : Mat K n) ∈ S ∧ ∃ k : ℕ, S ^ k = ⊤

/-- Exact length for a unital generating subspace. -/
def HasLength (S : Submodule K (Mat K n)) (k : ℕ) : Prop :=
  (1 : Mat K n) ∈ S ∧ S ^ k = ⊤ ∧ ∀ j : ℕ, j < k → S ^ j ≠ ⊤

theorem word_mono {S : Submodule K (Mat K n)} (h1 : (1 : Mat K n) ∈ S)
    {a b : ℕ} (hab : a ≤ b) : S ^ a ≤ S ^ b := by
  induction hab with
  | refl => exact le_rfl
  | step h ih =>
    rw [pow_succ]
    intro X hX
    simpa using Submodule.mul_mem_mul (ih hX) h1

end SubspaceLength

namespace SubspaceLength

open scoped Pointwise

variable {K : Type*} [Field K] {n : ℕ}

/-- Padding words with the identity works in every monoid. -/
theorem mem_insert_one_pow_iff {A : Type*} [Monoid A] {S : Set A} {x : A} (k : ℕ) :
    x ∈ (insert 1 S) ^ k ↔
      ∃ w : List A, (∀ a ∈ w, a ∈ S) ∧ w.length ≤ k ∧ w.prod = x := by
  induction k generalizing x with
  | zero =>
    rw [pow_zero, Set.mem_one]
    constructor
    · rintro rfl
      exact ⟨[], by simp, le_rfl, rfl⟩
    · rintro ⟨w, _, hw, rfl⟩
      have h : w = [] := List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero hw)
      rw [h, List.prod_nil]
  | succ k ih =>
    rw [pow_succ', Set.mem_mul]
    constructor
    · rintro ⟨a, ha, b, hb, rfl⟩
      obtain ⟨w, hw, hlen, rfl⟩ := ih.mp hb
      rcases Set.mem_insert_iff.mp ha with rfl | ha
      · exact ⟨w, hw, Nat.le_succ_of_le hlen, (one_mul _).symm⟩
      · refine ⟨a :: w, ?_, Nat.succ_le_succ hlen, List.prod_cons⟩
        intro c hc
        rcases List.mem_cons.mp hc with rfl | hc
        · exact ha
        · exact hw c hc
    · rintro ⟨w, hw, hlen, rfl⟩
      cases w with
      | nil =>
        have h1 : (1 : A) ∈ insert 1 S := Set.mem_insert _ _
        exact ⟨1, h1, 1, Set.one_mem_pow h1, one_mul _⟩
      | cons a w =>
        refine ⟨a, Set.mem_insert_iff.mpr (.inr (hw a (by simp))), w.prod, ih.mpr ?_, rfl⟩
        exact ⟨w, fun b hb => hw b (List.mem_cons_of_mem _ hb), Nat.le_of_succ_le_succ hlen, rfl⟩

theorem span_insert_one_pow_eq_words (S : Set (Mat K n)) (k : ℕ) :
    (Submodule.span K (insert 1 S)) ^ k =
      Submodule.span K {A | ∃ w : List (Mat K n),
        (∀ a ∈ w, a ∈ S) ∧ w.length ≤ k ∧ w.prod = A} := by
  rw [Submodule.span_pow]
  congr 1
  exact Set.ext fun _ => mem_insert_one_pow_iff k

theorem mem_adjoin_iff_mem_pow (S : Set (Mat K n)) (X : Mat K n) :
    X ∈ Algebra.adjoin K S ↔ ∃ k : ℕ, X ∈ (Submodule.span K (insert 1 S)) ^ k := by
  let V := Submodule.span K (insert 1 S)
  have h1 : (1 : Mat K n) ∈ V := Submodule.subset_span (Set.mem_insert _ _)
  constructor
  · intro hX
    refine Algebra.adjoin_induction (p := fun A _ => ∃ k : ℕ, A ∈ V ^ k)
      ?_ ?_ ?_ ?_ hX
    · intro A hA
      refine ⟨1, ?_⟩
      rw [pow_one]
      exact Submodule.subset_span (Set.mem_insert_iff.mpr (.inr hA))
    · intro a
      exact ⟨0, by rw [pow_zero]; exact Submodule.algebraMap_mem a⟩
    · rintro A B _ _ ⟨a, ha⟩ ⟨b, hb⟩
      exact ⟨a+b, Submodule.add_mem _ (word_mono h1 (Nat.le_add_right a b) ha)
        (word_mono h1 (Nat.le_add_left b a) hb)⟩
    · rintro A B _ _ ⟨a, ha⟩ ⟨b, hb⟩
      exact ⟨a+b, by rw [pow_add]; exact Submodule.mul_mem_mul ha hb⟩
  · rintro ⟨k, hk⟩
    have hle : V ^ k ≤ Subalgebra.toSubmodule (Algebra.adjoin K S) := by
      rw [show V = Submodule.span K (insert 1 S) from rfl, span_insert_one_pow_eq_words]
      apply Submodule.span_le.mpr
      rintro _ ⟨w, hw, hlen, rfl⟩
      clear hlen
      change w.prod ∈ Algebra.adjoin K S
      induction w with
      | nil => exact (Algebra.adjoin K S).one_mem
      | cons a w ih =>
        rw [List.prod_cons]
        exact (Algebra.adjoin K S).mul_mem (Algebra.subset_adjoin (hw a (by simp)))
          (ih fun b hb => hw b (List.mem_cons_of_mem _ hb))
    exact hle hk

/-- A single length suffices for all matrix units because the index set is finite. -/
theorem generates_span_insert_one_iff_adjoin_eq_top (S : Set (Mat K n)) :
    Generates (Submodule.span K (insert 1 S)) ↔ Algebra.adjoin K S = ⊤ := by
  let V := Submodule.span K (insert 1 S)
  have h1 : (1 : Mat K n) ∈ V := Submodule.subset_span (Set.mem_insert _ _)
  constructor
  · rintro ⟨_, k, hk⟩
    apply top_unique
    intro X _
    exact (mem_adjoin_iff_mem_pow S X).mpr ⟨k, by rw [hk]; exact Submodule.mem_top⟩
  · intro h
    have hu (p : Fin n × Fin n) : ∃ k : ℕ, Matrix.single p.1 p.2 (1 : K) ∈ V ^ k := by
      apply (mem_adjoin_iff_mem_pow S _).mp
      rw [h]
      trivial
    let d (p : Fin n × Fin n) := Classical.choose (hu p)
    let m := Finset.univ.sup d
    refine ⟨h1, m, top_unique ?_⟩
    intro X _
    rw [Matrix.matrix_eq_sum_single X]
    refine Submodule.sum_mem _ fun i _ => Submodule.sum_mem _ fun j _ => ?_
    have hle : d (i,j) ≤ m := Finset.le_sup (Finset.mem_univ _)
    have hunit : Matrix.single i j (1 : K) ∈ V ^ m :=
      word_mono h1 hle (Classical.choose_spec (hu (i,j)))
    simpa [Matrix.smul_single] using (V ^ m).smul_mem (X i j) hunit

end SubspaceLength
