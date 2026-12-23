module

public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.LinearAlgebra.Matrix.Basis
public import Mathlib.LinearAlgebra.Matrix.FiniteDimensional

/-! # Words in a set of matrices and their minimum spanning length -/

@[expose] public section

noncomputable section
namespace MatrixLength

/-- Square matrices of order n over F. -/
abbrev Mat (F : Type*) (n : ℕ) := Matrix (Fin n) (Fin n) F

variable {F : Type*} [Field F] {n : ℕ}

/-- Span of products of at most k letters from S, including the empty product. -/
def words (S : Set (Mat F n)) (k : ℕ) : Submodule F (Mat F n) :=
  Submodule.span F {M | ∃ w : List (Mat F n), (∀ X ∈ w, X ∈ S) ∧ w.length ≤ k ∧ w.prod = M}

/-- Minimum spanning length. Defined as zero off generating sets. -/
def length (S : Set (Mat F n)) : ℕ := sInf {k | words S k = ⊤}

end MatrixLength
