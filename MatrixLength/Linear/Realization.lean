module

public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import MatrixLength.Linear.Separation

@[expose] public section

namespace SubspaceLength.Linear

open Matrix

structure Realization (K ι : Type*) (J : Type) [Field K] where
  first : J
  last : J
  distinct : first ≠ last
  coeff : J → J → ι →₀ K
  level : J → ℕ
  triangular : ∀ i j, coeff i j ≠ 0 → level j < level i

namespace Realization

variable {K ι m : Type*} [Field K] {J : Type} {f : List ι →₀ K}

noncomputable def matrix (C : Realization K ι J) (A : ι → Matrix m m K) :
    Matrix (J × m) (J × m) K :=
  Matrix.of fun x y => Finsupp.linearCombination K A (C.coeff x.1 y.1) x.2 y.2

variable [Fintype J] [DecidableEq J]

def height (C : Realization K ι J) : ℕ := Finset.univ.sup C.level + 1

/-- The equations for the residual polynomial at every state. -/
def Realizes (C : Realization K ι J) (f : List ι →₀ K) : Prop :=
  ∃ P : J → FreeAlgebra K ι, P C.first = wordPolynomial f ∧
    ∀ i, P i = (if i = C.last then 1 else 0) +
      ∑ j, Finsupp.linearCombination K (FreeAlgebra.ι K) (C.coeff i j) * P j

variable [Fintype m] [DecidableEq m]

theorem nilpotent (C : Realization K ι J) (A : ι → Matrix m m K) :
    C.matrix A ^ C.height = 0 := by
  have hz (r : ℕ) (x y : J × m) (hx : C.level x.1 < r) :
      (C.matrix A ^ r) x y = 0 := by
    induction r generalizing x with
    | zero => omega
    | succ r ih =>
      rw [pow_succ', Matrix.mul_apply]
      apply Finset.sum_eq_zero
      intro z _
      by_cases h : C.coeff x.1 z.1 = 0
      · have he : C.matrix A x z = 0 := by simp [matrix, h]
        rw [he, zero_mul]
      · have ht := C.triangular _ _ h
        rw [ih z (by omega), mul_zero]
  exact Matrix.ext fun x y =>
    hz _ x y (Nat.lt_succ_of_le (Finset.le_sup (f := C.level) (Finset.mem_univ x.1)))

theorem det_unit (C : Realization K ι J) (A : ι → Matrix m m K) :
    IsUnit (1 - C.matrix A).det := by
  have h : IsNilpotent (C.matrix A) := ⟨C.height, C.nilpotent A⟩
  exact (Matrix.isUnit_iff_isUnit_det _).mp h.isUnit_one_sub

private theorem lift_combination (A : ι → Matrix m m K) (c : ι →₀ K) :
    FreeAlgebra.lift K A (Finsupp.linearCombination K (FreeAlgebra.ι K) c) =
      Finsupp.linearCombination K A c := by
  rw [Finsupp.linearCombination_apply, Finsupp.linearCombination_apply,
    Finsupp.sum, Finsupp.sum, map_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [map_smul, FreeAlgebra.lift_ι_apply]

/-- The same state space evaluates the polynomial at all matrix sizes. -/
theorem Realizes.eval {C : Realization K ι J} (h : C.Realizes f)
    (A : ι → Matrix m m K) :
    ((1 - C.matrix A)⁻¹).submatrix (Prod.mk C.first) (Prod.mk C.last) =
      Finsupp.linearCombination K (fun w : List ι => (w.map A).prod) f := by
  obtain ⟨P, hP, he⟩ := h
  let Y := fun i => FreeAlgebra.lift K A (P i)
  have hy (i : J) : Y i = (if i = C.last then 1 else 0) +
      ∑ j, Finsupp.linearCombination K A (C.coeff i j) * Y j := by
    unfold Y
    rw [he i, map_add, map_sum, apply_ite (FreeAlgebra.lift K A), map_one, map_zero]
    simp only [map_mul, lift_combination]
  let Z : Matrix (J × m) m K := Matrix.of fun x y => Y x.1 x.2 y
  let E : Matrix (J × m) m K := Matrix.of fun x y => if x.1 = C.last then (1 : Matrix m m K) x.2 y else 0
  have hz : (1 - C.matrix A) * Z = E := by
    rw [Matrix.sub_mul, Matrix.one_mul, sub_eq_iff_eq_add]
    ext ⟨i,x⟩ y
    change Y i x y = _
    rw [hy i, Matrix.add_apply, Matrix.add_apply, Matrix.sum_apply, Matrix.mul_apply,
      Fintype.sum_prod_type]
    simp only [E, Z, Matrix.of_apply, Matrix.mul_apply, matrix]
    by_cases hi : i = C.last <;> simp [hi]
  have hsol := congrArg (fun T => (1 - C.matrix A)⁻¹ * T) hz
  change (1 - C.matrix A)⁻¹ * ((1 - C.matrix A) * Z) = (1 - C.matrix A)⁻¹ * E at hsol
  rw [Matrix.nonsing_inv_mul_cancel_left _ _ (C.det_unit A)] at hsol
  rw [← lift_wordPolynomial, ← hP]
  ext x y
  change (1 - C.matrix A)⁻¹ (C.first, x) (C.last, y) = Z (C.first, x) y
  rw [hsol, Matrix.mul_apply, Fintype.sum_prod_type]
  simp [E, Matrix.one_apply]

end Realization

variable {K ι : Type*} [Field K]

/-- Use one state for each suffix of a word of the support, with a
    separate source. The empty suffix is the terminal state. -/
theorem realize (f : List ι →₀ K) (hf : [] ∉ f.support) :
    ∃ q : ℕ, ∃ C : Realization K ι (Option (Fin q)), C.Realizes f := by
  classical
  let T := insert ([] : List ι) (f.support.biUnion fun w => w.tails.toFinset)
  have hempty : ([] : List ι) ∈ T := Finset.mem_insert_self _ _
  have hin {w : List ι} (hw : w ∈ f.support) : w ∈ T := by
    exact Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr
      ⟨w, hw, List.mem_toFinset.mpr ((List.mem_tails _ _).mpr List.suffix_rfl)⟩)
  have htail {a : ι} {w : List ι} (hw : a :: w ∈ T) : w ∈ T := by
    rcases Finset.mem_insert.mp hw with he | hw
    · cases he
    obtain ⟨v, hv, hm⟩ := Finset.mem_biUnion.mp hw
    have ht := (List.mem_tails _ _).mp (List.mem_toFinset.mp hm)
    exact Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr ⟨v, hv, List.mem_toFinset.mpr
      ((List.mem_tails _ _).mpr ((List.tail_suffix (a :: w)).trans ht))⟩)
  let q := Fintype.card ↥T
  let e : ↥T ≃ Fin q := Fintype.equivFin _
  let dec := fun i : Fin q => (e.symm i).val
  let idx := fun w : List ι => if h : w ∈ T then e ⟨w,h⟩ else e ⟨[],hempty⟩
  have hdec (i : Fin q) : dec i ∈ T := (e.symm i).property
  have hidx {w : List ι} (hw : w ∈ T) : dec (idx w) = w := by
    simp only [dec, idx, dite_eq_left hw, Equiv.symm_apply_apply]
  have hback (i : Fin q) : idx (dec i) = i := by
    simp only [idx, dite_eq_left (hdec i), dec, Subtype.coe_eta, Equiv.apply_symm_apply]
  let J := Option (Fin q)
  let row : List ι → J → ι →₀ K := fun w j =>
    match w with
    | [] => 0
    | a :: v => if j = some (idx v) then Finsupp.single a 1 else 0
  let coeff : J → J → ι →₀ K := fun i j =>
    match i with
    | none => ∑ w ∈ f.support, f w • row w j
    | some k => row (dec k) j
  let level : J → ℕ := fun i =>
    match i with
    | none => Finset.univ.sup (fun k : Fin q => (dec k).length) + 1
    | some k => (dec k).length
  have hrow {w : List ι} (hw : w ∈ T) (j : J) (hn : row w j ≠ 0) :
      level j < w.length := by
    cases w with
    | nil => exact (hn rfl).elim
    | cons a w =>
      by_cases hj : j = some (idx w)
      · rw [hj]
        change (dec (idx w)).length < (a :: w).length
        rw [hidx (htail hw), List.length_cons]
        exact Nat.lt_succ_self _
      · exact (hn (ite_eq_right hj)).elim
  have htri (i j : J) (hn : coeff i j ≠ 0) : level j < level i := by
    cases i with
    | none =>
      cases j with
      | none =>
        refine False.elim (hn ?_)
        change ∑ w ∈ f.support, f w • row w none = 0
        exact Finset.sum_eq_zero fun w _ => by cases w <;> simp [row]
      | some j =>
        exact Nat.lt_succ_of_le (Finset.le_sup (f := fun k : Fin q => (dec k).length)
          (Finset.mem_univ j))
    | some i => exact hrow (hdec i) j hn
  let C : Realization K ι J := ⟨none, some (idx []), by simp, coeff, level, htri⟩
  let prod := fun w : List ι => (w.map (FreeAlgebra.ι K)).prod
  let P : J → FreeAlgebra K ι := fun i =>
    match i with
    | none => wordPolynomial f
    | some i => prod (dec i)
  let L : (ι →₀ K) →ₗ[K] FreeAlgebra K ι := Finsupp.linearCombination K (FreeAlgebra.ι K)
  have hprod {w : List ι} (hw : w ∈ T) (hw' : w ≠ []) :
      ∑ j, L (row w j) * P j = prod w := by
    cases w with
    | nil => exact (hw' rfl).elim
    | cons a w =>
      rw [Finset.sum_eq_single_of_mem (some (idx w)) (Finset.mem_univ _)]
      · simp [row, L, P, hidx (htail hw), prod, Finsupp.linearCombination_single]
      · intro j _ hj
        simp [row, hj]
  refine ⟨q, C, P, rfl, ?_⟩
  intro i
  cases i with
  | none =>
    change wordPolynomial f = (if (none : J) = some (idx []) then 1 else 0) +
      ∑ j, L (∑ w ∈ f.support, f w • row w j) * P j
    simp only [reduceCtorEq, ↓reduceIte, zero_add, map_sum, map_smul,
      Finset.sum_mul, smul_mul_assoc]
    rw [Finset.sum_comm, wordPolynomial, Finsupp.linearCombination_apply, Finsupp.sum]
    apply Finset.sum_congr rfl
    intro w hw
    have hw' : w ≠ [] := fun he => hf (he ▸ hw)
    rw [← Finset.smul_sum, hprod (hin hw) hw']
  | some i =>
    change prod (dec i) = (if some i = some (idx []) then 1 else 0) +
      ∑ j, L (row (dec i) j) * P j
    by_cases he : dec i = []
    · have hi : idx [] = i := he ▸ hback i
      simp [hi, he, prod, row]
    · have hi : i ≠ idx [] := fun h => he ((congrArg dec h).trans (hidx hempty))
      rw [ite_eq_right (fun h => hi (Option.some.inj h)), zero_add, hprod (hdec i) he]

end SubspaceLength.Linear

namespace SubspaceLength.Linear.Realization

open Matrix

variable {K ι m α β : Type*} [Field K] {J : Type}

def cell (M : Matrix (α × β) (α × β) K) (i j : α) : Matrix β β K :=
  M.submatrix (Prod.mk i) (Prod.mk j)

theorem cell_mul [Fintype α] [Fintype β] (A B : Matrix (α × β) (α × β) K) (i j : α) :
    cell (A * B) i j = ∑ k, cell A i k * cell B k j := by
  ext x y
  simp only [cell, Matrix.submatrix_apply, Matrix.sum_apply, Matrix.mul_apply, Fintype.sum_prod_type]

theorem cell_one [DecidableEq α] [DecidableEq β] (i j : α) :
    cell (1 : Matrix (α × β) (α × β) K) i j =
      if i = j then 1 else 0 := by
  ext x y
  by_cases he : i = j <;> simp [cell, Matrix.one_apply, he]

omit [Field K] in
theorem cell_ext {A B : Matrix (α × β) (α × β) K} (h : ∀ i j, cell A i j = cell B i j) :
    A = B := by
  ext ⟨i,x⟩ ⟨j,y⟩
  exact congrArg (fun M : Matrix β β K => M x y) (h i j)

variable [DecidableEq J]

/-- The only nonzero block is in the last row and first column of states. -/
def link (C : Realization K ι J) (D : Matrix m m K) : Matrix (J × m) (J × m) K :=
  Matrix.of fun x y => if x.1 = C.last then (if y.1 = C.first then D x.2 y.2 else 0) else 0

theorem link_cell (C : Realization K ι J) (D : Matrix m m K) (i j : J) :
    cell (C.link D) i j = if i = C.last then (if j = C.first then D else 0) else 0 := by
  ext x y
  by_cases hi : i = C.last <;> by_cases hj : j = C.first <;> simp [cell, link, hi, hj]

/-- A sequence of r identical cells with a single link on each superdiagonal step. -/
def cascade (C : Realization K ι J) (r : ℕ) (X : Matrix (J × m) (J × m) K) (D : Matrix m m K) :
    Matrix (Fin r × (J × m)) (Fin r × (J × m)) K :=
  Matrix.of fun x y => (if x.1 = y.1 then X x.2 y.2 else 0) -
    (if x.1.val + 1 = y.1.val then (C.link D) x.2 y.2 else 0)

theorem cascade_cell (C : Realization K ι J) {r : ℕ} (X : Matrix (J × m) (J × m) K)
    (D : Matrix m m K) (i j : Fin r) :
    cell (C.cascade r X D) i j = (if i = j then X else 0) -
      (if i.val + 1 = j.val then C.link D else 0) := by
  ext x y
  simp only [cell, cascade, Matrix.submatrix_apply, Matrix.of_apply, Matrix.sub_apply]
  split_ifs <;> rfl

variable [Fintype J] [Fintype m] [DecidableEq m]

theorem cell_link_mul (C : Realization K ι J) (D : Matrix m m K)
    (X Y : Matrix (J × m) (J × m) K) (i j : J) :
    cell (X * C.link D * Y) i j = cell X i C.last * D * cell Y C.first j := by
  simp [cell_mul, link_cell, mul_ite, ite_mul]

private noncomputable def resolvent (C : Realization K ι J) (r : ℕ)
    (X : Matrix (J × m) (J × m) K) (D : Matrix m m K) :
    Matrix (Fin r × (J × m)) (Fin r × (J × m)) K :=
  Matrix.of fun x y => if x.1.val ≤ y.1.val then
    (X⁻¹ * (C.link D * X⁻¹) ^ (y.1.val - x.1.val)) x.2 y.2 else 0

private theorem resolvent_cell (C : Realization K ι J) {r : ℕ}
    (X : Matrix (J × m) (J × m) K) (D : Matrix m m K) (i j : Fin r) :
    cell (C.resolvent r X D) i j = if i.val ≤ j.val then
      X⁻¹ * (C.link D * X⁻¹) ^ (j.val - i.val) else 0 := by
  ext x y
  simp only [cell, resolvent, Matrix.submatrix_apply, Matrix.of_apply]
  split_ifs <;> rfl

private theorem cascade_mul (C : Realization K ι J) (r : ℕ) {X : Matrix (J × m) (J × m) K}
    (hx : IsUnit X.det) (D : Matrix m m K) :
    C.cascade r X D * C.resolvent r X D = 1 := by
  apply cell_ext
  intro i j
  have hc : (∑ k : Fin r, (if i.val + 1 = k.val then C.link D else 0) *
      cell (C.resolvent r X D) k j) =
      if i.val < j.val then (C.link D * X⁻¹) ^ (j.val - i.val) else 0 := by
    by_cases h : i.val < j.val
    · let l : Fin r := ⟨i.val+1, by omega⟩
      rw [ite_eq_left h, Finset.sum_eq_single_of_mem l (Finset.mem_univ l)]
      · have hl : l.val = i.val + 1 := rfl
        rw [ite_eq_left hl.symm, resolvent_cell, ite_eq_left (by omega : l.val ≤ j.val),
          show j.val - i.val = (j.val - l.val) + 1 by omega, pow_succ']
        exact (Matrix.mul_assoc _ _ _).symm
      · intro k _ hk
        rw [ite_eq_right (show i.val + 1 ≠ k.val from fun he => hk (Fin.ext he.symm)),
          Matrix.zero_mul]
    · rw [ite_eq_right h]
      apply Finset.sum_eq_zero
      intro k _
      by_cases he : i.val + 1 = k.val
      · rw [resolvent_cell, ite_eq_right (by omega : ¬ k.val ≤ j.val), Matrix.mul_zero]
      · rw [ite_eq_right he, Matrix.zero_mul]
  rw [cell_mul, cell_one]
  simp only [cascade_cell, Matrix.sub_mul, Finset.sum_sub_distrib]
  rw [hc]
  simp only [ite_mul, Matrix.zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte,
    resolvent_cell]
  rcases lt_trichotomy i.val j.val with hij | hij | hij
  · rw [ite_eq_left hij.le, ite_eq_left hij, ite_eq_right (show i ≠ j by omega),
      Matrix.mul_nonsing_inv_cancel_left _ _ hx, sub_self]
  · have he : i = j := Fin.ext hij
    subst j
    simp [Matrix.mul_nonsing_inv _ hx]
  · rw [ite_eq_right (by omega : ¬ i.val ≤ j.val), ite_eq_right (by omega : ¬ i.val < j.val),
      ite_eq_right (by omega : i ≠ j), Matrix.mul_zero, sub_zero]

theorem cascade_det_unit (C : Realization K ι J) (r : ℕ) {X : Matrix (J × m) (J × m) K}
    (hx : IsUnit X.det) (D : Matrix m m K) : IsUnit (C.cascade r X D).det := by
  have h := congrArg Matrix.det (C.cascade_mul r hx D)
  rw [Matrix.det_mul, Matrix.det_one] at h
  exact IsUnit.of_mul_eq_one _ h

/-- Full inverse, including the zero blocks below the diagonal. -/
theorem cascade_inverse (C : Realization K ι J) {r : ℕ} {X : Matrix (J × m) (J × m) K}
    (hx : IsUnit X.det) (D : Matrix m m K) (i j : Fin r) :
    cell (C.cascade r X D)⁻¹ i j = if i.val ≤ j.val then
      X⁻¹ * (C.link D * X⁻¹) ^ (j.val - i.val) else 0 := by
  rw [Matrix.inv_eq_right_inv (C.cascade_mul r hx D)]
  exact C.resolvent_cell X D i j

private theorem through_pow (C : Realization K ι J) (X : Matrix (J × m) (J × m) K)
    (D : Matrix m m K) (k : ℕ) :
    cell (X⁻¹ * (C.link D * X⁻¹) ^ k) C.first C.last =
      cell X⁻¹ C.first C.last * (D * cell X⁻¹ C.first C.last) ^ k := by
  induction k with
  | zero => rw [pow_zero, pow_zero, Matrix.mul_one, Matrix.mul_one]
  | succ k ih =>
    rw [pow_succ, ← Matrix.mul_assoc, ← Matrix.mul_assoc, cell_link_mul, ih, pow_succ]
    simp only [Matrix.mul_assoc]

/-- The corner of the inverse transports the output through any number of cells. -/
theorem cascade_corner (C : Realization K ι J) {r : ℕ} {X : Matrix (J × m) (J × m) K}
    (hx : IsUnit X.det) (D : Matrix m m K) {i j : Fin r} (hij : i ≤ j) :
    cell (cell (C.cascade r X D)⁻¹ i j) C.first C.last =
      cell X⁻¹ C.first C.last * (D * cell X⁻¹ C.first C.last) ^ (j.val - i.val) := by
  rw [cascade_inverse C hx, ite_eq_left (show i.val ≤ j.val from hij)]
  exact C.through_pow X D _

/-- If the distinguished corner vanishes then the inverse is supported
    on the diagonal and the first superdiagonal, for every link D. -/
theorem cascade_band (C : Realization K ι J) {r : ℕ} {X : Matrix (J × m) (J × m) K}
    (hx : IsUnit X.det) (D : Matrix m m K) (hz : cell X⁻¹ C.first C.last = 0)
    {i j : Fin r} (hij : i.val + 1 < j.val ∨ j < i) :
    cell (C.cascade r X D)⁻¹ i j = 0 := by
  rw [cascade_inverse C hx]
  split
  · have he : C.link D * X⁻¹ * C.link D = 0 := by
      apply cell_ext
      intro a b
      change cell (C.link D * X⁻¹ * C.link D) a b = 0
      simp [cell_mul, link_cell, mul_ite, ite_mul, hz]
    have h₂ : (C.link D * X⁻¹) ^ 2 = 0 := by
      rw [sq, ← Matrix.mul_assoc, he, Matrix.zero_mul]
    rw [pow_eq_zero_of_le (by omega : 2 ≤ j.val - i.val) h₂, Matrix.mul_zero]
  · rfl

end SubspaceLength.Linear.Realization

/-! Denormalization for right actions. The diagonal and the links both
    use D. The normalized letters are A i times the inverse of D on the
    right, and the output block has the inverse of D on the left. -/

namespace SubspaceLength.Linear.Realization

open Matrix

variable {K ι m : Type*} [Field K] {J : Type} [DecidableEq J]
  {C : Realization K ι J} {f : List ι →₀ K}

def base (J : Type) [DecidableEq J] (D : Matrix m m K) : Matrix (J × m) (J × m) K :=
  Matrix.of fun x y => if x.1 = y.1 then D x.2 y.2 else 0

noncomputable def pencil (C : Realization K ι J) (D : Matrix m m K)
    (A : ι → Matrix m m K) : Matrix (J × m) (J × m) K :=
  base J D - C.matrix A

theorem cell_base (D : Matrix m m K) (i j : J) :
    cell (base J D) i j = if i = j then D else 0 := by
  ext x y
  by_cases hij : i = j <;> simp [cell, base, hij]

theorem pencil_cell (C : Realization K ι J) (D : Matrix m m K)
    (A : ι → Matrix m m K) (i j : J) :
    cell (C.pencil D A) i j = (if i = j then D else 0) -
      Finsupp.linearCombination K A (C.coeff i j) := by
  rw [← cell_base]
  rfl

variable [Fintype J] [Fintype m] [DecidableEq m] {D : Matrix m m K}

theorem cell_mul_base (X : Matrix (J × m) (J × m) K) (D : Matrix m m K) (i j : J) :
    cell (X * base J D) i j = cell X i j * D := by
  simp [cell_mul, cell_base, mul_ite]

theorem cell_base_mul (D : Matrix m m K) (X : Matrix (J × m) (J × m) K) (i j : J) :
    cell (base J D * X) i j = D * cell X i j := by
  simp [cell_mul, cell_base, ite_mul]

theorem pencil_factor (C : Realization K ι J) (hd : IsUnit D.det)
    (A : ι → Matrix m m K) :
    C.pencil D A = (1 - C.matrix (fun i => A i * D⁻¹)) * base J D := by
  rw [pencil, Matrix.sub_mul, Matrix.one_mul]
  congr 1
  apply cell_ext
  intro i j
  rw [cell_mul_base]
  change Finsupp.linearCombination K A (C.coeff i j) =
    Finsupp.linearCombination K (fun i => A i * D⁻¹) (C.coeff i j) * D
  rw [Finsupp.linearCombination_apply, Finsupp.linearCombination_apply,
    Finsupp.sum, Finsupp.sum, Finset.sum_mul]
  exact Finset.sum_congr rfl fun a _ => by
    rw [Matrix.smul_mul, Matrix.nonsing_inv_mul_cancel_right _ _ hd]

private theorem pencil_mul (C : Realization K ι J) (hd : IsUnit D.det)
    (A : ι → Matrix m m K) :
    C.pencil D A * (base J D⁻¹ * (1 - C.matrix (fun i => A i * D⁻¹))⁻¹) = 1 := by
  have hb : base J D * base J D⁻¹ = 1 := by
    apply cell_ext
    intro i j
    rw [cell_mul_base, cell_base, cell_one]
    split <;> simp [Matrix.mul_nonsing_inv _ hd]
  rw [pencil_factor C hd, Matrix.mul_assoc, ← Matrix.mul_assoc (base J D), hb, Matrix.one_mul]
  exact Matrix.mul_nonsing_inv _ (C.det_unit _)

theorem pencil_det_unit (C : Realization K ι J) (hd : IsUnit D.det)
    (A : ι → Matrix m m K) : IsUnit (C.pencil D A).det := by
  have hm := congrArg Matrix.det (C.pencil_mul hd A)
  rw [Matrix.det_mul, Matrix.det_one] at hm
  exact IsUnit.of_mul_eq_one _ hm

theorem pencil_inverse (C : Realization K ι J) (hd : IsUnit D.det)
    (A : ι → Matrix m m K) :
    (C.pencil D A)⁻¹ = base J D⁻¹ * (1 - C.matrix (fun i => A i * D⁻¹))⁻¹ :=
  Matrix.inv_eq_right_inv (C.pencil_mul hd A)

theorem Realizes.pencil_corner (h : C.Realizes f) (hd : IsUnit D.det)
    (A : ι → Matrix m m K) :
    cell (C.pencil D A)⁻¹ C.first C.last = D⁻¹ *
      Finsupp.linearCombination K (fun w : List ι => (w.map (fun i => A i * D⁻¹)).prod) f := by
  rw [pencil_inverse C hd, cell_base_mul, ← h.eval]
  rfl

variable {r : ℕ} {i j : Fin r} {M₀ : Matrix m m K}

/-- Repeated diagonal blocks implement successive powers, in the stated
    left-to-right order for the action on row spaces. -/
theorem Realizes.pencil_powers (h : C.Realizes f) (hd : IsUnit D.det)
    {A : ι → Matrix m m K}
    (he : Finsupp.linearCombination K (fun w : List ι => (w.map (fun i => A i * D⁻¹)).prod) f = M₀)
    (hij : i ≤ j) :
    cell (cell (C.cascade r (C.pencil D A) D)⁻¹ i j) C.first C.last =
      D⁻¹ * M₀ ^ (j.val - i.val + 1) := by
  rw [cascade_corner C (C.pencil_det_unit hd A) D hij, h.pencil_corner hd, he,
    Matrix.mul_nonsing_inv_cancel_left _ _ hd, Matrix.mul_assoc, pow_succ']

theorem Realizes.pencil_through (h : C.Realizes f) (hd : IsUnit D.det)
    {A : ι → Matrix m m K}
    (he : Finsupp.linearCombination K (fun w : List ι => (w.map (fun i => A i * D⁻¹)).prod) f = M₀)
    (hm : M₀ * M₀ = M₀) (hij : i ≤ j) :
    cell (cell (C.cascade r (C.pencil D A) D)⁻¹ i j) C.first C.last = D⁻¹ * M₀ := by
  have hp (k : ℕ) : M₀ ^ (k + 1) = M₀ := by
    induction k with
    | zero => exact pow_one _
    | succ k ih => rw [pow_succ, ih, hm]
  rw [h.pencil_powers hd he hij, hp]

theorem Realizes.pencil_band (h : C.Realizes f) (hd : IsUnit D.det)
    {A : ι → Matrix m m K}
    (he : Finsupp.linearCombination K (fun w : List ι => (w.map (fun i => A i * D⁻¹)).prod) f = 0)
    (hij : i.val + 1 < j.val ∨ j < i) :
    cell (C.cascade r (C.pencil D A) D)⁻¹ i j = 0 := by
  apply C.cascade_band (C.pencil_det_unit hd A) _ _ hij
  rw [h.pencil_corner hd, he, Matrix.mul_zero]

end SubspaceLength.Linear.Realization
