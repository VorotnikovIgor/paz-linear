module

public import Mathlib.FieldTheory.RatFunc.Degree

@[expose] public section

/-! Divisibility of the dimensions in the generic pencil. It suffices
to have a semilinear cyclic shift. The determinant of its q-th iterate
has degree equal to the dimension, whereas each step contributes the
same integer to this degree. -/

namespace SubspaceLength.Linear
open Module Matrix
variable {F V : Type*} [Field F] [AddCommGroup V] [Module F V] {q : ℕ}

/-- The degree need only be additive on products of nonzero elements. -/
structure TwistData (F : Type*) [Field F] (q : ℕ) where
  σ : F →+* F
  u : F
  unit : u ≠ 0
  deg : F → ℤ
  deg_unit : deg u = 1
  deg_mul : ∀ a b, a ≠ 0 → b ≠ 0 → deg (a*b) = deg a + deg b
  deg_map : ∀ a, deg (σ a) = deg a

structure Twisted (p : TwistData F q) (T : V →+ V) : Prop where
  scalar : ∀ (c : F) (x : V), T (c • x) = p.σ c • T x
  cycle : ∀ x, T^[q] x = p.u • x

variable {p : TwistData F q} {T : V →+ V}

private theorem twist_pow (p : TwistData F q) (j : ℕ) : p.deg (p.u ^ j) = j := by
  induction j with
  | zero =>
    have hh := p.deg_mul 1 1 one_ne_zero one_ne_zero
    rw [one_mul] at hh
    rw [pow_zero]
    omega
  | succ j ih =>
    rw [pow_succ, p.deg_mul _ _ (pow_ne_zero _ p.unit) p.unit, ih, p.deg_unit]
    omega

private theorem twist_det (p : TwistData F q) {d : ℕ}
    (M : ℕ → Matrix (Fin d) (Fin d) F) (h0 : M 0 = 1)
    (h : ∀ k, M (k+1) = M 1 * (M k).map p.σ)
    (hcycle : M q = p.u • (1 : Matrix (Fin d) (Fin d) F)) :
    q ∣ d := by
  have aux (k : ℕ) (hne : (M k).det ≠ 0) :
      p.deg (M k).det = k * p.deg (M 1).det := by
    induction k with
    | zero =>
      rw [h0, det_one, ← pow_zero p.u, twist_pow]
      simp
    | succ k ih =>
      have em : ((M k).map p.σ).det = p.σ (M k).det := (p.σ.map_det _).symm
      rw [h, det_mul, em] at hne ⊢
      obtain ⟨h₁, h₂⟩ := mul_ne_zero_iff.mp hne
      have hk : (M k).det ≠ 0 := fun he => h₂ (by rw [he, map_zero])
      rw [p.deg_mul _ _ h₁ h₂, p.deg_map, ih hk, Nat.cast_succ, add_mul, one_mul, add_comm]
  have hdet : (M q).det = p.u ^ d := by
    rw [hcycle, det_smul, det_one, mul_one, Fintype.card_fin]
  have hh := aux q (by rw [hdet]; exact pow_ne_zero _ p.unit)
  rw [hdet, twist_pow] at hh
  exact Int.natCast_dvd_natCast.mp ⟨_, hh⟩

/-- The cyclic shift alone proves divisibility on any finite dimensional
ambient space, including invariant subspaces and quotients. -/
theorem Twisted.dvd [FiniteDimensional F V] (h : Twisted p T) : q ∣ finrank F V := by
  let b := Module.finBasis F V
  let M := fun k : ℕ => Matrix.of fun i j => b.repr (T^[k] (b j)) i
  apply twist_det p M
  · ext i j
    simp [M, Basis.repr_self, Finsupp.single_apply, Matrix.one_apply, eq_comm]
  · intro k
    ext i j
    have hh (x : V) : b.repr (T x) i = ∑ a, b.repr (T (b a)) i * p.σ (b.repr x a) := by
      have he : T x = ∑ a, p.σ (b.repr x a) • T (b a) := by
        conv => lhs; rw [← b.sum_repr x]
        rw [map_sum]
        exact Finset.sum_congr rfl (fun a _ => h.scalar _ _)
      rw [he]
      simp only [map_sum, map_smul, Finsupp.finsetSum_apply, Finsupp.smul_apply, smul_eq_mul]
      exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
    simp only [M, of_apply, Function.iterate_succ_apply']
    exact hh _
  · ext i j
    simp [M, h.cycle, Basis.repr_self, Finsupp.single_apply, Matrix.one_apply, eq_comm]

theorem Twisted.dvd_stable [FiniteDimensional F V] (h : Twisted p T)
    (U : Submodule F V) (hu : ∀ x ∈ U, T x ∈ U) : q ∣ finrank F U := by
  let R : U →+ U :=
    { toFun := fun x => ⟨T x, hu _ x.property⟩
      map_zero' := Subtype.ext (map_zero T)
      map_add' := fun x y => Subtype.ext (map_add T (x : V) (y : V)) }
  have hi (j : ℕ) (x : U) : ((R^[j] x : U) : V) = T^[j] (x : V) := by
    induction j with
    | zero => rfl
    | succ j ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
      exact congrArg T ih
  have hh : Twisted p R :=
    ⟨fun c x => Subtype.ext (h.scalar c x), fun x => Subtype.ext ((hi q x).trans (h.cycle x))⟩
  exact hh.dvd

end SubspaceLength.Linear

/-! The block shift used for cyclic descent, with no division algebra
in the statement. Rows are indexed by Fin q, with a single wrap factor u. -/

namespace SubspaceLength.Linear
namespace Shift
variable {q : ℕ} {F ι : Type*} [Field F]

def turn (i : Fin q) : Fin q :=
  if h : i.val+1 < q then ⟨i.val+1, h⟩ else ⟨0, by omega⟩

def weight (u : F) (i : Fin q) : F := if i.val+1 < q then 1 else u

def block (p : TwistData F q) : (Fin q → ι → F) →+ (Fin q → ι → F) where
  toFun x i a := weight p.u i * p.σ (x (turn i) a)
  map_zero' := by ext; simp
  map_add' := by intros; ext; simp [mul_add]

theorem block_apply (p : TwistData F q) (x : Fin q → ι → F) (i : Fin q) (a : ι) :
    block p x i a = weight p.u i * p.σ (x (turn i) a) := rfl

private theorem iter_mul (σ : F →+* F) (k : ℕ) (u v : F) :
    σ^[k] (u*v) = σ^[k] u * σ^[k] v := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [Function.iterate_succ_apply', ih, map_mul]

private theorem walk (p : TwistData F q) (hu : p.σ p.u = p.u)
    (x : Fin q → ι → F) (a : ι) (i : Fin q) (k : ℕ) (hk : k ≤ q) :
    (block p)^[k] x i a =
      if h : i.val+k < q then p.σ^[k] (x ⟨i.val+k,h⟩ a)
      else p.u * p.σ^[k] (x ⟨i.val+k-q, by omega⟩ a) := by
  induction k generalizing x with
  | zero =>
    rw [dite_eq_left (by omega)]
    rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply, ih (block p x) (by omega)]
    by_cases hl : i.val+k < q
    · rw [dite_eq_left hl, block_apply]
      by_cases hr : i.val+(k+1) < q
      · rw [dite_eq_left hr, Function.iterate_succ_apply]
        simp only [weight, turn, show i.val+k+1 < q by omega, ite_true, dite_true, one_mul]
        rfl
      · rw [dite_eq_right hr, Function.iterate_succ_apply]
        have hh : ¬ i.val+k+1 < q := by omega
        have he : i.val+(k+1)-q = 0 := by omega
        simp only [weight, turn, hh, ite_false, dite_false, iter_mul,
          Function.iterate_fixed hu, he]
    · rw [dite_eq_right hl, block_apply, dite_eq_right (by omega), Function.iterate_succ_apply]
      have hh : i.val+k-q+1 < q := by omega
      have he : i.val+k-q+1 = i.val+(k+1)-q := by omega
      simp only [weight, turn, hh, ite_true, dite_true, one_mul]
      simp only [he]

theorem twisted (p : TwistData F q) (hu : p.σ p.u = p.u)
    (hc : ∀ a : F, p.σ^[q] a = a) : Twisted p (block (ι := ι) p) := by
  constructor
  · intro c x
    ext i a
    simp only [block_apply, Pi.smul_apply, smul_eq_mul, map_mul, mul_left_comm]
  · intro x
    ext i a
    rw [walk p hu x a i q le_rfl, dite_eq_right (by omega)]
    simp only [hc, Nat.add_sub_cancel, Pi.smul_apply, smul_eq_mul]

end Shift
end SubspaceLength.Linear

/-! A simultaneous cyclic permutation of both matrix indices. It acts
on the coefficient field of independent variables by renaming. -/

namespace SubspaceLength.Linear.Shift
open MvPolynomial
noncomputable section
variable {q : ℕ} {Λ : Type*}

theorem turn_inj : Function.Injective (turn (q := q)) := by
  intro i j h
  apply Fin.ext
  have he := congrArg Fin.val h
  unfold turn at he
  split_ifs at he <;> simp only at he <;> omega

theorem turn_cycle (i : Fin q) : turn^[q] i = i := by
  have h (j : ℕ) (hj : j ≤ q) :
      (turn^[j] i).val = if i.val+j < q then i.val+j else i.val+j-q := by
    induction j with
    | zero => simp
    | succ j ih =>
      have hh := ih (by omega)
      rw [Function.iterate_succ_apply']
      have hturn (b : Fin q) : (turn b).val = if b.val+1 < q then b.val+1 else 0 := by
        unfold turn
        split <;> rfl
      rw [hturn, hh]
      split_ifs <;> omega
  exact Fin.ext (by rw [h q le_rfl]; split <;> omega)

abbrev Idx (Λ : Type*) (q : ℕ) := Λ × Fin q × Fin q

def perm : Equiv.Perm (Idx Λ q) :=
  let e : Equiv.Perm (Fin q) := Equiv.ofBijective turn
    (Finite.injective_iff_bijective.mp turn_inj)
  Equiv.prodCongr (Equiv.refl Λ) (Equiv.prodCongr e e)

theorem perm_cycle : (perm (Λ := Λ) (q := q))^[q] = id := by
  funext ⟨l,i,j⟩
  have he (k : ℕ) : perm^[k] (l,i,j) = (l,turn^[k] i,turn^[k] j) := by
    induction k with
    | zero => rfl
    | succ k ih =>
      simp only [Function.iterate_succ_apply', ih]
      rfl
  rw [he, turn_cycle, turn_cycle]
  rfl

variable (K : Type*) [Field K] (Λ : Type*) (q : ℕ)
abbrev Coeff := FractionRing (MvPolynomial (Idx Λ q) K)

def rotate : Coeff K Λ q →+* Coeff K Λ q :=
  (IsFractionRing.ringEquivOfRingEquiv
    (K := Coeff K Λ q) (L := Coeff K Λ q)
    (MvPolynomial.renameEquiv K (perm (Λ := Λ) (q := q))).toRingEquiv).toRingHom

abbrev inc := algebraMap (MvPolynomial (Idx Λ q) K) (Coeff K Λ q)

theorem rotate_poly (p : MvPolynomial (Idx Λ q) K) :
    rotate K Λ q (inc K Λ q p) = inc K Λ q (rename perm p) :=
  IsFractionRing.ringEquivOfRingEquiv_algebraMap (K := Coeff K Λ q) (L := Coeff K Λ q)
    (MvPolynomial.renameEquiv K (perm (Λ := Λ) (q := q))).toRingEquiv p

theorem rotate_X (l : Λ) (i j : Fin q) :
    rotate K Λ q (inc K Λ q (X (l,i,j))) = inc K Λ q (X (l, turn i, turn j)) := by
  rw [rotate_poly, rename_X]
  rfl

theorem rotate_cycle (x : Coeff K Λ q) : (rotate K Λ q)^[q] x = x := by
  have hp (p : MvPolynomial (Idx Λ q) K) (k : ℕ) :
      (rotate K Λ q)^[k] (inc K Λ q p) = inc K Λ q (rename (perm^[k]) p) := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Function.iterate_succ_apply', ih, rotate_poly, rename_rename, Function.iterate_succ']
  have hf (p : MvPolynomial (Idx Λ q) K) :
      (rotate K Λ q)^[q] (inc K Λ q p) = inc K Λ q p := by
    rw [hp, perm_cycle, rename_id_apply]
  have hd (a b : Coeff K Λ q) (k : ℕ) :
      (rotate K Λ q)^[k] (a/b) = (rotate K Λ q)^[k] a / (rotate K Λ q)^[k] b := by
    induction k with
    | zero => rfl
    | succ k ih => simp only [Function.iterate_succ_apply', ih, map_div₀]
  obtain ⟨a,b,_,rfl⟩ := IsFractionRing.div_surjective (MvPolynomial (Idx Λ q) K) x
  exact (hd _ _ q).trans (congrArg₂ (· / ·) (hf a) (hf b))

def back : Coeff K Λ q →+* Coeff K Λ q :=
  (IsFractionRing.ringEquivOfRingEquiv
    (K := Coeff K Λ q) (L := Coeff K Λ q)
    (MvPolynomial.renameEquiv K (perm (Λ := Λ) (q := q))).toRingEquiv).symm.toRingHom

theorem back_rotate (x : Coeff K Λ q) : back K Λ q (rotate K Λ q x) = x :=
  RingEquiv.symm_apply_apply _ _

theorem back_cycle (x : Coeff K Λ q) : (back K Λ q)^[q] x = x := by
  have hp (k : ℕ) : (back K Λ q)^[k] ((rotate K Λ q)^[k] x) = x := by
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [Function.iterate_succ_apply, Function.iterate_succ_apply' (f := rotate K Λ q),
        back_rotate, ih]
  simpa only [rotate_cycle] using hp q

end
end SubspaceLength.Linear.Shift

/-! A variable u fixed by a cyclic action on the coefficient field.
Integer degree in u supplies the additive function for Twisted.dvd. -/

namespace SubspaceLength.Linear.Rational
open scoped Polynomial nonZeroDivisors
noncomputable section
variable {E : Type*} [Field E] (τ : E →+* E)

theorem nonzero : E[X]⁰ ≤ E[X]⁰.comap (Polynomial.mapRingHom τ) := by
  intro a ha
  change a.map τ ∈ E[X]⁰
  rw [mem_nonZeroDivisors_iff_ne_zero]
  exact fun e => nonZeroDivisors.ne_zero ha
    (Polynomial.map_injective τ τ.injective (e.trans (map_zero (Polynomial.mapRingHom τ)).symm))

def lift : RatFunc E →+* RatFunc E :=
  RatFunc.mapRingHom (Polynomial.mapRingHom τ) (nonzero τ)

theorem lift_frac (x y : E[X]) :
    lift τ (algebraMap E[X] (RatFunc E) x / algebraMap E[X] (RatFunc E) y) =
      algebraMap E[X] (RatFunc E) (x.map τ) / algebraMap E[X] (RatFunc E) (y.map τ) :=
  RatFunc.map_apply_div (Polynomial.mapRingHom τ) (nonzero τ) x y

theorem lift_poly (x : E[X]) :
    lift τ (algebraMap E[X] (RatFunc E) x) = algebraMap E[X] (RatFunc E) (x.map τ) := by
  simpa using lift_frac τ x 1

theorem lift_C (x : E) : lift τ (RatFunc.C x) = RatFunc.C (τ x) := by
  rw [← RatFunc.algebraMap_C, lift_poly, Polynomial.map_C, RatFunc.algebraMap_C]

theorem lift_X : lift τ RatFunc.X = RatFunc.X := by
  rw [← RatFunc.algebraMap_X, lift_poly, Polynomial.map_X]

theorem lift_degree (x : RatFunc E) : (lift τ x).intDegree = x.intDegree := by
  induction x using RatFunc.induction_on with
  | f a b hb =>
    by_cases ha : a = 0
    · simp [ha]
    have nz {y : E[X]} (h : y ≠ 0) : algebraMap E[X] (RatFunc E) y ≠ 0 :=
      RatFunc.algebraMap_ne_zero h
    have nm {y : E[X]} (h : y ≠ 0) : y.map τ ≠ 0 :=
      fun e => h (Polynomial.map_injective τ τ.injective (e.trans (map_zero (Polynomial.mapRingHom τ)).symm))
    rw [lift_frac, RatFunc.intDegree_div (nz (nm ha)) (nz (nm hb)),
      RatFunc.intDegree_div (nz ha) (nz hb)]
    simp only [RatFunc.intDegree_polynomial, Polynomial.natDegree_map]

def data (q : ℕ) : TwistData (RatFunc E) q where
  σ := lift τ
  u := RatFunc.X
  unit := RatFunc.X_ne_zero
  deg := RatFunc.intDegree
  deg_unit := RatFunc.intDegree_X
  deg_mul := fun _ _ ha hb => RatFunc.intDegree_mul ha hb
  deg_map := lift_degree τ

theorem lift_cycle {q : ℕ} (h : ∀ x, τ^[q] x = x) (x : RatFunc E) :
    (lift τ)^[q] x = x := by
  have hp (p : E[X]) (k : ℕ) :
      (lift τ)^[k] (algebraMap E[X] (RatFunc E) p) =
      algebraMap E[X] (RatFunc E) ((Polynomial.mapRingHom τ)^[k] p) := by
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [Function.iterate_succ_apply', ih, lift_poly, Function.iterate_succ_apply']
      rfl
  have hc (p : E[X]) (k j : ℕ) :
      ((Polynomial.mapRingHom τ)^[k] p).coeff j = τ^[k] (p.coeff j) := by
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply' (f := τ), ← ih]
      exact Polynomial.coeff_map _ _
  have he (p : E[X]) : (Polynomial.mapRingHom τ)^[q] p = p :=
    by
      ext j
      exact (hc p q j).trans (h _)
  have hd (a b : RatFunc E) (k : ℕ) :
      (lift τ)^[k] (a/b) = (lift τ)^[k] a / (lift τ)^[k] b := by
    induction k with
    | zero => rfl
    | succ k ih => simp only [Function.iterate_succ_apply', ih, map_div₀]
  induction x using RatFunc.induction_on with
  | f a b _ => rw [hd, hp, hp, he, he]

end
end SubspaceLength.Linear.Rational

/-! Independent variables for the blown-up pencil. Multiplying selected
variables by u keeps them algebraically independent by evaluation at u=1. -/

namespace SubspaceLength.Linear.Shift
open scoped Polynomial
noncomputable section
variable (K : Type*) [Field K] (Λ : Type*) (q : ℕ)

abbrev FieldOf := RatFunc (Coeff K Λ q)
abbrev twist : TwistData (FieldOf K Λ q) q := Rational.data (back K Λ q) q

def indet (a : Idx Λ q) := inc K Λ q (MvPolynomial.X a)
def polyEntry (a : Idx Λ q) : (Coeff K Λ q)[X] :=
  Polynomial.C (indet K Λ q a) * if a.2.2 < a.2.1 then Polynomial.X else 1

def entry (a : Idx Λ q) : FieldOf K Λ q :=
  algebraMap (Coeff K Λ q)[X] (FieldOf K Λ q) (polyEntry K Λ q a)

set_option maxHeartbeats 650000 in
theorem independent : AlgebraicIndependent K (entry K Λ q) := by
  let E := Coeff K Λ q
  have hi : AlgebraicIndependent K (indet K Λ q) := by
    let f := IsScalarTower.toAlgHom K (MvPolynomial (Idx Λ q) K) E
    have hinj : Function.Injective f := IsFractionRing.injective _ _
    exact (MvPolynomial.algebraicIndependent_X (Idx Λ q) K).map (f := f) hinj.injOn
  have hp : AlgebraicIndependent K (polyEntry K Λ q) := by
    let ev : E[X] →ₐ[K] E := (Polynomial.aeval (1 : E)).restrictScalars K
    apply AlgebraicIndependent.of_comp ev
    have he : ev ∘ polyEntry K Λ q = indet K Λ q := by
      funext a
      change Polynomial.aeval (1 : Coeff K Λ q) (polyEntry K Λ q a) = _
      unfold polyEntry
      split <;> simp
    rw [he]
    exact hi
  let f := IsScalarTower.toAlgHom K E[X] (FieldOf K Λ q)
  have hfi : Function.Injective f := RatFunc.algebraMap_injective E
  exact hp.map (f := f) hfi.injOn

theorem entry_eq (l : Λ) (i j : Fin q) :
    entry K Λ q (l,i,j) = RatFunc.C (indet K Λ q (l,i,j)) *
      (if j < i then RatFunc.X else 1) := by
  unfold entry polyEntry
  rw [map_mul, RatFunc.algebraMap_C]
  split <;> simp [RatFunc.algebraMap_X, *]

theorem sigma_indet (l : Λ) (i j : Fin q) :
    (twist K Λ q).σ (RatFunc.C (indet K Λ q (l,turn i,turn j))) =
      RatFunc.C (indet K Λ q (l,i,j)) := by
  change Rational.lift (back K Λ q) _ = _
  rw [Rational.lift_C, indet, ← rotate_X, back_rotate]
  rfl

theorem twist_cycle (x : FieldOf K Λ q) : (twist K Λ q).σ^[q] x = x :=
  Rational.lift_cycle _ (back_cycle K Λ q) x

theorem twist_unit : (twist K Λ q).σ (twist K Λ q).u = (twist K Λ q).u :=
  Rational.lift_X _

theorem twist_block (ι : Type*) :
    Twisted (twist K Λ q) (block (ι := ι) (twist K Λ q)) :=
  twisted _ (twist_unit K Λ q) (twist_cycle K Λ q)

theorem covariance (l : Λ) (i j : Fin q) :
    weight (twist K Λ q).u i * (twist K Λ q).σ (entry K Λ q (l,turn i,turn j)) =
      entry K Λ q (l,i,j) * weight (twist K Λ q).u j := by
  have hu : (twist K Λ q).σ RatFunc.X = RatFunc.X := twist_unit K Λ q
  rw [entry_eq, map_mul, sigma_indet, entry_eq]
  have ht (a : Fin q) : (turn a).val = if a.val+1 < q then a.val+1 else 0 := by
    unfold turn
    split <;> rfl
  simp only [weight, Fin.lt_def, ht]
  split_ifs <;> try omega
  all_goals simp only [hu, map_one, mul_one, one_mul, show (twist K Λ q).u = RatFunc.X from rfl]
  all_goals ac_rfl

end
end SubspaceLength.Linear.Shift
