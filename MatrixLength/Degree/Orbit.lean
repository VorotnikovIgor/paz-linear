module

public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import Mathlib.LinearAlgebra.Matrix.Rank
public import MatrixLength.Degree.Words

@[expose] public section

noncomputable section
namespace MatrixLength
open Matrix Module
abbrev Vec (F : Type*) (n : ℕ) := Fin n → F

variable {F : Type*} [Field F] {n : ℕ} {S : Set (Mat F n)} {k l : ℕ}
    {T : Mat F n} {v : Vec F n}

def act (v : Vec F n) : Mat F n →ₗ[F] Vec F n := (Matrix.mulVecBilin F F).flip v

@[simp] theorem act_apply (v : Vec F n) (A : Mat F n) : act v A = A *ᵥ v := rfl

def orbit (S : Set (Mat F n)) (k : ℕ) (v : Vec F n) : Submodule F (Vec F n) :=
  (words S k).map (act v)

theorem self_mem_orbit : v ∈ orbit S k v :=
  ⟨1, one_mem, Matrix.one_mulVec v⟩

theorem orbit_mono (h : k ≤ l) : orbit S k v ≤ orbit S l v :=
  Submodule.map_mono (words_mono h)

theorem act_surjective (hv : v ≠ 0) : Function.Surjective (act v) := by
  obtain ⟨j, hj⟩ := Function.ne_iff.mp hv
  change v j ≠ 0 at hj
  intro y
  refine ⟨Matrix.of fun i t => if t = j then y i / v j else 0, ?_⟩
  ext i
  simp [Matrix.mulVec, dotProduct, hj]

theorem orbit_stable (hg : Algebra.adjoin F S = ⊤) (hv : v ≠ 0)
    (h : orbit S (k+1) v ≤ orbit S k v) : orbit S k v = ⊤ := by
  have incl : (Algebra.adjoin F S).toSubmodule ≤ (orbit S k v).comap (act v) := by
    rw [Algebra.adjoin_eq_span]
    apply Submodule.span_le.mpr
    intro X hX
    change X ∈ Submonoid.closure S at hX
    change X *ᵥ v ∈ orbit S k v
    induction hX using Submonoid.closure_induction_left with
    | one => rw [Matrix.one_mulVec]; exact self_mem_orbit
    | mul_left x hx y _ ih =>
      obtain ⟨B, hb, he⟩ := ih
      change B *ᵥ v = y *ᵥ v at he
      apply h
      refine ⟨x * B, by rw [Nat.add_comm]; exact mul_mem (letter_mem hx) hb, ?_⟩
      rw [act_apply, ← Matrix.mulVec_mulVec, he, Matrix.mulVec_mulVec]
  rw [hg] at incl
  apply top_unique
  intro y _
  obtain ⟨A, rfl⟩ := act_surjective hv y
  exact incl (show A ∈ (⊤ : Subalgebra F (Mat F n)).toSubmodule from trivial)

theorem orbit_growth (hg : Algebra.adjoin F S = ⊤) (hv : v ≠ 0) (h : orbit S k v ≠ ⊤) :
    k + 1 ≤ finrank F (orbit S k v) := by
  induction k with
  | zero =>
    exact Submodule.one_le_finrank_iff.mpr
      (fun e => hv (show v ∈ (⊥ : Submodule F (Vec F n)) by rw [← e]; exact self_mem_orbit))
  | succ k ih =>
    have hk : orbit S k v ≠ ⊤ := fun e =>
      h (top_unique (e ▸ orbit_mono (S := S) (v := v) (Nat.le_succ k)))
    have hlt : orbit S k v < orbit S (k+1) v :=
      lt_of_le_not_ge (orbit_mono (Nat.le_succ _)) fun hh => hk (orbit_stable hg hv hh)
    exact Nat.succ_le_of_lt ((ih hk).trans_lt (Submodule.finrank_lt_finrank_of_lt hlt))

theorem orbit_top (hg : Algebra.adjoin F S = ⊤) (hv : v ≠ 0) : orbit S (n-1) v = ⊤ := by
  by_contra h
  have h₁ := orbit_growth hg hv h
  have h₂ := Submodule.finrank_lt_finrank_of_lt (lt_top_iff_ne_top.mpr h)
  rw [finrank_top, finrank_pi, Fintype.card_fin] at h₂
  omega

/-- A linear functional in trace coordinates that vanishes on all words up to k. -/
def Invisible (S : Set (Mat F n)) (k : ℕ) (T : Mat F n) : Prop :=
  ∀ A ∈ words S k, (A*T).trace = 0

theorem Invisible.shorten (h : Invisible S (k + l) T) {A : Mat F n} (ha : A ∈ words S l) :
    Invisible S k (A*T) := by
  intro B hb
  rw [← mul_assoc]
  exact h _ (mul_mem hb ha)

theorem exists_invisible (h : words S k ≠ ⊤) : ∃ T ≠ (0 : Mat F n), Invisible S k T := by
  obtain ⟨f, hf, hker⟩ := Submodule.exists_le_ker_of_lt_top _ (lt_top_iff_ne_top.mpr h)
  let T : Mat F n := Matrix.of fun i j => f (Matrix.single j i 1)
  have repr : ∀ A : Mat F n, (A*T).trace = f A := by
    intro A
    rw [Matrix.matrix_eq_sum_single A]
    simp only [Finset.sum_mul, Matrix.trace_sum, Matrix.trace_single_mul, T, of_apply, map_sum]
    congr 1
    ext i
    congr 1
    ext j
    rw [← map_smul, Matrix.smul_single, smul_eq_mul, mul_one]
  refine ⟨T, fun ht => hf ?_, fun A ha => (repr A).trans (hker ha)⟩
  apply LinearMap.ext
  intro A
  rw [← repr, ht, mul_zero, Matrix.trace_zero]; rfl

theorem matrix_rank_pos (ht : T ≠ 0) : 1 ≤ T.rank := by
  apply Submodule.one_le_finrank_iff.mpr
  intro hr
  apply ht
  apply Matrix.mulVec_injective
  funext x
  have hx := LinearMap.mem_range_self T.mulVecLin x
  rw [hr] at hx
  rw [zero_mulVec]
  exact hx

/-- Interpolation of a single vector suffices for a rank-one target. -/
theorem rank_one_interpolate_at (ho : ∀ u : Vec F n, u ≠ 0 → orbit S k u = ⊤) (hr : T.rank = 1)
    (B : Mat F n) : ∃ A ∈ words S k, A*T = B*T := by
  obtain ⟨u, hu⟩ := Module.finrank_pos_iff_exists_ne_zero.mp
    (show 0 < finrank F (LinearMap.range T.mulVecLin) by change 0 < T.rank; omega)
  have hv : u.val ≠ 0 := fun e => hu (Subtype.ext e)
  have hm : B *ᵥ u.val ∈ orbit S k u.val := by rw [ho _ hv]; trivial
  obtain ⟨A, ha, hA⟩ := hm
  rw [act_apply] at hA
  refine ⟨A, ha, Matrix.mulVec_injective ?_⟩
  funext x
  obtain ⟨c, hc⟩ := (finrank_eq_one_iff_of_ne_zero' u hu).mp hr (T.mulVecLin.rangeRestrict x)
  have hx : c • u.val = T *ᵥ x := congrArg Subtype.val hc
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, ← hx, mulVec_smul, mulVec_smul, hA]

theorem not_invisible_at (ho : ∀ u : Vec F n, u ≠ 0 → orbit S k u = ⊤) (hr : T.rank = 1) :
    ¬Invisible S k T := by
  intro h
  have ht : T = 0 := by
    apply Matrix.ext_iff_trace_mul_left.mpr
    intro B
    obtain ⟨A, ha, hA⟩ := rank_one_interpolate_at ho hr B
    rw [← hA, h A ha, mul_zero, trace_zero]
  rw [ht, Matrix.rank_zero] at hr
  contradiction

theorem not_invisible_rank_one (hg : Algebra.adjoin F S = ⊤) (hr : T.rank = 1) :
    ¬Invisible S (n-1) T :=
  not_invisible_at (fun _ hv => orbit_top hg hv) hr

theorem rank_one_criterion (hg : Algebra.adjoin F S = ⊤)
    (h : ∀ T : Mat F n, T ≠ 0 → ∃ A ∈ words S (n-1), (A*T).rank = 1) :
    words S (2*n-2) = ⊤ := by
  by_contra hh
  obtain ⟨T, ht, hi⟩ := exists_invisible hh
  obtain ⟨A, ha, hr⟩ := h T ht
  rw [show 2*n-2 = n-1 + (n-1) by omega] at hi
  exact not_invisible_rank_one hg hr (hi.shorten ha)

end MatrixLength

end

noncomputable section
namespace MatrixLength
open Matrix Module
variable {F : Type*} [Field F] {n k : ℕ} {S : Set (Mat F n)} {H T : Mat F n}

theorem Invisible.not_full (hi : Invisible S k T) (ht : T ≠ 0) : words S k ≠ ⊤ := by
  intro h
  apply ht
  apply Matrix.ext_iff_trace_mul_left.mpr
  intro A
  rw [mul_zero, trace_zero]
  exact hi _ (by rw [h]; trivial)

end MatrixLength

end

noncomputable section
namespace MatrixLength
open Matrix
variable {F : Type*} [Field F] {n : ℕ}

theorem full_of_units {W : Submodule F (Mat F n)}
    (h : ∀ i j, Matrix.single i j (1 : F) ∈ W) : W = ⊤ := by
  apply top_unique
  intro A _
  rw [Matrix.matrix_eq_sum_single A]
  refine Submodule.sum_mem W fun i _ => Submodule.sum_mem W fun j _ => ?_
  simpa [Matrix.smul_single] using W.smul_mem (A i j) (h i j)

end MatrixLength

end

noncomputable section
namespace MatrixLength
open Matrix Module
variable {F K : Type*} [Field F] [Field K] {n k : ℕ} {S : Set (Mat F n)} {T : Mat F n}

def liftSet (f : F →+* K) (S : Set (Mat F n)) : Set (Mat K n) := f.mapMatrix '' S

theorem lift_word (f : F →+* K) (h : T ∈ words S k) :
    f.mapMatrix T ∈ words (liftSet f S) k := by
  induction h using Submodule.span_induction with
  | mem A ha =>
    obtain ⟨w, hw, hwk, rfl⟩ := ha
    rw [map_list_prod]
    apply prod_mem
    · intro X hx
      obtain ⟨Y, hy, rfl⟩ := List.mem_map.mp hx
      exact ⟨Y, hw _ hy, rfl⟩
    · simpa using hwk
  | zero => simp
  | add A B _ _ ha hb => rw [map_add]; exact Submodule.add_mem _ ha hb
  | smul c A _ ha =>
    have e : f.mapMatrix (c • A) = f c • f.mapMatrix A := by
      ext i j
      simp [RingHom.mapMatrix_apply, smul_eq_mul]
    rw [e]; exact Submodule.smul_mem _ _ ha

theorem lift_spans (f : F →+* K) (h : words S k = ⊤) : words (liftSet f S) k = ⊤ := by
  apply full_of_units
  intro i j
  have hm : Matrix.single i j (1 : F) ∈ words S k := by rw [h]; trivial
  simpa only [RingHom.mapMatrix_apply, Matrix.map_single, map_one] using lift_word f hm

theorem lift_generates [NeZero n] (f : F →+* K) (hg : Algebra.adjoin F S = ⊤) :
    Algebra.adjoin K (liftSet f S) = ⊤ :=
  generates_of_top (lift_spans f (quadratic_bound hg))

theorem descend_word (f : F →+* K) (w : List (Mat K n)) (h : ∀ A ∈ w, A ∈ liftSet f S) :
    ∃ v : List (Mat F n), (∀ A ∈ v, A ∈ S) ∧ v.map f.mapMatrix = w := by
  induction w with
  | nil => exact ⟨[], by simp⟩
  | cons A w ih =>
    obtain ⟨B, hb, rfl⟩ := h A List.mem_cons_self
    obtain ⟨v, hv, rfl⟩ := ih fun C hc => h C (List.mem_cons_of_mem _ hc)
    exact ⟨B :: v, by simp [hb]; exact hv⟩

theorem Invisible.lift (h : Invisible S k T) (f : F →+* K) :
    Invisible (liftSet f S) k (f.mapMatrix T) := by
  intro A ha
  induction ha using Submodule.span_induction with
  | mem A ha =>
    obtain ⟨w, hw, hwk, rfl⟩ := ha
    obtain ⟨v, hv, rfl⟩ := descend_word f _ hw
    rw [List.length_map] at hwk
    rw [← map_list_prod, ← map_mul]
    have hh := congrArg f (h _ (prod_mem v hv hwk))
    simpa only [Matrix.trace, RingHom.mapMatrix_apply, map_sum, map_zero, Matrix.diag_apply, Matrix.map_apply] using hh
  | zero => simp
  | add A B _ _ ha hb => rw [add_mul, trace_add, ha, hb, zero_add]
  | smul c A _ ha => rw [smul_mul_assoc, trace_smul, ha, smul_zero]

theorem lift_nonzero (f : F →+* K) (ht : T ≠ 0) : f.mapMatrix T ≠ 0 := by
  intro h
  apply ht
  apply Matrix.map_injective f.injective
  change T.map f = Matrix.map 0 f
  rw [Matrix.map_zero _ (map_zero f)]
  exact h

theorem spans_iff_lift (f : F →+* K) : words S k = ⊤ ↔ words (liftSet f S) k = ⊤ := by
  refine ⟨lift_spans f, fun hh => ?_⟩
  by_contra h
  obtain ⟨T, ht, hi⟩ := exists_invisible h
  apply lift_nonzero f ht
  apply Matrix.ext_iff_trace_mul_left.mpr
  intro A
  rw [mul_zero, trace_zero]
  exact hi.lift f _ (by rw [hh]; trivial)

theorem rank_factorization (T : Mat F n) :
    ∃ (B : Matrix (Fin n) (Fin T.rank) F) (C : Matrix (Fin T.rank) (Fin n) F), T = B * C := by
  let U := LinearMap.range T.mulVecLin
  let b := Module.finBasis F U
  let u : Fin n → U := fun j => T.mulVecLin.rangeRestrict (Pi.single j 1)
  refine ⟨Matrix.of fun i k => (b k).val i, Matrix.of fun k j => b.repr (u j) k, ?_⟩
  ext i j
  have e := congrArg (fun z : U => z.val i) (b.sum_repr (u j))
  simp only [Submodule.coe_sum, Finset.sum_apply, Submodule.coe_smul_of_tower, Pi.smul_apply, smul_eq_mul] at e
  have hu : (u j).val i = T i j := congrFun (Matrix.mulVec_single_one T j) i
  rw [← hu, ← e, Matrix.mul_apply]
  exact Finset.sum_congr rfl fun a _ => mul_comm _ _

theorem rank_lift_le (f : F →+* K) (T : Mat F n) : (f.mapMatrix T).rank ≤ T.rank := by
  obtain ⟨B, C, h⟩ := rank_factorization T
  rw [RingHom.mapMatrix_apply, show T.map f = B.map f * C.map f by
    exact (congrArg (fun A => Matrix.map A f) h).trans Matrix.map_mul]
  exact (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_le_width _)

end MatrixLength

end
