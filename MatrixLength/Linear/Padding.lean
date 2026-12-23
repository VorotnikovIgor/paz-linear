module

public import MatrixLength.Linear.Copies

@[expose] public section

/-! Two-sided interpolation. Idempotents suffice on both sides of a
nonzero matrix, even in positive characteristic. -/
namespace SubspaceLength.Linear
open Matrix Module

variable {K J : Type*} [Field K] [Fintype J] [DecidableEq J] {n : ℕ}

theorem top_of_idempotents (U : Submodule K (Matrix J J K))
    (h : ∀ A : Matrix J J K, A * A = A → A ∈ U) : U = ⊤ := by
  have hs (i j : J) : Matrix.single i j (1 : K) ∈ U := by
    have h₀ := h (Matrix.single i i 1) (by rw [single_mul_single_same, one_mul])
    by_cases he : j = i
    · subst j
      exact h₀
    have h₁ := h (Matrix.single i i 1 + Matrix.single i j 1) (by
      rw [Matrix.add_mul, Matrix.mul_add, Matrix.mul_add, single_mul_single_same,
        single_mul_single_same, single_mul_single_of_ne _ _ _ _ he,
        single_mul_single_of_ne _ _ _ _ he, one_mul, add_zero, add_zero])
    simpa only [add_sub_cancel_left] using U.sub_mem h₁ h₀
  apply top_unique
  intro M _
  rw [matrix_eq_sum_single M]
  refine U.sum_mem fun i _ => U.sum_mem fun j _ => ?_
  simpa only [Matrix.smul_single, smul_eq_mul, mul_one] using U.smul_mem (M i j) (hs i j)

theorem top_of_sandwich {X : Mat K n} (hx : X ≠ 0) (V : Submodule K (Mat K n))
    (h : ∀ M : Mat K n, M*M = M → ∀ B : Mat K n, M*X*B ∈ V) : V = ⊤ := by
  have h' (M B : Mat K n) : M*X*B ∈ V := by
    let L := (LinearMap.mulRight K B).comp (LinearMap.mulRight K X)
    have hh := top_of_idempotents (V.comap L) (fun A ha => h A ha B)
    exact (show M ∈ V.comap L by rw [hh]; exact Submodule.mem_top)
  obtain ⟨a,b,hab⟩ : ∃ a b, X a b ≠ 0 := by
    by_contra! he
    exact hx (Matrix.ext he)
  apply top_unique
  intro Y _
  rw [matrix_eq_sum_single Y]
  refine V.sum_mem fun i _ => V.sum_mem fun j _ => ?_
  have hm := h' (Matrix.single i a (Y i j / X a b)) (Matrix.single b j 1)
  rwa [single_mul_mul_single, mul_one, div_mul_cancel₀ _ hab] at hm

theorem top_of_corners {X : Mat K n} (hx : X ≠ 0) (V : Submodule K (Mat K n))
    (a : J) (D : Matrix (J × Fin n) (J × Fin n) K) (hd : IsUnit D.det)
    (h : ∀ M : Mat K n, M*M = M → ∀ B : Matrix (J × Fin n) (J × Fin n) K, B*B = B →
      M * X * (D⁻¹ * B).submatrix (Prod.mk a) (Prod.mk a) ∈ V) : V = ⊤ := by
  apply top_of_sandwich hx
  intro M hm Y
  let L : Matrix (J × Fin n) (J × Fin n) K →ₗ[K] Mat K n :=
    { toFun := fun B => (D⁻¹ * B).submatrix (Prod.mk a) (Prod.mk a)
      map_add' := fun B C => by rw [Matrix.mul_add]; rfl
      map_smul' := fun c B => by rw [Matrix.mul_smul, RingHom.id_apply]; rfl }
  let U := V.comap ((LinearMap.mulLeft K (M * X)).comp L)
  have hu : U = ⊤ := top_of_idempotents _ (h M hm)
  let B : Matrix (J × Fin n) (J × Fin n) K := Matrix.of fun i j => Y i.2 j.2
  have hh : D * B ∈ U := by rw [hu]; exact Submodule.mem_top
  change M * X * (D⁻¹ * (D * B)).submatrix (Prod.mk a) (Prod.mk a) ∈ V at hh
  rw [Matrix.nonsing_inv_mul_cancel_left _ _ hd] at hh
  exact hh

end SubspaceLength.Linear

/-! Passing a certificate from sufficiently large prime sizes to all
block sizes. A regular complementary summand is used only to reach a
prime number of blocks. -/

namespace SubspaceLength.Linear
open Maximum

variable {K : Type*} [Field K] {n : ℕ} {J I Q Λ : Type}
  {V V' P Z C : Submodule K (Mat K n)}
  {A : Λ → Mat K n} {f : List Λ →₀ K}

namespace Padding

def coeff (e : Q ≃ J ⊕ I) (x : Λ × J × J → K) (y : Λ × I × I → K) :
    Λ × Q × Q → K := fun a =>
  match e a.2.1, e a.2.2 with
  | .inl i, .inl j => x (a.1,i,j)
  | .inr i, .inr j => y (a.1,i,j)
  | _, _ => 0

private def head (e : Q ≃ J ⊕ I) (u : Q → Mat K n) (i : J) := u (e.symm (.inl i))
private def tail (e : Q ≃ J ⊕ I) (u : Q → Mat K n) (i : I) := u (e.symm (.inr i))
private def push (e : Q ≃ J ⊕ I) (u : J → Mat K n) (i : Q) :=
  Sum.elim u 0 (e i)

omit [Field K] in
private theorem eq_of_parts (e : Q ≃ J ⊕ I) {u v : Q → Mat K n}
    (hl : head e u = head e v) (hr : tail e u = tail e v) : u = v := by
  funext i
  obtain ⟨a,rfl⟩ := e.symm.surjective i
  cases a with
  | inl j => exact congrFun hl j
  | inr j => exact congrFun hr j

private theorem mem_parts (e : Q ≃ J ⊕ I) {u : Q → Mat K n} :
    u ∈ copies Q V ↔ head e u ∈ copies J V ∧ tail e u ∈ copies I V := by
  simp only [mem_copies]
  constructor
  · intro h
    exact ⟨fun _ => h _,fun _ => h _⟩
  · rintro ⟨h₁,h₂⟩ i
    obtain ⟨a,rfl⟩ := e.symm.surjective i
    cases a with
    | inl j => exact h₁ j
    | inr j => exact h₂ j

private theorem head_push (e : Q ≃ J ⊕ I) (u : J → Mat K n) : head e (push e u) = u := by
  funext i
  simp [head,push]

private theorem tail_push (e : Q ≃ J ⊕ I) (u : J → Mat K n) : tail e (push e u) = 0 := by
  funext i
  simp [tail,push]

private theorem push_mem (e : Q ≃ J ⊕ I) {u : J → Mat K n} (hu : u ∈ copies J V) :
    push e u ∈ copies Q V := by
  rw [mem_parts e, head_push, tail_push]
  exact ⟨hu,Submodule.zero_mem _⟩

variable [Fintype Λ] [Fintype I] [Fintype J] [Fintype Q]
  {B : Λ → Module.End K (Mat K n)}
  {x : Λ × J × J → K} {y : Λ × I × I → K}

private theorem head_apply (e : Q ≃ J ⊕ I) (u : Q → Mat K n) :
    head e (baseBlow B (coeff e x y) u) = baseBlow B x (head e u) := by
  funext i
  unfold head
  rw [baseBlow_apply, ← Equiv.sum_comp e.symm, Fintype.sum_sum_type]
  simp [coeff,baseBlow_apply]

private theorem tail_apply (e : Q ≃ J ⊕ I) (u : Q → Mat K n) :
    tail e (baseBlow B (coeff e x y) u) = baseBlow B y (tail e u) := by
  funext i
  unfold tail
  rw [baseBlow_apply, ← Equiv.sum_comp e.symm, Fintype.sum_sum_type]
  simp [coeff,baseBlow_apply]

theorem regular (e : Q ≃ J ⊕ I) (hx : RegularBlock V V' Z (baseBlow B x))
    (hy : RegularBlock V V' Z (baseBlow B y)) :
    RegularBlock V V' Z (baseBlow B (coeff e x y)) := by
  constructor
  · intro u v he
    apply eq_of_parts e
    · apply hx.inj
      simpa only [head_apply] using congrArg (head e) he
    · apply hy.inj
      simpa only [tail_apply] using congrArg (tail e) he
  · intro u hu ht
    rw [mem_parts e] at hu ht ⊢
    rw [head_apply,tail_apply] at ht
    exact ⟨hx.reflects _ hu.1 ht.1,hy.reflects _ hu.2 ht.2⟩

private theorem push_apply (e : Q ≃ J ⊕ I) (u : J → Mat K n) :
    baseBlow B (coeff e x y) (push e u) = push e (baseBlow B x u) := by
  apply eq_of_parts e
  · rw [head_apply, head_push, head_push]
  · rw [tail_apply, tail_push, tail_push, map_zero]

/-- A corrected trajectory in the first summand is extended by zero
in the second summand. Only its first component is used at the end. -/
theorem descend (e : Q ≃ J ⊕ I) (hz : BlockZero A P Z C V f (baseBlow B (coeff e x y))) :
    BlockZero A P Z C V f (baseBlow B x) := by
  intro z hp hZ hR
  have hR' (a : Λ) (w : List Λ) :
      mapCopies Q (LinearMap.mulLeft K (A a)) (push e (z w)) - push e (z (a :: w)) ∈
        (copies Q C).map (baseBlow B (coeff e x y)) := by
    obtain ⟨u,hu,he⟩ := hR a w
    refine ⟨push e u,push_mem e hu,?_⟩
    rw [push_apply, he]
    funext i
    change push e _ i = A a * push e (z w) i - push e (z (a :: w)) i
    unfold push
    cases e i <;> simp [mapCopies]
  obtain ⟨u,hu,he⟩ := hz (fun w => push e (z w)) (push_mem e hp) (fun w => push_mem e (hZ w)) hR'
  refine ⟨head e u,((mem_parts e).mp hu).1,?_⟩
  rw [← head_apply (y := y), he]
  funext i
  simp [head,push,Finset.sum_apply]

end Padding

variable [Fintype Λ]

/-- The eventual regularity hypothesis supplies the complementary
summand, with no divisibility or positivity condition on the size J. -/
theorem padding_block_zero {B : Λ → Module.End K (Mat K n)}
    (hreg : ∃ N : ℕ, ∀ q ≥ N, ∃ x : Λ × Fin q × Fin q → K,
      RegularBlock V V' Z (baseBlow B x))
    (hzero : ∃ N : ℕ, ∀ q ≥ N, Nat.Prime q → ∀ x : Λ × Fin q × Fin q → K,
      RegularBlock V V' Z (baseBlow B x) → BlockZero A P Z C V f (baseBlow B x))
    {J : Type} [Fintype J] (x : Λ × J × J → K)
    (hx : RegularBlock V V' Z (baseBlow B x)) : BlockZero A P Z C V f (baseBlow B x) := by
  obtain ⟨N,hN⟩ := hreg
  obtain ⟨M,hM⟩ := hzero
  obtain ⟨q,hq,hprime⟩ := Nat.exists_infinite_primes (M+N+Fintype.card J)
  obtain ⟨y,hy⟩ := hN (q-Fintype.card J) (by omega)
  let e : Fin q ≃ J ⊕ Fin (q-Fintype.card J) := Fintype.equivOfCardEq (by
    rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_fin]
    omega)
  exact Padding.descend e (hM q (by omega) hprime _ (Padding.regular e hx hy))

end SubspaceLength.Linear

/-! A block substitution over a spanning family is an evaluation of
the right multiplication pencil, with the two block indices reversed. -/

namespace SubspaceLength.Linear
open Maximum

variable {K : Type*} [Field K] {n : ℕ} {Λ : Type} [Fintype Λ]
  {S P Z C V V' : Submodule K (Mat K n)}
  {A : Λ → Mat K n} {f : List Λ →₀ K}

theorem rightBlock_eq_baseBlow (hA : Submodule.span K (Set.range A) = S)
    {J : Type} [Fintype J] (M : blocks J S) :
    ∃ x : Λ × J × J → K,
      rightBlock M = baseBlow (fun a => LinearMap.mulRight K (A a)) x := by
  have hex (i j : J) : ∃ c : Λ → K, ∑ a, c a • A a = (blockEntry j i M).val := by
    apply (Submodule.mem_span_range_iff_exists_fun K).mp
    rw [hA]
    exact (blockEntry j i M).property
  choose c hc using hex
  refine ⟨fun t => c t.2.1 t.2.2 t.1,?_⟩
  apply LinearMap.ext
  intro u
  funext i
  rw [rightBlock_apply, baseBlow_apply]
  apply Finset.sum_congr rfl
  intro j _
  rw [← hc, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a _
  exact Matrix.mul_smul _ _ _

/-- A certificate at all large prime sizes gives one at every regular
right block over the whole letter space. -/
theorem padding_right_block (hA : Submodule.span K (Set.range A) = S)
    (hreg : ∃ N : ℕ, ∀ q ≥ N, ∃ x : Λ × Fin q × Fin q → K,
      RegularBlock V V' Z (baseBlow (fun a => LinearMap.mulRight K (A a)) x))
    (hzero : ∃ N : ℕ, ∀ q ≥ N, Nat.Prime q → ∀ x : Λ × Fin q × Fin q → K,
      RegularBlock V V' Z (baseBlow (fun a => LinearMap.mulRight K (A a)) x) →
      BlockZero A P Z C V f (baseBlow (fun a => LinearMap.mulRight K (A a)) x))
    {J : Type} [Fintype J] (M : blocks J S) (hm : RegularBlock V V' Z (rightBlock M)) :
    BlockZero A P Z C V f (rightBlock M) := by
  obtain ⟨x,hx⟩ := rightBlock_eq_baseBlow hA M
  rw [hx] at hm ⊢
  exact padding_block_zero hreg hzero x hm

end SubspaceLength.Linear
