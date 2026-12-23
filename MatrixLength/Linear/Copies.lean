module

public import Mathlib.LinearAlgebra.TensorProduct.Pi
public import MatrixLength.Linear.Blocks

@[expose] public section

namespace SubspaceLength.Linear
open Module Maximum TensorProduct

variable {K F V W Λ : Type*} [Field K] [Field F] [Algebra K F]
  [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
  {J : Type} [Fintype J] [Fintype Λ]

namespace Maximum

/-- The block pencil evaluated in the original vector spaces. -/
def baseBlow (A : Λ → V →ₗ[K] W) (x : Λ × J × J → K) :
    (J → V) →ₗ[K] (J → W) where
  toFun v i := ∑ j, ∑ l, x (l,i,j) • A l (v j)
  map_add' v w := by
    funext i
    simp [smul_add, Finset.sum_add_distrib]
  map_smul' c v := by
    funext i
    simp only [Pi.smul_apply, map_smul, RingHom.id_apply, Finset.smul_sum]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => smul_comm _ _ _

theorem baseBlow_apply (A : Λ → V →ₗ[K] W) (x : Λ × J × J → K)
    (v : J → V) (i : J) :
    baseBlow A x v i = ∑ j, ∑ l, x (l,i,j) • A l (v j) := rfl

variable [DecidableEq J]

def blockCoeff (A : Λ → V →ₗ[K] W) (s : Λ × J × J) :
    (J → V) →ₗ[K] (J → W) :=
  Maximum.insert (A s.1) s.2.1 s.2.2

theorem baseBlow_eq_sum (A : Λ → V →ₗ[K] W) (x : Λ × J × J → K) :
    baseBlow A x = ∑ s, x s • blockCoeff A s := by
  apply LinearMap.ext
  intro v
  funext i
  rw [baseBlow_apply, LinearMap.sum_apply, Finset.sum_apply,
    Fintype.sum_prod_type, Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro l _
  symm
  rw [Fintype.sum_prod_type, Finset.sum_eq_single i]
  · simp [blockCoeff, Maximum.insert]
  · intro j _ hji
    simp [blockCoeff, Maximum.insert, hji.symm]
  · simp

end Maximum

namespace Affine

/-- The system (z,u) ↦ z + T u with fixed coordinate constraints. -/
def pairMap (Z : Submodule K W) (C : Submodule K V)
    (A : Λ → V →ₗ[K] W) (x : Λ × J × J → K) :
    (copies J Z × copies J C) →ₗ[K] (J → W) :=
  (copies J Z).subtype.coprod ((baseBlow A x).comp (copies J C).subtype)

end Affine

/-- Scalar extension commutes with a finite collection of copies. -/
noncomputable def copiesEquiv (K F V : Type*) [Field K] [Field F] [Algebra K F]
    [AddCommGroup V] [Module K V] (J : Type) [Fintype J] :
    (F ⊗[K] (J → V)) ≃ₗ[F] (J → F ⊗[K] V) := by
  classical
  exact TensorProduct.piRight K F F (fun _ : J => V)

theorem copiesEquiv_tmul (a : F) (v : J → V) :
    copiesEquiv K F V J (a ⊗ₜ[K] v) = fun j => a ⊗ₜ[K] v j := rfl

theorem copiesEquiv_proj (z : F ⊗[K] (J → V)) (i : J) :
    copiesEquiv K F V J z i = (LinearMap.proj i : (J → V) →ₗ[K] V).baseChange F z := by
  induction z using TensorProduct.inductionOn with
  | tmul a v => rfl
  | add a b ha hb => rw [map_add,Pi.add_apply,ha,hb,map_add]

theorem copiesEquiv_submodule [FiniteDimensional K V] (F : Type*) [Field F] [Algebra K F]
    (J : Type) [Fintype J] (P : Submodule K V) :
    ((copies J P).baseChange F).map (copiesEquiv K F V J).toLinearMap = extCopies F J P := by
  apply Submodule.eq_of_le_of_finrank_le
  · rw [Submodule.map_le_iff_le_comap, Submodule.baseChange_le_iff_le_comap]
    intro x hx
    change copiesEquiv K F V J ((1 : F) ⊗ₜ[K] x) ∈ extCopies F J P
    rw [copiesEquiv_tmul]
    exact mem_copies.mpr fun j => Submodule.tmul_mem_baseChange_of_mem 1 (mem_copies.mp hx j)
  · rw [LinearEquiv.finrank_map_eq, dim_extCopies, finrank_extend, dim_copies]

variable [DecidableEq J]

omit [Fintype Λ] in
theorem copiesEquiv_blockCoeff (A : Λ → V →ₗ[K] W) (s : Λ × J × J)
    (z : F ⊗[K] (J → V)) :
    copiesEquiv K F W J ((blockCoeff A s).baseChange F z) =
      blockCoeff (fun l => (A l).baseChange F) s (copiesEquiv K F V J z) := by
  induction z using TensorProduct.inductionOn with
  | add a b ha hb => rw [map_add,map_add,ha,hb,map_add,map_add]
  | tmul a v =>
    rw [LinearMap.baseChange_tmul, copiesEquiv_tmul, copiesEquiv_tmul]
    funext i
    by_cases h : i = s.2.1
    · subst i; simp [blockCoeff,Maximum.insert]
    · simp [blockCoeff, Maximum.insert,h]

theorem copiesEquiv_blow (A : Λ → V →ₗ[K] W) (y : Λ × J × J → F)
    (z : F ⊗[K] (J → V)) :
    copiesEquiv K F W J ((∑ s, y s • (blockCoeff A s).baseChange F :
      (F ⊗[K] (J → V)) →ₗ[F] (F ⊗[K] (J → W))) z) =
    blow A y (copiesEquiv K F V J z) := by
  have he : blow A y = baseBlow (fun l => (A l).baseChange F) y := rfl
  rw [he, baseBlow_eq_sum, LinearMap.sum_apply, LinearMap.sum_apply, map_sum]
  apply Finset.sum_congr rfl
  intro s _
  rw [LinearMap.smul_apply, LinearMap.smul_apply, map_smul, copiesEquiv_blockCoeff]

end SubspaceLength.Linear

/-! Regularity makes it possible to correct each left multiplication
using only a fixed complement on the input side. -/
namespace SubspaceLength.Linear
open Maximum Module
open scoped Pointwise

variable {K : Type*} [Field K] {J Λ : Type} [Fintype J] [Fintype Λ]
  {n i k s t : ℕ} {S C : Submodule K (Mat K n)}
  {A : Λ → Mat K n} {X U W V Z : ℕ → Submodule K (Mat K n)}

theorem exists_rightBlock (ha : ∀ l, A l ∈ S) (x : Λ × J × J → K) :
    ∃ M : blocks J S, rightBlock M = baseBlow (fun a => LinearMap.mulRight K (A a)) x := by
  let M := Matrix.of fun (i j : J × Fin n) => (∑ l, x (l,j.1,i.1) • A l) i.2 j.2
  have hM : M ∈ blocks J S := fun i j => S.sum_mem fun l _ => S.smul_mem (x (l,j,i)) (ha l)
  refine ⟨⟨M,hM⟩,?_⟩
  apply LinearMap.ext
  intro v
  funext i
  rw [rightBlock_apply,baseBlow_apply]
  apply Finset.sum_congr rfl
  intro j _
  change v j * (∑ l, x (l,i,j) • A l) = ∑ l, x (l,i,j) • (v j * A l)
  rw [Matrix.mul_sum]
  simp only [Matrix.mul_smul]

theorem rightBlock_left (M : blocks J S) (a : Mat K n) (x : J → Mat K n) :
    rightBlock M (fun j => a * x j) = fun j => a * rightBlock M x j := by
  funext i
  simp only [rightBlock_apply, Matrix.mul_sum, Matrix.mul_assoc]

private theorem rightBlock_mem_cover (M : blocks J S) {P Q : Submodule K (Mat K n)} (hp : P * S ≤ Q)
    {x : J → Mat K n} (hx : x ∈ copies J P) : rightBlock M x ∈ copies J Q :=
  mem_copies.mpr fun _ => Q.sum_mem fun j _ => hp (Submodule.mul_mem_mul (mem_copies.mp hx j)
    (blockEntry j _ M).property)

theorem LeastChain.regular_cover (h : LeastChain S X U W V Z i k s)
    (ht : t < s-k+1) (hc : V t ⊔ C = V (t+1)) (M : blocks J S)
    (hm : RegularBlock (V t) (V (t+1)) (Z t) (rightBlock M)) :
    copies J (Z (t+1)) = copies J (Z t) ⊔ (copies J C).map (rightBlock M) := by
  let B := rightBlock M
  have hz : copies J (Z t) ≤ copies J (Z (t+1)) := fun _ hx =>
    mem_copies.mpr fun j => h.mono_Z (Nat.le_succ t) (mem_copies.mp hx j)
  have he : copies J (Z t) ⊓ (copies J (V (t+1))).map B = (copies J (V t)).map B := by
    apply le_antisymm
    · rintro _ ⟨hz, u, hu, rfl⟩
      exact ⟨u,hm.reflects _ hu hz,rfl⟩
    · rintro _ ⟨u,hu,rfl⟩
      exact ⟨rightBlock_mem_cover M (h.cut t).right hu,
        ⟨u,mem_copies.mpr fun j => h.mono_V (Nat.le_succ t) (mem_copies.mp hu j),rfl⟩⟩
  have hdim (P : Submodule K (Mat K n)) :
      finrank K ((copies J P).map B) = Fintype.card J * finrank K P := by
    rw [← (Submodule.equivMapOfInjective B hm.inj _).finrank_eq, dim_copies]
  have hinc : finrank K (V (t+1)) + finrank K (Z t) =
      finrank K (Z (t+1)) + finrank K (V t) := by
    have heq := h.equal_increments ht
    have htz := Submodule.finrank_mono (h.mono_Z (show t ≤ t+1 from Nat.le_succ t))
    have htv := Submodule.finrank_mono (h.mono_V (show t ≤ t+1 from Nat.le_succ t))
    omega
  have hl : copies J (Z t) ⊔ (copies J (V (t+1))).map B ≤ copies J (Z (t+1)) := by
    refine sup_le hz ?_
    rintro _ ⟨x,hx,rfl⟩
    exact rightBlock_mem_cover M (h.cut _).right hx
  have hh := Submodule.finrank_sup_add_finrank_inf_eq (copies J (Z t))
    ((copies J (V (t+1))).map B)
  rw [he,hdim,dim_copies,hdim,← Nat.mul_add, Nat.add_comm (finrank K (Z t)), hinc, Nat.mul_add] at hh
  have eq := Submodule.eq_of_le_of_finrank_le hl (by rw [dim_copies]; omega)
  have hle : (copies J (V t)).map B ≤ copies J (Z t) := he.ge.trans inf_le_left
  rw [← hc, copies_sup, Submodule.map_sup, ← sup_assoc, sup_eq_left.mpr hle] at eq
  exact eq.symm

omit [Fintype Λ] in
theorem LeastChain.regular_corrections (h : LeastChain S X U W V Z i k s)
    (ht : t < s-k+1) (hc : V t ⊔ C = V (t+1)) (M : blocks J S)
    (hm : RegularBlock (V t) (V (t+1)) (Z t) (rightBlock M)) (ha : ∀ l, A l ∈ S)
    {x : J → Mat K n} (hx : x ∈ copies J (X 0)) :
    ∃ z : List Λ → J → Mat K n, z [] = x ∧ (∀ w, z w ∈ copies J (Z t)) ∧
      ∀ a w, (fun j => A a * z w j) - z (a :: w) ∈ (copies J C).map (rightBlock M) := by
  have hz : X 0 ≤ Z t := (h.greatest.mono_X (Nat.zero_le i)).trans (h.cover_Z t)
  refine exists_corrections (L := fun a => mapCopies J (LinearMap.mulLeft K (A a))) ?_
    (mem_copies.mpr fun j => hz (mem_copies.mp hx j))
  intro a v hv
  rw [← h.regular_cover ht hc M hm]
  exact mem_copies.mpr fun j => h.step_Z ht (Submodule.mul_mem_mul (ha a) (mem_copies.mp hv j))

end SubspaceLength.Linear

/-! Each correction can travel at most two layers. On a farther
layer, taking the inverse of the full block therefore recovers the
uncorrected word. -/
namespace SubspaceLength.Linear
open Module Maximum

variable {K : Type*} [Field K] {J Λ : Type} [Fintype J]
  {n : ℕ} {P V V' C Z S : Submodule K (Mat K n)} {A : Λ → Mat K n}
  {f : List Λ →₀ K} {M : blocks J S}

structure LocalBlock (d : J → ℕ) (V V' Z : Submodule K (Mat K n))
    (T : Module.End K (J → Mat K n)) : Prop where
  forward : ∀ (u : J → Mat K n) (j : J),
    (∀ p, d p = d j ∨ d p+1 = d j → u p = 0) → T u j = 0
  backward : ∀ (u : J → Mat K n), u ∈ copies J V' → ∀ j,
    (∀ p, d p = d j ∨ d p+1 = d j → T u p ∈ Z) → u j ∈ V

variable {d : J → ℕ}

theorem LocalBlock.word (hl : LocalBlock d V V' Z (rightBlock M))
    (hi : Function.Injective (rightBlock M)) (hd : Disjoint V C) (hc : C ≤ V')
    {v : J → Mat K n} (hv : ∀ j, 0 < d j → rightBlock M v j = 0)
    {z : List Λ → J → Mat K n} (he : z [] = rightBlock M v)
    (hz : ∀ w, z w ∈ copies J Z)
    (hr : ∀ a w, (fun j => A a * z w j) - z (a :: w) ∈ (copies J C).map (rightBlock M))
    (w : List Λ) :
    ∀ j, 2*w.length < d j → z w j = 0 ∧
      ∀ y, rightBlock M y = z w → y j = Normal.eval A w * v j := by
  induction w with
  | nil =>
    intro j hj
    rw [he]
    refine ⟨hv j hj,fun y hy => ?_⟩
    rw [hi hy, Normal.eval, List.map_nil, List.prod_nil, one_mul]
  | cons a w ih =>
    obtain ⟨u,hu,heu⟩ := hr a w
    have hlocal (j : J) (hj : 2*w.length + 1 < d j) : u j = 0 := by
      apply Submodule.disjoint_def.mp hd _ _ (mem_copies.mp hu j)
      apply hl.backward u (mem_copies.mpr fun p => hc (mem_copies.mp hu p)) j
      intro p hp
      rw [heu, Pi.sub_apply]
      change A a * z w p - z (a :: w) p ∈ Z
      rw [(ih p (by omega)).1, mul_zero]
      exact Z.sub_mem Z.zero_mem (mem_copies.mp (hz _) p)
    intro j hj
    rw [List.length_cons] at hj
    constructor
    · have hu' := hl.forward u j (fun p hp => hlocal p (by omega))
      rw [heu, Pi.sub_apply, sub_eq_zero] at hu'
      change A a * z w j = z (a :: w) j at hu'
      rw [← hu', (ih j (by omega)).1, mul_zero]
    · intro y hy
      obtain ⟨b,hb⟩ := LinearMap.injective_iff_surjective.mp hi (z w)
      have hy' : y = (fun p => A a * b p) - u := by
        apply hi
        rw [hy, map_sub, rightBlock_left, hb, heu, sub_sub_cancel]
      rw [hy',Pi.sub_apply,hlocal j (by omega),sub_zero]
      change A a * b j = (A a * Normal.eval A w) * v j
      rw [(ih j (by omega)).2 b hb, mul_assoc]

theorem LocalBlock.output (hl : LocalBlock d V V' Z (rightBlock M))
    (hi : Function.Injective (rightBlock M)) (hd : Disjoint V C) (hc : C ≤ V')
    {v : J → Mat K n} (hv : ∀ j, 0 < d j → rightBlock M v j = 0)
    (hp : rightBlock M v ∈ copies J P)
    {z : List Λ → J → Mat K n} (he : z [] = rightBlock M v)
    (hz : ∀ w, z w ∈ copies J Z)
    (hr : ∀ a w, (fun j => A a * z w j) - z (a :: w) ∈ (copies J C).map (rightBlock M))
    (hf : BlockZero A P Z C V f (rightBlock M))
    (j : J) (hj : ∀ w ∈ f.support, 2*w.length < d j) :
    Finsupp.linearCombination K (Normal.eval A) f * v j ∈ V := by
  choose y hy using fun w => LinearMap.injective_iff_surjective.mp hi (z w)
  obtain ⟨b,hb,heb⟩ := hf z (he.symm ▸ hp) hz hr
  have hsum : (∑ w ∈ f.support, f w • y w) = b := by
    apply hi
    rw [map_sum, heb]
    apply Finset.sum_congr rfl
    intro w _
    rw [map_smul,hy]
    rfl
  have heq : Finsupp.linearCombination K (Normal.eval A) f * v j = b j := by
    rw [← hsum, Finsupp.linearCombination_apply, Finsupp.sum, Matrix.sum_mul, Finset.sum_apply]
    apply Finset.sum_congr rfl
    intro w hw
    rw [Pi.smul_apply, Matrix.smul_mul, (hl.word hi hd hc hv he hz hr w j (hj w hw)).2 _ (hy w)]
  rw [heq]
  exact mem_copies.mp hb j

end SubspaceLength.Linear

/-! The shifted generic pencil realizes the cut dimension and is invertible.
Over an infinite field, any finite family of such dimension requirements
can also be realized by one assignment of the coefficients in the field. -/

namespace SubspaceLength.Linear

open Module Maximum Matrix MvPolynomial TensorProduct

variable {K F V W Λ : Type*} [Field K] [Field F] [Algebra K F]
  [AddCommGroup V] [Module K V] [FiniteDimensional K V]
  [AddCommGroup W] [Module K W] [FiniteDimensional K W]
  [Fintype Λ] {q n : ℕ} {A : Λ → Mat K n} {S : Submodule K (Mat K n)}

omit [Fintype Λ] in
/-- The family obtained by taking a right multiplication modulo P spans
the compressed space used in the rank formula. -/
theorem span_cutArrow (ha : Submodule.span K (Set.range A) = S)
    (P R : Submodule K (Mat K n)) :
    Submodule.span K (Set.range (fun l => cutArrow P R (A l))) = cutSpace S P R := by
  rw [cutSpace, ← ha, Submodule.map_span, ← Set.range_comp]
  rfl

omit [Fintype Λ] in
private theorem mulRight_contains_id (ha : Submodule.span K (Set.range A) = S)
    (hs : (1 : Mat K n) ∈ S) :
    LinearMap.id ∈ Submodule.span K (Set.range (fun l => LinearMap.mulRight K (A l))) := by
  let μ : Mat K n →ₗ[K] Module.End K (Mat K n) :=
    { toFun := LinearMap.mulRight K
      map_add' := fun X Y => LinearMap.ext fun Z => mul_add Z X Y
      map_smul' := fun c X => LinearMap.ext fun Z => mul_smul_comm c Z X }
  have he : μ 1 = LinearMap.id := LinearMap.ext fun Z => mul_one Z
  change LinearMap.id ∈ Submodule.span K (Set.range (μ ∘ A))
  rw [Set.range_comp, ← Submodule.map_span, ha, ← he]
  exact ⟨1,hs,rfl⟩

private theorem inj_of_max_blocks {B : Λ → V →ₗ[K] V} {y : Λ × Fin q × Fin q → F}
    {L : Submodule K (V →ₗ[K] V)} (hL : LinearMap.id ∈ L)
    (ht : finrank F (LinearMap.range (blow B y)) = blockRank L q) :
    Function.Injective (blow B y) := by
  have hid : Legal L (LinearMap.id : (Fin q → V) →ₗ[K] (Fin q → V)) := by
    intro i j
    by_cases h : i = j
    · subst j
      convert hL using 1
      ext x; simp [coord]
    · convert L.zero_mem using 1
      ext x; simp [coord,h]
  have hl := finrank_le_blockRank hid
  rw [LinearMap.range_id, finrank_top, finrank_pi_fintype K (M := fun _ : Fin q => V)] at hl
  have hn := (blow B y).finrank_range_add_finrank_ker
  rw [ht, finrank_pi_fintype F (M := fun _ : Fin q => F ⊗[K] V)] at hn
  simp only [finrank_baseChange] at hn
  exact LinearMap.ker_eq_bot.mp (Submodule.finrank_eq_zero.mp (by omega))

variable [Infinite K]

theorem shift_mul_injective (ha : Submodule.span K (Set.range A) = S)
    (hs : (1 : Mat K n) ∈ S) (q : ℕ) :
    Function.Injective (blow (fun l => LinearMap.mulRight K (A l)) (Shift.entry K Λ q)) :=
  inj_of_max_blocks (mulRight_contains_id ha hs) (shift_rank_eq rfl q)

theorem shift_cut_dimension (ha : Submodule.span K (Set.range A) = S)
    (hs : (1 : Mat K n) ∈ S) (P R : Submodule K (Mat K n)) :
    ∃ N : ℕ, ∀ q ≥ N,
      CutDimension S P R (blow (fun l => LinearMap.mulRight K (A l)) (Shift.entry K Λ q)) := by
  obtain ⟨N,hN⟩ := cut_formula_eventual hs P R
  refine ⟨N, fun q hq => cutDimension_of_blow A _ ?_⟩
  rw [shift_rank_eq (span_cutArrow ha P R), Fintype.card_fin]
  exact hN q hq

omit [Infinite K] in
/-- One nonvanishing polynomial ensures that the specialized block
matrix has maximum rank. This also works when that rank is zero. -/
theorem Maximum.rank_condition {L : Submodule K (V →ₗ[K] W)} {B : Λ → V →ₗ[K] W}
    (hb : Submodule.span K (Set.range B) = L) (q : ℕ) :
    ∃ p : MvPolynomial (Λ × Fin q × Fin q) K, p ≠ 0 ∧
      ∀ x : Λ × Fin q × Fin q → K, eval x p ≠ 0 →
        finrank K (LinearMap.range (blow B x)) = blockRank L q := by
  classical
  let b := finBasis K V
  let c := finBasis K W
  let M := polynomialMatrix (Fin q) (LinearMap.toMatrix b c ∘ B)
  obtain ⟨P,hp,he⟩ := blockRank_attained L q
  obtain ⟨x,hx⟩ := toMatrix_of_legal b c hb hp
  have hM : (M.map (eval x)).rank = blockRank L q := by
    rw [← he, ← block_rank b c P, hx]
  obtain ⟨C₁,C₂,hc⟩ := identity_compression (M.map (eval x))
  let N := C₁.map (C (σ := Λ × Fin q × Fin q)) * M *
    C₂.map (C (σ := Λ × Fin q × Fin q))
  have hN (z : Λ × Fin q × Fin q → K) :
      eval z N.det = (C₁ * M.map (eval z) * C₂).det := by
    rw [show eval z N.det = (N.map (eval z)).det from RingHom.map_det _ _]
    have h₁ : (C₁.map (C (σ := Λ × Fin q × Fin q))).map (eval z) = C₁ := by ext; simp
    have h₂ : (C₂.map (C (σ := Λ × Fin q × Fin q))).map (eval z) = C₂ := by ext; simp
    unfold N
    rw [Matrix.map_mul, Matrix.map_mul, h₁, h₂]
  refine ⟨N.det, ?_, ?_⟩
  · intro hz
    have h := hN x
    rw [hz, map_zero, hc, det_one] at h
    exact zero_ne_one h
  · intro z hz
    rw [blow_rank b c]
    change (M.map (eval z)).rank = blockRank L q
    apply le_antisymm
    · obtain ⟨Q,hq,hQ⟩ := legal_of_eval b c hb z
      change LinearMap.toMatrix (productBasis (Fin q) b) (productBasis (Fin q) c) Q =
        M.map (eval z) at hQ
      rw [← hQ, block_rank]
      exact finrank_le_blockRank hq
    · rw [hN] at hz
      have h := rank_of_det_ne_zero hz
      rw [Fintype.card_fin] at h
      exact (h.trans hM).ge.trans ((rank_mul_le_left _ _).trans (rank_mul_le_right _ _))

/-- A common specialization over K for any finite list of pairs P,R.
The same assignment keeps the uncompressed map injective. -/
theorem simultaneous_cut_dimension {I : Type*} [Fintype I]
    (ha : Submodule.span K (Set.range A) = S) (hs : (1 : Mat K n) ∈ S)
    (P R : I → Submodule K (Mat K n)) :
    ∃ N : ℕ, ∀ q ≥ N, ∃ x : Λ × Fin q × Fin q → K,
      Function.Injective (blow (fun l => LinearMap.mulRight K (A l)) x) ∧
      ∀ i : I, CutDimension S (P i) (R i) (blow (fun l => LinearMap.mulRight K (A l)) x) := by
  classical
  choose N hN using fun i => cut_formula_eventual hs (P i) (R i)
  refine ⟨Finset.univ.sup N,fun q hq => ?_⟩
  obtain ⟨p,hp,hp'⟩ := rank_condition (B := fun l => LinearMap.mulRight K (A l)) rfl q
  choose f hf hf' using fun i => rank_condition (span_cutArrow ha (P i) (R i)) q
  have hn : p * ∏ i, f i ≠ 0 := mul_ne_zero hp (Finset.prod_ne_zero_iff.mpr fun i _ => hf i)
  obtain ⟨x,hx⟩ : ∃ x : Λ × Fin q × Fin q → K, eval x (p * ∏ i, f i) ≠ 0 := by
    by_contra! h
    exact hn (MvPolynomial.funext fun x => by rw [h, map_zero])
  rw [map_mul, map_prod, mul_ne_zero_iff, Finset.prod_ne_zero_iff] at hx
  refine ⟨x,inj_of_max_blocks (mulRight_contains_id ha hs) (hp' x hx.1),fun i => ?_⟩
  apply cutDimension_of_blow
  rw [hf' i x (hx.2 i (Finset.mem_univ i)), Fintype.card_fin]
  exact hN i q ((Finset.le_sup (f := N) (Finset.mem_univ i)).trans hq)

theorem base_cut_dimension (ha : Submodule.span K (Set.range A) = S)
    (hs : (1 : Mat K n) ∈ S) (P R : Submodule K (Mat K n)) :
    ∃ N : ℕ, ∀ q ≥ N, ∃ x : Λ × Fin q × Fin q → K,
      Function.Injective (blow (fun l => LinearMap.mulRight K (A l)) x) ∧
      CutDimension S P R (blow (fun l => LinearMap.mulRight K (A l)) x) := by
  obtain ⟨N,hN⟩ := simultaneous_cut_dimension ha hs (fun _ : Unit => P) (fun _ => R)
  refine ⟨N,fun q hq => ?_⟩
  obtain ⟨x,hi,hx⟩ := hN q hq
  exact ⟨x,hi,hx ()⟩

end SubspaceLength.Linear

/-! Passing from rank equality for a pencil at a K-point to a
regular transition on the original spaces. -/
namespace SubspaceLength.Linear
open Module Maximum TensorProduct

variable {K : Type*} [Field K] {J Λ : Type} [Fintype J] [Fintype Λ] {n i k s t : ℕ}
  {A : Λ → Mat K n} {S C : Submodule K (Mat K n)}
  {X U W V Z : ℕ → Submodule K (Mat K n)} {x : Λ × J × J → K}

def pureCopies (v : J → Mat K n) : J → K ⊗[K] Mat K n :=
  fun j => (1 : K) ⊗ₜ[K] v j

omit [Fintype J] in
theorem pureCopies_inj : Function.Injective (pureCopies (J := J) (K := K) (n := n)) := by
  intro a b he
  funext j
  simpa only [pureCopies, TensorProduct.lid_tmul, one_smul] using
    congrArg (TensorProduct.lid K (Mat K n)) (congrFun he j)

omit [Fintype J] in
theorem pureCopies_mem {v : J → Mat K n} {P : Submodule K (Mat K n)} :
    pureCopies v ∈ extCopies K J P ↔ v ∈ copies J P := by
  rw [mem_copies,mem_copies]
  refine ⟨fun h j => ?_,fun h j => Submodule.tmul_mem_baseChange_of_mem _ (h j)⟩
  have hh := h j
  rw [← ker_extend_mkQ, LinearMap.mem_ker, pureCopies, LinearMap.baseChange_tmul] at hh
  have he := congrArg (TensorProduct.lid K (Mat K n ⧸ P)) hh
  rw [map_zero, TensorProduct.lid_tmul, one_smul] at he
  exact (Submodule.Quotient.mk_eq_zero P).mp he

theorem pureCopies_blow (A : Λ → Mat K n) (x : Λ × J × J → K) (v : J → Mat K n) :
    pureCopies (baseBlow (fun l => LinearMap.mulRight K (A l)) x v) =
      blow (fun l => LinearMap.mulRight K (A l)) x (pureCopies v) := by
  funext i
  simp only [pureCopies, baseBlow_apply, blow_apply, TensorProduct.tmul_sum,
    TensorProduct.tmul_smul, LinearMap.baseChange_tmul]

theorem LeastChain.base_regular [Infinite K] (h : LeastChain S X U W V Z i k s)
    (ht : t < s-k+1) (ha : Submodule.span K (Set.range A) = S) :
    ∃ N : ℕ, ∀ q ≥ N, ∃ x : Λ × Fin q × Fin q → K,
      RegularBlock (V t) (V (t+1)) (Z t)
        (baseBlow (fun l => LinearMap.mulRight K (A l)) x) := by
  obtain ⟨N,hN⟩ := base_cut_dimension ha h.greatest.one (X i) (X (s+1))
  refine ⟨N,fun q hq => ?_⟩
  obtain ⟨y,hi,hr⟩ := hN q hq
  have hm (l : Λ) : A l ∈ S := ha ▸ Submodule.subset_span (Set.mem_range_self l)
  have he := ((h.optimal ht.le).exact_blow h.greatest.one hm hi hr).2
  refine ⟨y,?_,?_⟩
  · intro u v huv
    apply pureCopies_inj
    apply hi
    rw [← pureCopies_blow, ← pureCopies_blow, huv]
  · intro u hu hz
    apply pureCopies_mem.mp
    have hh := pureCopies_mem.mpr hz
    rw [pureCopies_blow] at hh
    have hu' := extCopies_mono K (Fin q) (h.cut (t+1)).inside (pureCopies_mem.mpr hu)
    obtain ⟨w,hw,hew⟩ := he.le (show _ ∈ _ ⊓ _ from ⟨hh,⟨_,hu',rfl⟩⟩)
    exact hi hew ▸ hw

omit [Fintype J] in
theorem RegularBlock.trivial {V V' Z : Submodule K (Mat K n)}
    {T : Module.End K (J → Mat K n)}
    (h : RegularBlock V V' Z T) (hd : Disjoint V C) (hc : C ≤ V')
    {u : J → Mat K n} (hu : u ∈ copies J C) (hz : T u ∈ copies J Z) : u = 0 := by
  have hv := h.reflects u (mem_copies.mpr fun j => hc (mem_copies.mp hu j)) hz
  exact funext fun j => Submodule.disjoint_def.mp hd _ (mem_copies.mp hv j) (mem_copies.mp hu j)

theorem RegularBlock.pair_inj {V V' Z : Submodule K (Mat K n)}
    {B : Λ → Module.End K (Mat K n)}
    (h : RegularBlock V V' Z (baseBlow B x)) (hd : Disjoint V C) (hc : C ≤ V') :
    Function.Injective (Affine.pairMap Z C B x) := by
  apply LinearMap.ker_eq_bot.mp
  rw [eq_bot_iff]
  rintro ⟨z,u⟩ he
  change z.val + baseBlow B x u.val = 0 at he
  have he' := eq_neg_of_add_eq_zero_right he
  have hu := h.trivial hd hc u.property (he'.symm ▸ (copies J Z).neg_mem z.property)
  rw [hu, map_zero, add_zero] at he
  exact Prod.ext (Subtype.ext he) (Subtype.ext hu)

end SubspaceLength.Linear
