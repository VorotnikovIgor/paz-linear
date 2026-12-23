module

import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
public import MatrixLength.Linear.Separation

@[expose] public section

/-! Irreducible representations over an algebraically closed field.
The source ring need not be an algebra over that field. -/

namespace SubspaceLength.Linear
open Module

variable {F R V : Type*} [Field F] [IsAlgClosed F] [Ring R]
  [AddCommGroup V] [Module F V] [FiniteDimensional F V]

/-- An irreducible subalgebra over an algebraically closed field is the full endomorphism algebra. -/
theorem subalgebra_eq_top_of_irreducible (A : Subalgebra F (Module.End F V))
    (hirr : ∀ U : Submodule F V, (∀ a : A, ∀ x ∈ U, a • x ∈ U) → U = ⊥ ∨ U = ⊤) :
    A = ⊤ := by
  classical
  cases subsingleton_or_nontrivial V with
  | inl hs =>
    apply top_unique
    intro f _
    rw [Subsingleton.elim f 0]
    exact A.zero_mem
  | inr hn =>
    have : IsSimpleModule A V := by
      apply (isSimpleModule_iff A V).mpr
      refine ⟨?_⟩
      intro U
      have h := hirr (U.restrictScalars F) (fun a _ hx => U.smul_mem a hx)
      rcases h with h | h
      · left
        apply Submodule.restrictScalars_injective F A V
        rwa [Submodule.restrictScalars_bot]
      · right
        apply Submodule.restrictScalars_injective F A V
        rwa [Submodule.restrictScalars_top]
    have scalar (g : Module.End A V) : ∃ c : F, ∀ x : V, g x = c • x := by
      let G : Module.End F V := g.restrictScalars F
      obtain ⟨c,hc⟩ := G.exists_eigenvalue
      have hstable : ∀ a : A, ∀ x ∈ G.eigenspace c, a • x ∈ G.eigenspace c := by
        intro a x hx
        have hx' : G x = c • x := Module.End.mem_eigenspace_iff.mp hx
        change g x = c • x at hx'
        apply Module.End.mem_eigenspace_iff.mpr
        change g (a • x) = c • (a • x)
        rw [map_smul, hx']
        exact map_smul (a : Module.End F V) c x
      have ht := (hirr _ hstable).resolve_left hc
      refine ⟨c,fun x => ?_⟩
      change G x = c • x
      apply Module.End.mem_eigenspace_iff.mp
      rw [ht]
      exact Submodule.mem_top
    apply top_unique
    intro f _
    let f' : Module.End (Module.End A V) V :=
      { toFun := f
        map_add' := map_add f
        map_smul' := by
          intro g x
          change f (g x) = g (f x)
          obtain ⟨c,hc⟩ := scalar g
          rw [hc, hc, map_smul] }
    have : Module.Finite (Module.End A V) V :=
      Module.Finite.of_restrictScalars_finite F _ _
    obtain ⟨a,ha⟩ := Module.Finite.toModuleEnd_moduleEnd_surjective (R := A) f'
    have he : f = (a : Module.End F V) :=
      LinearMap.ext fun x => (LinearMap.congr_fun ha x).symm
    rw [he]
    exact a.property

/-- For an irreducible action, the linear span of the image of a
unital ring homomorphism is the full endomorphism algebra. -/
theorem span_range_eq_top_of_irreducible (ρ : R →+* Module.End F V)
    (hirr : ∀ U : Submodule F V, (∀ a : R, ∀ x ∈ U, ρ a x ∈ U) → U = ⊥ ∨ U = ⊤) :
    Submodule.span F (Set.range ρ) = ⊤ := by
  have ht : Algebra.adjoin F (Set.range ρ) = ⊤ := by
    apply subalgebra_eq_top_of_irreducible
    intro U hu
    exact hirr U (fun a _ hx => hu ⟨ρ a, Algebra.subset_adjoin (Set.mem_range_self a)⟩ _ hx)
  have hl := Algebra.adjoin_eq_span F (Set.range ρ)
  rw [ht, MonoidHom.mclosure_range] at hl
  exact hl.symm

end SubspaceLength.Linear

/-! A simple subquotient of a ring action over an algebraically closed
field has a linearly spanning image, even without a base-field algebra
structure on the original ring. -/

namespace SubspaceLength.Linear

variable {F R V : Type*} [Field F] [Ring R] [AddCommGroup V] [Module F V]
  {ρ : R →+* Module.End F V} {U W : Submodule F V}

/-- Pull back invariant subspaces through the quotient map. -/
theorem irreducible_factorAction (hU : ActionStable ρ U) (hW : ActionStable ρ W)
    (hWU : W ≤ U) (hmax : ∀ Y : Submodule F V, ActionStable ρ Y → W ≤ Y → Y < U → Y = W)
    (P : Submodule F (U ⧸ W.comap U.subtype)) (hP : ActionStable (factorAction hU hW) P) :
    P = ⊥ ∨ P = ⊤ := by
  let Q := W.comap U.subtype
  let Y := (P.comap Q.mkQ).map U.subtype
  have mem (x : U) : (x : V) ∈ Y ↔ Submodule.Quotient.mk x ∈ P := by
    constructor
    · rintro ⟨y,hy,he⟩
      have h : y = x := Subtype.ext he
      subst y
      exact hy
    · intro hx
      exact ⟨x,hx,rfl⟩
  have hYU : Y ≤ U := by
    rintro _ ⟨x,_,rfl⟩
    exact x.property
  have hWY : W ≤ Y := by
    intro x hx
    let y : U := ⟨x,hWU hx⟩
    apply (mem y).mpr
    rw [(Submodule.Quotient.mk_eq_zero Q).mpr (show y ∈ Q from hx)]
    exact P.zero_mem
  have hY : ActionStable ρ Y := by
    intro a x hx
    let y : U := ⟨x,hYU hx⟩
    apply (mem ⟨ρ a x,hU a x y.property⟩).mpr
    exact hP a _ ((mem y).mp hx)
  rcases eq_or_lt_of_le hYU with he | hl
  · right
    apply top_unique
    rintro ⟨x⟩ _
    apply (mem x).mp
    rw [he]
    exact x.property
  · left
    apply eq_bot_iff.mpr
    rintro ⟨x⟩ hx
    have h := (mem x).mpr hx
    rw [hmax Y hY hWY hl] at h
    exact (Submodule.Quotient.mk_eq_zero Q).mpr h

theorem factorAction_span [IsAlgClosed F] [FiniteDimensional F V]
    (hU : ActionStable ρ U) (hW : ActionStable ρ W) (hWU : W ≤ U)
    (hmax : ∀ Y : Submodule F V, ActionStable ρ Y → W ≤ Y → Y < U → Y = W) :
    Submodule.span F (Set.range (factorAction hU hW)) = ⊤ :=
  span_range_eq_top_of_irreducible _ (irreducible_factorAction hU hW hWU hmax)

end SubspaceLength.Linear

/-! Two representations of the same ring, each spanning its full
endomorphism ring and with the same kernel, have the same degree.
The coefficient fields do not have to coincide. To eliminate a pivot
we use all products x_j r y_k - y_j r x_k at once. -/

namespace SubspaceLength.Linear

open Module

universe r u v w z

variable {R : Type r} [Ring R] {J : Type r}
    {F : Type u} [Field F] {B : Type v} [Ring B] [Algebra F B]
    {G : Type w} [Field G] {V : Type z} [AddCommGroup V] [Module G V]

private def slice (X Y : J → R) : J × J × R → R :=
  fun t => X t.1 * t.2.2 * Y t.2.1 - Y t.1 * t.2.2 * X t.2.1

private def slicing (F : Type u) [Field F] [Algebra F B]
    (f : R →+* B) (X : J → R) :
    (J → B) →ₗ[F] (J × J × R → B) where
  toFun Y t := f (X t.1) * f t.2.2 * Y t.2.1 - Y t.1 * f t.2.2 * f (X t.2.1)
  map_add' := by
    intro Y Z
    funext t
    simp only [Pi.add_apply, mul_add, add_mul, add_sub_add_comm]
  map_smul' := by
    intro c Y
    funext t
    simp only [Pi.smul_apply, mul_smul_comm, smul_mul_assoc, smul_sub, RingHom.id_apply]

private theorem slicing_zero (f : R →+* B) (X : J → R) :
    slicing F f X (f ∘ X) = 0 := by
  funext t
  exact sub_self _

private theorem slicing_span (f : R →+* B) (X : J → R) (Y : R → J → R) :
    Submodule.span F (Set.range (fun i => f ∘ slice X (Y i))) =
      (Submodule.span F (Set.range (fun i => f ∘ Y i))).map (slicing F f X) := by
  rw [Submodule.map_span, ← Set.range_comp]
  congr 2
  funext i t
  simp only [Function.comp_apply, slice, map_sub, map_mul]
  rfl

private theorem slicing_kernel (g : R →+* Module.End G V)
    (hg : Submodule.span G (Set.range g) = ⊤) (X : J → R) (hx : g ∘ X ≠ 0) :
    LinearMap.ker (slicing G g X) ≤ Submodule.span G {g ∘ X} := by
  intro Y hy
  have ht (j k : J) (T : Module.End G V) :
      g (X j) * T * Y k = Y j * T * g (X k) := by
    have hT : T ∈ Submodule.span G (Set.range g) := by rw [hg]; trivial
    induction hT using Submodule.span_induction with
    | mem M hM =>
      obtain ⟨a,rfl⟩ := hM
      exact sub_eq_zero.mp (congrFun (LinearMap.mem_ker.mp hy) (j,k,a))
    | zero => simp
    | add M N _ _ hM hN => rw [mul_add, mul_add, add_mul, add_mul, hM, hN]
    | smul c M _ hM =>
      rw [mul_smul_comm, mul_smul_comm, smul_mul_assoc, smul_mul_assoc, hM]
  obtain ⟨j,u,hu⟩ : ∃ j u, g (X j) u ≠ 0 := by
    by_contra! he
    exact hx (funext fun j => LinearMap.ext (he j))
  obtain ⟨φ,hφ⟩ := Module.Projective.exists_dual_eq_one G hu
  refine Submodule.mem_span_singleton.mpr ⟨φ (Y j u), ?_⟩
  funext k
  apply LinearMap.ext
  intro v
  apply sub_eq_zero.mp
  apply (Module.forall_dual_apply_eq_zero_iff G _).mp
  intro ψ
  have he := congrArg (fun A : Module.End G V => φ (A v)) (ht j k (ψ.smulRight u))
  change φ (g (X j) (ψ (Y k v) • u)) = φ (Y j (ψ (g (X k) v) • u)) at he
  rw [map_smul, map_smul, map_smul, map_smul, hφ, smul_eq_mul, mul_one,
    smul_eq_mul, mul_comm] at he
  change ψ (φ (Y j u) • g (X k) v - Y k v) = 0
  rw [map_sub, map_smul, smul_eq_mul, he, sub_self]

private theorem slice_rank {D D' : Type*} [AddCommGroup D] [AddCommGroup D']
    [Module F D] [Module F D'] (U : Submodule F D) [FiniteDimensional F U]
    (T : D →ₗ[F] D') :
    finrank F (U.map T) + finrank F (U ⊓ LinearMap.ker T : Submodule F D) = finrank F U := by
  have hr := (T.comp U.subtype).finrank_range_add_finrank_ker
  rw [LinearMap.range_comp, Submodule.range_subtype, LinearMap.ker_comp,
    (Submodule.equivMapOfInjective U.subtype U.subtype_injective
      ((LinearMap.ker T).comap U.subtype)).finrank_eq, Submodule.map_comap_subtype] at hr
  exact hr

private theorem transfer_span_rank (f : R →+* B) (g : R →+* Module.End G V)
    (hg : Submodule.span G (Set.range g) = ⊤) (hker : ∀ a, f a = 0 → g a = 0)
    (d : ℕ) (X : R → J → R)
    (hF : FiniteDimensional F (Submodule.span F (Set.range (fun i => f ∘ X i))))
    (hG : FiniteDimensional G (Submodule.span G (Set.range (fun i => g ∘ X i))))
    (hd : finrank F (Submodule.span F (Set.range (fun i => f ∘ X i))) ≤ d) :
    finrank G (Submodule.span G (Set.range (fun i => g ∘ X i))) ≤ d := by
  induction d generalizing J X with
  | zero =>
    have hzero := Submodule.finrank_eq_zero.mp (Nat.eq_zero_of_le_zero hd)
    have hl : Submodule.span G (Set.range (fun i => g ∘ X i)) ≤ ⊥ := by
      apply Submodule.span_le.mpr
      rintro _ ⟨i,rfl⟩
      have hi : f ∘ X i ∈ Submodule.span F (Set.range (fun i => f ∘ X i)) :=
        Submodule.subset_span ⟨i,rfl⟩
      rw [hzero, Submodule.mem_bot] at hi
      exact (Submodule.mem_bot G).mpr (funext fun j => hker _ (congrFun hi j))
    rw [eq_bot_iff.mpr hl, finrank_bot]
  | succ d ih =>
    by_cases hz : ∀ i, g ∘ X i = 0
    · have hl : Submodule.span G (Set.range (fun i => g ∘ X i)) ≤ ⊥ := by
        apply Submodule.span_le.mpr
        rintro _ ⟨i,rfl⟩
        exact (Submodule.mem_bot G).mpr (hz i)
      rw [eq_bot_iff.mpr hl, finrank_bot]
      exact Nat.zero_le _
    obtain ⟨i,hi⟩ := not_forall.mp hz
    have hn : f ∘ X i ≠ 0 := fun he => hi (funext fun j => hker _ (congrFun he j))
    let U := Submodule.span F (Set.range (fun i => f ∘ X i))
    let W := Submodule.span G (Set.range (fun i => g ∘ X i))
    let T := slicing F f (X i)
    let P := slicing G g (X i)
    have hU : finrank F (U.map T) ≤ d := by
      have hle : Submodule.span F {f ∘ X i} ≤ U ⊓ LinearMap.ker T :=
        (Submodule.span_singleton_le_iff_mem _ _).mpr
          ⟨Submodule.subset_span ⟨i,rfl⟩, LinearMap.mem_ker.mpr (slicing_zero f _)⟩
      have hr := Submodule.finrank_mono hle
      rw [finrank_span_singleton hn] at hr
      have he := slice_rank U T
      change finrank F U ≤ d+1 at hd
      omega
    have hP : finrank G (W ⊓ LinearMap.ker P : Submodule G (J → Module.End G V)) ≤ 1 := by
      have he := Submodule.finrank_mono
        (show W ⊓ LinearMap.ker P ≤ Submodule.span G {g ∘ X i} from
          inf_le_right.trans (slicing_kernel g hg _ hi))
      rwa [finrank_span_singleton hi] at he
    have he := ih (fun a => slice (X i) (X a))
      (by rw [slicing_span]; infer_instance) (by rw [slicing_span]; infer_instance)
      (by rw [slicing_span]; exact hU)
    rw [slicing_span] at he
    change finrank G (W.map P) ≤ d at he
    change finrank G W ≤ d+1
    rw [← slice_rank W P]
    exact Nat.add_le_add he hP

private theorem singleton_span_rank (f : R →+* B) :
    finrank F (Submodule.span F (Set.range (fun i => f ∘ (fun _ : PUnit.{r+1} => i)))) =
      finrank F (Submodule.span F (Set.range f)) := by
  rw [← (LinearEquiv.funUnique PUnit.{r+1} F B).finrank_map_eq, Submodule.map_span,
    ← Set.range_comp]
  rfl

variable [FiniteDimensional G V]

/-- A dense representation factoring through the image of f cannot
have squared degree larger than the dimension of the span of that image.
No compatibility of the two fields is needed. -/
theorem degree_sq_le_span [FiniteDimensional F B] (f : R →+* B)
    (g : R →+* Module.End G V) (hg : Submodule.span G (Set.range g) = ⊤)
    (hker : ∀ a, f a = 0 → g a = 0) :
    finrank G V * finrank G V ≤ finrank F (Submodule.span F (Set.range f)) := by
  have h := transfer_span_rank f g hg hker _
    (fun i (_ : PUnit.{r+1}) => i) (F := F) (by infer_instance) (by infer_instance) le_rfl
  rw [singleton_span_rank, singleton_span_rank, hg, finrank_top] at h
  change finrank G (V →ₗ[G] V) ≤ _ at h
  rwa [Module.finrank_linearMap] at h

variable {W : Type v} [AddCommGroup W] [Module F W] [FiniteDimensional F W]

/-- The degree of a dense representation decreases under inclusion
of kernels. -/
theorem representation_degree_le (f : R →+* Module.End F W)
    (g : R →+* Module.End G V) (hg : Submodule.span G (Set.range g) = ⊤)
    (hker : ∀ a, f a = 0 → g a = 0) : finrank G V ≤ finrank F W := by
  have h := (degree_sq_le_span (F := F) f g hg hker).trans (Submodule.finrank_le _)
  change _ ≤ finrank F (W →ₗ[F] W) at h
  rw [Module.finrank_linearMap] at h
  exact le_of_not_gt fun hlt => (Nat.mul_lt_mul_of_lt_of_lt hlt hlt).not_ge h

/-- Equality of the two degrees from equality of kernels. -/
theorem representation_degree_eq (f : R →+* Module.End F W)
    (g : R →+* Module.End G V) (hf : Submodule.span F (Set.range f) = ⊤)
    (hg : Submodule.span G (Set.range g) = ⊤)
    (hker : ∀ a, f a = 0 ↔ g a = 0) : finrank F W = finrank G V :=
  le_antisymm (representation_degree_le g f hf (fun a => (hker a).mpr))
    (representation_degree_le f g hg (fun a => (hker a).mp))

end SubspaceLength.Linear

/-! Degrees of all simple factors of a ring action whose nonzero
operators generate the identity by sandwiches. This applies after a
field extension, with no scalar action assumed on the source ring. -/

namespace SubspaceLength.Linear
open Module

variable {F R V : Type*} [Field F] [Ring R] [AddCommGroup V] [Module F V]
  {ρ : R →+* Module.End F V} {U W X Y : Submodule F V} {q n D : ℕ}

/-- Every nonzero operator generates the identity by taking linear
combinations of two-sided multiples. -/
def SandwichFull (ρ : R →+* Module.End F V) : Prop :=
  ∀ r : R, ρ r ≠ 0 → (1 : Module.End F V) ∈
    Submodule.span F (Set.range (fun ab : R × R => ρ (ab.1*r*ab.2)))

/-- Vanishing on the factor means that the operator lowers U into W. -/
theorem factorAction_zero_iff (hU : ActionStable ρ U) (hW : ActionStable ρ W)
    (r : R) : factorAction hU hW r = 0 ↔ ∀ x ∈ U, ρ r x ∈ W := by
  constructor
  · intro he x hx
    have hz := factorAction_apply hU hW r ⟨x,hx⟩
    rw [he] at hz
    exact (Submodule.Quotient.mk_eq_zero (W.comap U.subtype)).mp hz.symm
  · intro h
    apply LinearMap.ext
    rintro ⟨x⟩
    change Submodule.Quotient.mk (⟨ρ r x,hU r x x.property⟩ : U) =
      (0 : U ⧸ W.comap U.subtype)
    exact (Submodule.Quotient.mk_eq_zero (W.comap U.subtype)).mpr (h x x.property)

/-- A nonzero factor retains the full kernel information. -/
theorem SandwichFull.factor_kernel (hρ : SandwichFull ρ)
    (hU : ActionStable ρ U) (hW : ActionStable ρ W) (hWU : W < U) (r : R) :
    factorAction hU hW r = 0 ↔ ρ r = 0 := by
  rw [factorAction_zero_iff]
  constructor
  · intro hz
    by_contra hr
    apply hWU.not_ge
    intro x hx
    suffices h : (1 : Module.End F V) x ∈ W from h
    have hm := hρ r hr
    generalize he : (1 : Module.End F V) = T at hm ⊢
    clear he
    induction hm using Submodule.span_induction with
    | mem A hA =>
      obtain ⟨⟨a,b⟩,rfl⟩ := hA
      change ρ (a * r * b) x ∈ W
      rw [map_mul, map_mul]
      exact hW a _ (hz _ (hU b x hx))
    | zero => exact W.zero_mem
    | add A B _ _ hA hB => exact W.add_mem hA hB
    | smul c A _ hA => exact W.smul_mem c hA
  · intro hr x _
    rw [hr]
    exact W.zero_mem

variable [FiniteDimensional F V]

theorem factor_finrank_add (hWU : W ≤ U) :
    finrank F (U ⧸ W.comap U.subtype) + finrank F W = finrank F U := by
  have he := (W.comap U.subtype).finrank_quotient_add_finrank
  rwa [← Submodule.finrank_map_subtype_eq U (W.comap U.subtype),
    Submodule.map_comap_subtype, inf_eq_right.mpr hWU] at he

/-- Divisibility on each simple factor implies divisibility on the
whole space by induction along a maximal proper invariant subspace. -/
theorem dvd_finrank_of_dvd_factors (ρ : R →+* Module.End F V) {d : ℕ}
    (hd : ∀ U W : Submodule F V, ActionStable ρ U → ActionStable ρ W → W < U →
      (∀ Y : Submodule F V, ActionStable ρ Y → W ≤ Y → Y < U → Y = W) →
      d ∣ finrank F (U ⧸ W.comap U.subtype)) :
    d ∣ finrank F V := by
  suffices h : ∀ k : ℕ, ∀ U : Submodule F V, ActionStable ρ U →
      finrank F U ≤ k → d ∣ finrank F U by
    rw [← finrank_top F V]
    exact h _ ⊤ (fun _ _ _ => Submodule.mem_top) le_rfl
  intro k
  induction k with
  | zero =>
    intro U _ hU
    rw [Nat.eq_zero_of_le_zero hU]
    exact dvd_zero _
  | succ k ih =>
    intro U hu hdim
    by_cases hz : U = ⊥
    · rw [hz, finrank_bot]
      exact dvd_zero _
    obtain ⟨W,hw,hlt,hm⟩ := action_maximal_proper ρ hz
    have hl := Submodule.finrank_lt_finrank_of_lt hlt
    rw [← factor_finrank_add hlt.le]
    exact dvd_add (hd U W hu hw hlt hm) (ih W hw (by omega))

variable [IsAlgClosed F]

/-- Equality of all simple factor dimensions. -/
theorem SandwichFull.factor_eq (hρ : SandwichFull ρ)
    (hU : ActionStable ρ U) (hW : ActionStable ρ W) (hWU : W < U)
    (hmax : ∀ Z : Submodule F V, ActionStable ρ Z → W ≤ Z → Z < U → Z = W)
    (hX : ActionStable ρ X) (hY : ActionStable ρ Y) (hYX : Y < X)
    (hmax' : ∀ Z : Submodule F V, ActionStable ρ Z → Y ≤ Z → Z < X → Z = Y) :
    finrank F (U ⧸ W.comap U.subtype) = finrank F (X ⧸ Y.comap X.subtype) :=
  representation_degree_eq _ _ (factorAction_span hU hW hWU.le hmax)
    (factorAction_span hX hY hYX.le hmax') (fun r =>
      (hρ.factor_kernel hU hW hWU r).trans (hρ.factor_kernel hX hY hYX r).symm)

/-- Each simple factor has dimension dividing the total dimension. -/
theorem SandwichFull.factor_dvd (hρ : SandwichFull ρ)
    (hU : ActionStable ρ U) (hW : ActionStable ρ W) (hWU : W < U)
    (hmax : ∀ Z : Submodule F V, ActionStable ρ Z → W ≤ Z → Z < U → Z = W) :
    finrank F (U ⧸ W.comap U.subtype) ∣ finrank F V := by
  apply dvd_finrank_of_dvd_factors ρ
  intro X Y hX hY hYX hmax'
  exact dvd_of_eq (hρ.factor_eq hU hW hWU hmax hX hY hYX hmax')

/-- A prime divisor q of the total dimension can be removed when the
simple factor dimensions are all smaller than q. -/
theorem SandwichFull.small_factors (hρ : SandwichFull ρ) (hq : Nat.Prime q)
    (hdiv : q ∣ finrank F V) (hlt : finrank F V < q*n) (hD : D < q)
    (hd : ∀ U W : Submodule F V, ActionStable ρ U → ActionStable ρ W → W < U →
      (∀ Y : Submodule F V, ActionStable ρ Y → W ≤ Y → Y < U → Y = W) →
      finrank F (U ⧸ W.comap U.subtype) ≤ D) :
    SmallFactorsOn ρ ⊤ n := by
  intro U W _ hU hW hWU hmax
  let d := finrank F (U ⧸ W.comap U.subtype)
  have he : d + finrank F W = finrank F U := factor_finrank_add hWU.le
  have hl := Submodule.finrank_lt_finrank_of_lt hWU
  have hpos : 0 < d := by omega
  have hdq : d < q := (hd U W hU hW hWU hmax).trans_lt hD
  have hco : q.Coprime d := hq.coprime_iff_not_dvd.mpr (fun h => hdq.not_ge (Nat.le_of_dvd hpos h))
  have hm : q*d ∣ finrank F V :=
    hco.mul_dvd_of_dvd_of_dvd hdiv (hρ.factor_dvd hU hW hWU hmax)
  have htotal : 0 < finrank F V := lt_of_lt_of_le (by omega) U.finrank_le
  have hd' : d < n := Nat.lt_of_mul_lt_mul_left ((Nat.le_of_dvd htotal hm).trans_lt hlt)
  omega

end SubspaceLength.Linear

namespace SubspaceLength.Linear
open Module TensorProduct
open scoped Pointwise

universe w z
variable {F K R ι : Type*} [Field F] [Field K] [Ring R]
  {V : Type z} [AddCommGroup V] [Module F V] {n g q : ℕ}
  {ρ : R →+* Module.End F V} {a : ι → R} {A : ι → Mat K n}
  (Ω : Type w) [Field Ω] [Algebra F Ω]

/-- Scalar extension of a ring action, preserving composition. -/
noncomputable def extAction (ρ : R →+* Module.End F V) :
    R →+* Module.End Ω (Ω ⊗[F] V) :=
  (Module.End.baseChangeHom F Ω V).toRingHom.comp ρ

theorem extAction_apply (r : R) (b : Ω) (x : V) :
    extAction Ω ρ r (b ⊗ₜ[F] x) = b ⊗ₜ[F] ρ r x :=
  rfl

/-- The embedding of V in Ω ⊗ V admits an F-linear retraction. -/
theorem extAction_eq_zero_iff (r : R) : extAction Ω ρ r = 0 ↔ ρ r = 0 := by
  constructor
  · intro he
    obtain ⟨l,hl⟩ := (Algebra.linearMap F Ω).exists_leftInverse_of_injective
      (LinearMap.ker_eq_bot.mpr (algebraMap F Ω).injective)
    have h1 : l 1 = 1 := by
      have hm := DFunLike.congr_fun hl (1 : F)
      simpa only [LinearMap.comp_apply, Algebra.linearMap_apply, map_one, LinearMap.id_apply] using hm
    apply LinearMap.ext
    intro x
    have hx := extAction_apply (ρ := ρ) Ω r 1 x
    rw [he, LinearMap.zero_apply] at hx
    have ht := congrArg (l.rTensor V) hx
    rw [map_zero, LinearMap.rTensor_tmul, h1] at ht
    have hm := congrArg (TensorProduct.lid F V) ht
    rw [map_zero, TensorProduct.lid_tmul, one_smul] at hm
    exact hm.symm
  · intro he
    change Module.End.baseChangeHom F Ω V (ρ r) = 0
    rw [he, map_zero]

theorem SandwichFull.extend (h : SandwichFull ρ) : SandwichFull (extAction Ω ρ) := by
  intro r hr
  have hm := h r (mt (extAction_eq_zero_iff Ω r).mpr hr)
  let E := Module.End.baseChangeHom F Ω V
  rw [← map_one E]
  generalize he : (1 : Module.End F V) = T at hm ⊢
  clear he
  induction hm using Submodule.span_induction with
  | mem A hA =>
    obtain ⟨p,rfl⟩ := hA
    exact Submodule.subset_span (Set.mem_range_self p)
  | zero => rw [map_zero]; exact Submodule.zero_mem _
  | add A B _ _ hA hB => rw [map_add]; exact Submodule.add_mem _ hA hB
  | smul c A _ hA =>
    rw [map_smul, ← IsScalarTower.algebraMap_smul Ω c]
    exact Submodule.smul_mem _ _ hA

theorem extAction_mem_adjoin (hgen : ∀ r : R, ρ r ∈ Algebra.adjoin F (Set.range (ρ ∘ a)))
    (r : R) : extAction Ω ρ r ∈ Algebra.adjoin Ω (Set.range (extAction Ω ρ ∘ a)) := by
  let E := Module.End.baseChangeHom F Ω V
  let D := Algebra.adjoin Ω (Set.range (extAction Ω ρ ∘ a))
  refine Algebra.adjoin_induction (p := fun T _ => E T ∈ D) ?_ ?_ ?_ ?_ (hgen r)
  · rintro _ ⟨i,rfl⟩
    exact Algebra.subset_adjoin (s := Set.range (extAction Ω ρ ∘ a)) (Set.mem_range_self i)
  · intro c
    rw [Algebra.algebraMap_eq_smul_one, map_smul, map_one, ← IsScalarTower.algebraMap_smul Ω c]
    exact D.toSubmodule.smul_mem _ D.one_mem
  · intro A B _ _ hA hB
    rw [map_add]
    exact D.add_mem hA hB
  · intro A B _ _ hA hB
    rw [map_mul]
    exact D.mul_mem hA hB

/-- A nonzero sandwich-full action is detected by any simple quotient. -/
theorem SandwichFull.zero_of_small_factors [FiniteDimensional F V]
    (h : SandwichFull ρ) (hh : SmallFactorsOn ρ ⊤ n) {s : R}
    (hs : ∀ (B : Type z) [Ring B] [Algebra F B] [FiniteDimensional F B]
      (f : R →+* B), finrank F B < n*n → f s = 0) :
    ρ s = 0 := by
  let U : Submodule F V := ⊤
  by_cases hu : U = ⊥
  · apply LinearMap.ext
    intro x
    have hx : x ∈ U := Submodule.mem_top
    rw [hu, Submodule.mem_bot] at hx
    rw [hx, map_zero, LinearMap.zero_apply]
  obtain ⟨W,hw,hwu,hmax⟩ := action_maximal_proper ρ hu
  have hU : ActionStable ρ U := fun _ _ _ => Submodule.mem_top
  have hl := hh U W le_rfl hU hw hwu hmax
  have hd : finrank F (U ⧸ W.comap U.subtype) < n := by
    have := factor_finrank_add hwu.le
    omega
  apply (h.factor_kernel hU hw hwu s).mp
  apply hs _ (factorAction hU hw)
  change finrank F ((U ⧸ W.comap U.subtype) →ₗ[F] (U ⧸ W.comap U.subtype)) < n*n
  rw [Module.finrank_linearMap]
  exact Nat.mul_lt_mul_of_lt_of_lt hd hd

end SubspaceLength.Linear
