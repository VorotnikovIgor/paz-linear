module

public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.LinearAlgebra.FreeModule.Finite.Matrix
public import MatrixLength.Linear.Words

@[expose] public section

/-! A simultaneous polynomial separator. Iteratively eliminating one direction in every
smaller algebra avoids the alternating polynomial and works in all
characteristics.  The separator is built entirely in the source ring. -/

namespace SubspaceLength.Linear

open Module

universe u v w z

variable {K : Type u} [Field K] {R : Type v} [Ring R] {n : ℕ}

private theorem sandwich_extract (i j : Fin n) (M : Mat K n) :
    (∑ k : Fin n, Matrix.single k i (1 : K) * M * Matrix.single j k (1 : K)) =
      M i j • (1 : Mat K n) := by
  ext a b
  rw [Matrix.sum_apply, Finset.sum_eq_single b]
  · by_cases h : a = b
    · subst a
      simp
    · rw [Matrix.mul_single_apply_same, Matrix.single_mul_apply_of_ne _ _ _ _ _ h]
      simp [h]
  · intro k _ hk
    exact Matrix.mul_single_apply_of_ne _ _ _ _ _ hk.symm _
  · simp

private theorem sandwich_lift (f : R →+* Mat K n) (hf : Function.Surjective f)
    (i j : Fin n) :
    ∃ a b : Fin n → R, ∀ y : R,
      f (∑ k, a k * y * b k) = f y i j • (1 : Mat K n) := by
  choose a ha using fun k : Fin n => hf (Matrix.single k i (1 : K))
  choose b hb using fun k : Fin n => hf (Matrix.single j k (1 : K))
  refine ⟨a,b,fun y => ?_⟩
  simp only [map_sum, map_mul, ha, hb, sandwich_extract]

/-- The map y ↦ φ(x)y − φ(y)x kills the pivot x.  If x is already
zero in the target then the entire map is zero there. -/
private theorem pivot_drop {F : Type w} [Field F] {B : Type z} [Ring B] [Algebra F B]
    [FiniteDimensional F B] (φ : B →ₗ[F] B) {U V : Submodule F B} {k : ℕ}
    (hU : finrank F U ≤ k+1) {x : B} (hx : x ∈ U)
    (hV : ∀ v ∈ V, ∃ y ∈ U, φ x * y - φ y * x = v) : finrank F V ≤ k := by
  by_cases hz : x = 0
  · have hv : V = ⊥ := by
      apply eq_bot_iff.mpr
      intro v hv
      obtain ⟨y, _, rfl⟩ := hV v hv
      simp [hz]
    rw [hv, finrank_bot]
    exact Nat.zero_le _
  let T : B →ₗ[F] B := LinearMap.mulLeft F (φ x) - (LinearMap.mulRight F x).comp φ
  let T' := T.comp U.subtype
  have hl : V ≤ LinearMap.range T' := by
    intro v hv
    obtain ⟨y, hy, he⟩ := hV v hv
    exact ⟨⟨y, hy⟩, he⟩
  have hp : finrank F (LinearMap.ker T') ≠ 0 := by
    intro h
    have hh : (⟨x,hx⟩ : U) ∈ LinearMap.ker T' := by
      change φ x * x - φ x * x = 0
      exact sub_self _
    rw [Submodule.finrank_eq_zero.mp h, Submodule.mem_bot] at hh
    exact hz (congrArg Subtype.val hh)
  have hr := T'.finrank_range_add_finrank_ker
  exact (Submodule.finrank_mono hl).trans (by omega)

private theorem separate_units (f : R →+* Mat K n) (hf : Function.Surjective f)
    (k : ℕ) (s : Finset (Fin n × Fin n)) (X : Fin n × Fin n → R)
    (hs : k < s.card) (hX : ∀ i ∈ s, f (X i) = Matrix.single i.1 i.2 (1 : K)) :
    ∃ (i : Fin n × Fin n) (p : R), f p = Matrix.single i.1 i.2 (1 : K) ∧
      ∀ (F : Type w) [Field F] (B : Type z) [Ring B] [Algebra F B] [FiniteDimensional F B]
        (g : R →+* B),
        finrank F (Submodule.span F ((g ∘ X) '' (s : Set _))) ≤ k → g p = 0 := by
  induction k generalizing s X with
  | zero =>
    obtain ⟨i,hi⟩ := Finset.card_pos.mp hs
    refine ⟨i, X i, hX i hi, ?_⟩
    intro F _ B _ _ _ g h
    have hm : g (X i) ∈ Submodule.span F ((g ∘ X) '' (s : Set _)) :=
      Submodule.subset_span ⟨i, hi, rfl⟩
    rw [Submodule.finrank_eq_zero.mp (Nat.eq_zero_of_le_zero h), Submodule.mem_bot] at hm
    exact hm
  | succ k ih =>
    obtain ⟨i,hi⟩ := Finset.card_pos.mp (show 0 < s.card by omega)
    obtain ⟨a,b,hφ⟩ := sandwich_lift f hf i.1 i.2
    let φ := fun y : R => ∑ l, a l * y * b l
    let X' := fun j => φ (X i) * X j - φ (X j) * X i
    have hs' : k < (s.erase i).card := by rw [Finset.card_erase_of_mem hi]; omega
    have hx' : ∀ j ∈ s.erase i, f (X' j) = Matrix.single j.1 j.2 (1 : K) := by
      intro j hj
      obtain ⟨hne, hmem⟩ := Finset.mem_erase.mp hj
      have hne' : ¬(j.1 = i.1 ∧ j.2 = i.2) := fun h => hne (Prod.ext h.1 h.2)
      simp [X', φ, map_mul, hφ, hX i hi, hX j hmem, hne']
    obtain ⟨j, p, he, hp⟩ := ih (s.erase i) X' hs' hx'
    refine ⟨j,p,he,?_⟩
    intro F _ B _ _ _ g h
    apply hp F B g
    let ψ : B →ₗ[F] B := ∑ l, (LinearMap.mulRight F (g (b l))).comp
      (LinearMap.mulLeft F (g (a l)))
    have hg : ∀ y, ψ (g y) = g (φ y) := by
      intro y
      simp only [ψ, φ, LinearMap.sum_apply, LinearMap.comp_apply,
        LinearMap.mulLeft_apply, LinearMap.mulRight_apply, map_sum, map_mul]
    let U := Submodule.span F ((g ∘ X) '' (s : Set _))
    have hx : g (X i) ∈ U := Submodule.subset_span ⟨i,hi,rfl⟩
    apply pivot_drop ψ h hx
    let T := LinearMap.mulLeft F (ψ (g (X i))) - (LinearMap.mulRight F (g (X i))).comp ψ
    suffices hh : Submodule.span F ((g ∘ X') '' (↑(s.erase i) : Set _)) ≤ U.map T by
      intro v hv
      exact Submodule.mem_map.mp (hh hv)
    apply Submodule.span_le.mpr
    rintro _ ⟨l,hl,rfl⟩
    refine Submodule.mem_map.mpr ⟨g (X l),
      Submodule.subset_span ⟨l, (Finset.mem_erase.mp hl).2, rfl⟩, ?_⟩
    change ψ (g (X i)) * g (X l) - ψ (g (X l)) * g (X i) = g (X' l)
    rw [hg, hg, ← map_mul, ← map_mul, ← map_sub]

/-- One lift of A that vanishes simultaneously in every target algebra
of dimension strictly less than n² over a field, even if that field is
larger than K. The maps to the targets need only be ring homomorphisms. -/
theorem separate_matrix (hn : 0 < n) (f : R →+* Mat K n)
    (hf : Function.Surjective f) (A : Mat K n) :
    ∃ p : R, f p = A ∧
      ∀ (F : Type w) [Field F] (B : Type z) [Ring B] [Algebra F B] [FiniteDimensional F B]
        (g : R →+* B), finrank F B < n*n → g p = 0 := by
  choose X hX using fun i : Fin n × Fin n => hf (Matrix.single i.1 i.2 (1 : K))
  have hc : n*n-1 < (Finset.univ : Finset (Fin n × Fin n)).card := by
    simp only [Finset.card_univ, Fintype.card_prod, Fintype.card_fin]
    exact Nat.sub_lt (Nat.mul_pos hn hn) Nat.one_pos
  obtain ⟨i,p,he,hp⟩ := separate_units.{u,v,w,z} f hf (n*n-1) Finset.univ X hc
    (fun i _ => hX i)
  obtain ⟨a,b,hφ⟩ := sandwich_lift f hf i.1 i.2
  obtain ⟨c,hc⟩ := hf A
  refine ⟨(∑ l, a l * p * b l) * c, ?_, ?_⟩
  · rw [map_mul, hφ, he, Matrix.single_apply_same, one_smul, one_mul, hc]
  · intro F _ B _ _ _ g hd
    have hzero := hp F B g ((Submodule.finrank_le _).trans (by omega))
    simp [map_sum, map_mul, hzero]

end SubspaceLength.Linear

/-! Passing a simultaneous separator through a finite-dimensional action
whose simple subquotients on the chosen invariant subspace are small. -/

namespace SubspaceLength.Linear

open Module

universe u v w z

variable {K : Type u} [Field K] {R : Type v} [Ring R] {n : ℕ}
    {F : Type w} [Field F] {V : Type z} [AddCommGroup V] [Module F V]

/-- Invariance under the image of a ring representation. -/
def ActionStable (ρ : R →+* Module.End F V) (U : Submodule F V) : Prop :=
  ∀ a : R, ∀ x ∈ U, ρ a x ∈ U

/-- Every simple subquotient within H has dimension strictly below n.
The representation itself may act on a larger ambient space. -/
def SmallFactorsOn (ρ : R →+* Module.End F V) (H : Submodule F V) (n : ℕ) : Prop :=
  ∀ U W : Submodule F V, U ≤ H → ActionStable ρ U → ActionStable ρ W → W < U →
    (∀ Y : Submodule F V, ActionStable ρ Y → W ≤ Y → Y < U → Y = W) →
    finrank F U < finrank F W + n

variable {ρ : R →+* Module.End F V} {U W H : Submodule F V}

/-- The action on an invariant subquotient. -/
noncomputable def factorAction (hU : ActionStable ρ U) (hW : ActionStable ρ W) :
    R →+* Module.End F (U ⧸ W.comap U.subtype) where
  toFun a := (W.comap U.subtype).mapQ (W.comap U.subtype)
    ((ρ a).restrict (fun x hx => hU a x hx)) (fun x hx => hW a x hx)
  map_zero' := by
    apply LinearMap.ext
    rintro ⟨x⟩
    change Submodule.Quotient.mk (⟨ρ 0 x, hU 0 x x.property⟩ : U) = 0
    have he : (⟨ρ 0 x, hU 0 x x.property⟩ : U) = 0 := by
      apply Subtype.ext
      change ρ 0 x = 0
      rw [map_zero]; rfl
    rw [he]; rfl
  map_one' := by
    apply LinearMap.ext
    rintro ⟨x⟩
    change Submodule.Quotient.mk (⟨ρ 1 x, hU 1 x x.property⟩ : U) =
      Submodule.Quotient.mk x
    apply congrArg
    apply Subtype.ext
    change ρ 1 x = x
    rw [map_one]; rfl
  map_add' a b := by
    apply LinearMap.ext
    rintro ⟨x⟩
    change Submodule.Quotient.mk (⟨ρ (a+b) x, hU _ x x.property⟩ : U) =
      Submodule.Quotient.mk ((⟨ρ a x, hU a x x.property⟩ : U) + ⟨ρ b x, hU b x x.property⟩)
    apply congrArg
    apply Subtype.ext
    change ρ (a+b) x = ρ a x + ρ b x
    rw [map_add]; rfl
  map_mul' a b := by
    apply LinearMap.ext
    rintro ⟨x⟩
    change Submodule.Quotient.mk (⟨ρ (a*b) x, hU _ x x.property⟩ : U) =
      Submodule.Quotient.mk (⟨ρ a (ρ b x), hU a _ (hU b x x.property)⟩ : U)
    apply congrArg
    apply Subtype.ext
    change ρ (a*b) x = ρ a (ρ b x)
    rw [map_mul]; rfl

theorem factorAction_apply (hU : ActionStable ρ U) (hW : ActionStable ρ W)
    (a : R) (x : U) :
    factorAction hU hW a (Submodule.Quotient.mk x) =
      Submodule.Quotient.mk (⟨ρ a x, hU a x x.property⟩ : U) := rfl

variable [FiniteDimensional F V]

theorem action_maximal_proper (ρ : R →+* Module.End F V)
    (hU : U ≠ ⊥) :
    ∃ W : Submodule F V, ActionStable ρ W ∧ W < U ∧
      ∀ Y : Submodule F V, ActionStable ρ Y → W ≤ Y → Y < U → Y = W := by
  classical
  let D := fun d : ℕ =>
    ∃ Y : Submodule F V, ActionStable ρ Y ∧ Y < U ∧ finrank F Y = d
  have hbot : ActionStable ρ ⊥ := by
    intro a x hx
    rw [Submodule.mem_bot] at hx ⊢
    rw [hx,map_zero]
  obtain ⟨W,hw,hlt,he⟩ := Nat.findGreatest_spec (P := D)
    (Submodule.finrank_le (⊥ : Submodule F V)) ⟨⊥, hbot, bot_lt_iff_ne_bot.mpr hU, rfl⟩
  refine ⟨W,hw,hlt,fun Y hy hwy hyu => ?_⟩
  symm
  apply Submodule.eq_of_le_of_finrank_le hwy
  rw [he]
  exact Nat.le_findGreatest (P := D) (Submodule.finrank_le Y) ⟨Y,hy,hyu,rfl⟩

private theorem lower_invariant (hU : ActionStable ρ U) (hW : ActionStable ρ W)
    (hle : W ≤ U) (hd : finrank F U < finrank F W + n)
    {p : R} (hp : ∀ (B : Type z) [Ring B] [Algebra F B] [FiniteDimensional F B]
      (g : R →+* B), finrank F B < n*n → g p = 0) :
    ∀ x ∈ U, ρ p x ∈ W := by
  let Q := W.comap U.subtype
  have hq : finrank F (U ⧸ Q) < n := by
    have he := Q.finrank_quotient_add_finrank
    rw [← Submodule.finrank_map_subtype_eq U Q, show Q.map U.subtype = W by
      rw [show Q = W.comap U.subtype from rfl, Submodule.map_comap_subtype,
        inf_eq_right.mpr hle]] at he
    omega
  have hb : finrank F (Module.End F (U ⧸ Q)) < n*n := by
    change finrank F ((U ⧸ Q) →ₗ[F] (U ⧸ Q)) < n*n
    rw [Module.finrank_linearMap]
    exact Nat.mul_lt_mul_of_lt_of_lt hq hq
  have hz := hp _ (factorAction hU hW) hb
  intro x hx
  have he := factorAction_apply hU hW p ⟨x,hx⟩
  rw [hz] at he
  exact (Submodule.Quotient.mk_eq_zero Q).mp he.symm

/-- A separator for small algebras annihilates the given subspace
after at most its dimension many iterations. -/
theorem SmallFactorsOn.power_zero (hs : SmallFactorsOn ρ H n) (hh : ActionStable ρ H)
    {p : R} (hp : ∀ (B : Type z) [Ring B] [Algebra F B] [FiniteDimensional F B]
      (g : R →+* B), finrank F B < n*n → g p = 0)
    (d : ℕ) (hd : finrank F H ≤ d) : ∀ x ∈ H, ρ (p^d) x = 0 := by
  suffices hw : ∀ U ≤ H, ActionStable ρ U → finrank F U ≤ d → ∀ x ∈ U, ρ (p^d) x = 0 from
    hw H le_rfl hh hd
  clear hd
  induction d with
  | zero =>
    intro U _ _ hu x hx
    rw [Submodule.finrank_eq_zero.mp (Nat.eq_zero_of_le_zero hu), Submodule.mem_bot] at hx
    rw [hx,map_zero]
  | succ d ih =>
    intro U hle hu hdim x hx
    by_cases hz : U = ⊥
    · rw [hz, Submodule.mem_bot] at hx
      rw [hx,map_zero]
    obtain ⟨W,hw,hlt,hm⟩ := action_maximal_proper ρ hz
    have hsmall := hs U W hle hu hw hlt hm
    have hdim' := Submodule.finrank_lt_finrank_of_lt hlt
    have hm' := lower_invariant hu hw hlt.le hsmall hp x hx
    rw [pow_succ,map_mul]
    exact ih W (hlt.le.trans hle) hw (by omega) _ hm'

/-- The requested element is constructed in R, independently of
coefficients in F. Taking R to be a free algebra gives a polynomial
over the original field even for representations over extensions. -/
theorem separate_small_factors (hn : 0 < n) (f : R →+* Mat K n)
    (hf : Function.Surjective f) (hs : SmallFactorsOn ρ H n) (hh : ActionStable ρ H)
    (A : Mat K n) : ∃ p : R, f p = A ∧ ∀ x ∈ H, ρ p x = 0 := by
  obtain ⟨p,he,hp⟩ := separate_matrix.{u,v,w,z} hn f hf 1
  obtain ⟨c,hc⟩ := hf A
  refine ⟨c * p^(finrank F H), ?_, ?_⟩
  · rw [map_mul, map_pow, he, one_pow, mul_one, hc]
  · intro x hx
    rw [map_mul]
    change ρ c (ρ (p^(finrank F H)) x) = 0
    rw [hs.power_zero hh (hp F) _ le_rfl x hx, map_zero]

end SubspaceLength.Linear

namespace SubspaceLength.Linear
open Module
open scoped Pointwise

universe u v w z

variable {K : Type u} [Field K] {n : ℕ} {ι : Type v} {A : ι → Mat K n}
    {F : Type*} [Field F] {V : Type*} [AddCommGroup V] [Module F V] [FiniteDimensional F V]

/-- A generating family evaluates the free algebra onto the full matrix algebra. -/
theorem free_surjective (hA : Generates (Submodule.span K (Set.range A))) :
    Function.Surjective (FreeAlgebra.lift K A) := by
  let f := FreeAlgebra.lift K A
  have hs : Submodule.span K (Set.range A) ≤ LinearMap.range f.toLinearMap := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    exact ⟨FreeAlgebra.ι K i, FreeAlgebra.lift_ι_apply (R := K) A i⟩
  have hpow (k : ℕ) :
      (Submodule.span K (Set.range A)) ^ k ≤ LinearMap.range f.toLinearMap := by
    induction k with
    | zero =>
      rw [pow_zero, Submodule.one_le]
      exact ⟨1, map_one f⟩
    | succ k ih =>
      rw [pow_succ]
      apply Submodule.mul_le.mpr
      intro X hX Y hY
      obtain ⟨x,rfl⟩ := ih hX
      obtain ⟨y,rfl⟩ := hs hY
      exact ⟨x*y, map_mul f x y⟩
  obtain ⟨k,hk⟩ := hA.2
  exact fun M => hpow k (show M ∈ (Submodule.span K (Set.range A)) ^ k by rw [hk]; trivial)

/-- The free polynomial represented by a finitely supported word sum. -/
noncomputable def wordPolynomial (f : List ι →₀ K) : FreeAlgebra K ι :=
  Finsupp.linearCombination K (fun w : List ι => (w.map (FreeAlgebra.ι K)).prod) f

theorem lift_wordPolynomial {T : Type*} [Ring T] [Algebra K T] (B : ι → T)
    (f : List ι →₀ K) :
    FreeAlgebra.lift K B (wordPolynomial f) =
      Finsupp.linearCombination K (fun w : List ι => (w.map B).prod) f := by
  rw [wordPolynomial, Finsupp.linearCombination_apply, Finsupp.linearCombination_apply,
    Finsupp.sum, Finsupp.sum, map_sum]
  apply Finset.sum_congr rfl
  intro w _
  rw [map_smul, map_list_prod, List.map_map]
  simp

private def positiveSpace (K : Type u) [Field K] (ι : Type v) :
    Submodule K (FreeAlgebra K ι) :=
  Submodule.span K ((fun w : List ι => (w.map (FreeAlgebra.ι K)).prod) ''
    {w : List ι | w ≠ []})

private theorem positive_letter (K : Type u) [Field K] (i : ι) :
    FreeAlgebra.ι K i ∈ positiveSpace K ι :=
  Submodule.subset_span ⟨[i], List.cons_ne_nil _ _, by simp⟩

private theorem positive_mul (p : FreeAlgebra K ι) :
    ∀ q ∈ positiveSpace K ι, q * p ∈ positiveSpace K ι := by
  induction p using FreeAlgebra.induction with
  | grade0 c =>
    intro q hq
    rw [← Algebra.commutes c q, ← Algebra.smul_def]
    exact Submodule.smul_mem _ _ hq
  | grade1 i =>
    intro q hq
    induction hq using Submodule.span_induction with
    | mem m hm =>
      obtain ⟨w,_,rfl⟩ := hm
      exact Submodule.subset_span ⟨w ++ [i], by simp, by simp⟩
    | zero => rw [zero_mul]; exact Submodule.zero_mem _
    | add a b _ _ ha hb => rw [add_mul]; exact Submodule.add_mem _ ha hb
    | smul c a _ ha => rw [smul_mul_assoc]; exact Submodule.smul_mem _ _ ha
  | mul a b ha hb =>
    intro q hq
    rw [← mul_assoc]
    exact hb _ (ha q hq)
  | add a b ha hb =>
    intro q hq
    rw [mul_add]
    exact Submodule.add_mem _ (ha q hq) (hb q hq)

private theorem mul_positive (p : FreeAlgebra K ι) :
    ∀ q ∈ positiveSpace K ι, p * q ∈ positiveSpace K ι := by
  induction p using FreeAlgebra.induction with
  | grade0 c =>
    intro q hq
    rw [← Algebra.smul_def]
    exact Submodule.smul_mem _ _ hq
  | grade1 i => exact fun q _ => positive_mul q _ (positive_letter K i)
  | mul a b ha hb =>
    intro q hq
    rw [mul_assoc]
    exact ha _ (hb q hq)
  | add a b ha hb =>
    intro q hq
    rw [add_mul]
    exact Submodule.add_mem _ (ha q hq) (hb q hq)

theorem positive_mul_letter (p : FreeAlgebra K ι) (x : ι) :
    ∃ f : List ι →₀ K, [] ∉ f.support ∧ wordPolynomial f = p * FreeAlgebra.ι K x := by
  obtain ⟨f,hf,he⟩ := (Finsupp.mem_span_image_iff_linearCombination K).mp
    (mul_positive p _ (positive_letter K x))
  exact ⟨f,fun h => (Finsupp.mem_supported K f).mp hf h rfl,he⟩

/-- One positive word sum over K works for every smaller target,
including targets over extension fields. -/
theorem separate_positive (hn : 0 < n) (hA : Generates (Submodule.span K (Set.range A)))
    (M : Mat K n) :
    ∃ f : List ι →₀ K, [] ∉ f.support ∧
      Finsupp.linearCombination K (fun w : List ι => (w.map A).prod) f = M ∧
      ∀ (L : Type w) [Field L] (B : Type z) [Ring B] [Algebra L B] [FiniteDimensional L B]
        (g : FreeAlgebra K ι →+* B), finrank L B < n*n → g (wordPolynomial f) = 0 := by
  let e := FreeAlgebra.lift K A
  obtain ⟨p,he,hp⟩ := separate_matrix.{u,max u v,w,z} hn e.toRingHom (free_surjective hA) M
  have hle : Submodule.span K (Set.range A) ≤ (positiveSpace K ι).map e.toLinearMap := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    exact ⟨FreeAlgebra.ι K i, positive_letter K i, FreeAlgebra.lift_ι_apply (R := K) A i⟩
  obtain ⟨q,hq,hqe⟩ := Submodule.mem_map.mp (hle hA.1)
  obtain ⟨f,hf,heq⟩ := (Finsupp.mem_span_image_iff_linearCombination K).mp (positive_mul p q hq)
  change wordPolynomial f = q * p at heq
  refine ⟨f, fun h => (Finsupp.mem_supported K f).mp hf h rfl, ?_, ?_⟩
  · change e q = 1 at hqe
    change e p = M at he
    rw [← lift_wordPolynomial, heq, map_mul, hqe, one_mul, he]
  · intro L _ B _ _ _ g hd
    rw [heq, map_mul, hp L B g hd, mul_zero]

end SubspaceLength.Linear
