module

public import MatrixLength.Linear.Normal
public import MatrixLength.Linear.Separation
public import MatrixLength.Linear.Twists

@[expose] public section

namespace SubspaceLength.Linear
open Module
open scoped Pointwise

universe w z
variable {F K ι : Type*} [Field F] [Field K]
  {V : Type z} [AddCommGroup V] [Module F V]
  {n g q h0 : ℕ} {B : ι → Module.End F V} {A : ι → Mat K n}
  {p : TwistData F q} {T : V →+ V} {C : Submodule F V}

namespace Cyclic

/-- The span of the images under all words of length at most d. -/
def orbit (B : ι → Module.End F V) (C : Submodule F V) (d : ℕ) : Submodule F V :=
  Submodule.span F {y | ∃ w : List ι, w.length ≤ d ∧ ∃ x ∈ C, (w.map B).prod x = y}

theorem word_mem {d : ℕ} {w : List ι} (hw : w.length ≤ d) {x : V} (hx : x ∈ C) :
    (w.map B).prod x ∈ orbit B C d :=
  Submodule.subset_span ⟨w,hw,x,hx,rfl⟩

theorem seed_le (B : ι → Module.End F V) (C : Submodule F V) (d : ℕ) :
    C ≤ orbit B C d :=
  fun _ hx => word_mem (w := []) (Nat.zero_le d) hx

theorem mono {d e : ℕ} (h : d ≤ e) : orbit B C d ≤ orbit B C e := by
  apply Submodule.span_le.mpr
  rintro _ ⟨w,hw,x,hx,rfl⟩
  exact word_mem (hw.trans h) hx

theorem step (i : ι) {d : ℕ} {x : V} (hx : x ∈ orbit B C d) :
    B i x ∈ orbit B C (d+1) := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨w,hw,x,hx,rfl⟩ := hx
    exact word_mem (B := B) (w := i :: w) (Nat.succ_le_succ hw) hx
  | zero => rw [map_zero]; exact Submodule.zero_mem _
  | add x y _ _ hx hy => rw [map_add]; exact Submodule.add_mem _ hx hy
  | smul c x _ hx => rw [map_smul]; exact Submodule.smul_mem _ _ hx

theorem twist_stable (h : Twisted p T) (hB : ∀ i x, T (B i x) = B i (T x))
    (hC : ∀ x ∈ C, T x ∈ C) (d : ℕ) : ∀ x ∈ orbit B C d, T x ∈ orbit B C d := by
  have comm (w : List ι) (x : V) : T ((w.map B).prod x) = (w.map B).prod (T x) := by
    induction w with
    | nil => rfl
    | cons i w ih =>
      simp only [List.map_cons, List.prod_cons, mul_apply_eq_comp, hB, ih]
  intro x hx
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨w,hw,x,hx,rfl⟩ := hx
    rw [comm]
    exact word_mem hw (hC x hx)
  | zero => rw [map_zero]; exact Submodule.zero_mem _
  | add x y _ _ hx hy => rw [map_add]; exact Submodule.add_mem _ hx hy
  | smul c x _ hx => rw [h.scalar]; exact Submodule.smul_mem _ _ hx

theorem plateau {d e : ℕ} (h : ∀ i x, x ∈ orbit B C d → B i x ∈ orbit B C d) :
    orbit B C e ≤ orbit B C d := by
  apply Submodule.span_le.mpr
  rintro _ ⟨w,hw,x,hx,rfl⟩
  clear hw
  change (w.map B).prod x ∈ orbit B C d
  induction w with
  | nil => exact seed_le B C d hx
  | cons i w ih => exact h i _ ih

private def suffix (u : List ι) : List ι ↪ List ι :=
  ⟨fun w => w ++ u, fun _ _ => List.append_cancel_right⟩

private theorem suffix_length (u : List ι) {f : List ι →₀ K}
    (hl : ∀ w ∈ f.support, w.length ≤ g) :
    ∀ w ∈ (f.embDomain (suffix u)).support, w.length ≤ g + u.length := by
  intro w hw
  rw [Finsupp.support_embDomain] at hw
  obtain ⟨v,hv,rfl⟩ := Finset.mem_map.mp hw
  change (v ++ u).length ≤ _
  rw [List.length_append]
  exact Nat.add_le_add_right (hl v hv) _

private theorem suffix_sum {R : Type*} [Ring R] [Algebra F R]
    (Z : ι → R) (φ : K → F) (f : List ι →₀ K) (u : List ι) :
    (∑ w ∈ (f.embDomain (suffix u)).support,
      φ ((f.embDomain (suffix u)) w) • (w.map Z).prod) =
      (∑ w ∈ f.support, φ (f w) • (w.map Z).prod) * (u.map Z).prod := by
  rw [Finsupp.support_embDomain, Finset.sum_map, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro w _
  rw [Finsupp.embDomain_apply_self, smul_mul_assoc]
  change φ (f w) • ((w ++ u).map Z).prod = _
  rw [List.map_append, List.prod_append]

private theorem suffix_relation {f : List ι →₀ K} (u : List ι)
    (he : Finsupp.linearCombination K (Normal.eval A) f = 0) :
    Finsupp.linearCombination K (Normal.eval A) (f.embDomain (suffix u)) = 0 := by
  rw [Finsupp.linearCombination_apply, Finsupp.sum] at he ⊢
  exact (suffix_sum A id f u).trans (by
    change (∑ w ∈ f.support, f w • Normal.eval A w) * (u.map A).prod = 0
    rw [he, zero_mul])

variable [Algebra K F]

/-- Transport short relations to the orbit by appending each seed
word on the right. The coefficient embedding is injective on words. -/
theorem transfer {d : ℕ}
    (hrel : ∀ f : List ι →₀ K, (∀ w ∈ f.support, w.length ≤ g+d) →
      Finsupp.linearCombination K (Normal.eval A) f = 0 →
      ∀ x ∈ C, (∑ w ∈ f.support, algebraMap K F (f w) • (w.map B).prod) x = 0)
    (f : List ι →₀ K) (hl : ∀ w ∈ f.support, w.length ≤ g)
    (he : Finsupp.linearCombination K (Normal.eval A) f = 0) :
    ∀ x ∈ orbit B C d, (∑ w ∈ f.support, algebraMap K F (f w) • (w.map B).prod) x = 0 := by
  intro x hx
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨u,hu,y,hy,rfl⟩ := hx
    have hz := hrel _ (fun w hw => (suffix_length u hl w hw).trans (by omega))
      (suffix_relation u he) y hy
    rw [suffix_sum, mul_apply_eq_comp] at hz
    exact hz
  | zero => rw [map_zero]
  | add x y _ _ hx hy => rw [map_add, hx, hy, add_zero]
  | smul c x _ hx => rw [map_smul, hx, smul_zero]

end Cyclic

end SubspaceLength.Linear

namespace SubspaceLength.Linear
open Module
open scoped Pointwise

universe u v w z
variable {K : Type u} [Field K] {ι : Type v} {n : ℕ} {A : ι → Mat K n}

/-- A positive power of a sum of nonempty words is again a sum of
nonempty words, as an identity in the free algebra. -/
theorem positive_word_power {s : List ι →₀ K} (hs : [] ∉ s.support) (hn : 0 < n) :
    ∃ f : List ι →₀ K, [] ∉ f.support ∧ wordPolynomial f = wordPolynomial s ^ n := by
  let mon := fun w : List ι => (w.map (FreeAlgebra.ι K)).prod
  let D := Submodule.span K (mon '' {w : List ι | w ≠ []})
  have hm : D * D ≤ D := by
    unfold D
    rw [Submodule.span_mul_span]
    apply Submodule.span_le.mpr
    intro x hx
    obtain ⟨_,⟨a,ha,rfl⟩,_,⟨b,_,rfl⟩,rfl⟩ := Set.mem_mul.mp hx
    change a ≠ [] at ha
    exact Submodule.subset_span ⟨a ++ b, by simp [ha], by simp [mon]⟩
  have hmem : wordPolynomial s ∈ D := by
    apply (Finsupp.mem_span_image_iff_linearCombination K).mpr
    refine ⟨s,(Finsupp.mem_supported K s).mpr ?_,rfl⟩
    rintro w hw he
    exact hs (he ▸ hw)
  have hpow : wordPolynomial s ^ n ∈ D := by
    induction n with
    | zero => omega
    | succ n ih =>
      by_cases h : n = 0
      · rw [h, zero_add, pow_one]; exact hmem
      rw [pow_succ]
      exact hm (Submodule.mul_mem_mul (ih (by omega)) hmem)
  obtain ⟨f,hf,he⟩ := (Finsupp.mem_span_image_iff_linearCombination K).mp hpow
  exact ⟨f,fun h => (Finsupp.mem_supported K f).mp hf h rfl,he⟩

/-- The two coefficient vectors are chosen before the extension field,
the prime, the representation and the seed. -/
theorem separate_power_words (hn : 0 < n) (hA : Generates (Submodule.span K (Set.range A)))
    (M : Mat K n) (hM : M*M = M) :
    ∃ s f : List ι →₀ K, [] ∉ f.support ∧ wordPolynomial f = wordPolynomial s ^ n ∧
      Finsupp.linearCombination K (Normal.eval A) f = M ∧
      ∀ (Ω : Type w) [Field Ω] (D : Type z) [Ring D] [Algebra Ω D] [FiniteDimensional Ω D]
        (φ : FreeAlgebra K ι →+* D), finrank Ω D < n*n → φ (wordPolynomial s) = 0 := by
  obtain ⟨s,hs,he,hsep⟩ := separate_positive.{u,v,w,z} hn hA M
  obtain ⟨f,hf,hpow⟩ := positive_word_power hs hn
  refine ⟨s,f,hf,hpow,?_,hsep⟩
  have hpowM : M ^ n = M := by
    have hp (i : ℕ) : M ^ (i+1) = M := by
      induction i with
      | zero => exact pow_one M
      | succ i ih => rw [pow_succ, ih, hM]
    have hv := hp (n-1)
    rwa [Nat.sub_add_cancel hn] at hv
  change Finsupp.linearCombination K (fun w : List ι => (w.map A).prod) f = M
  rw [← lift_wordPolynomial, hpow, map_pow, lift_wordPolynomial, he, hpowM]

variable {F : Type*} [Field F] [Algebra K F] {V : Type z} [AddCommGroup V] [Module F V]
  {H : Type*} [AddCommGroup H] [Module F H] [Module K H] [IsScalarTower K F H]
  {B : ι → Module.End F V} {π : H →ₗ[F] V} {L : Mat K n →ₐ[K] Module.End F H}
  {C₀ W : Submodule F H} {d g q h0 : ℕ}
  {p : TwistData F q} {T : V →+ V}

namespace Cyclic

theorem projected_word (hπB : ∀ i x, x ∈ W → B i (π x) = π (L (A i) x))
    (hshort : ∀ w : List ι, w.length < d → ∀ x ∈ C₀, L (Normal.eval A w) x ∈ W)
    {x : H} (hx : x ∈ C₀) (w : List ι) (hw : w.length ≤ d) :
    (w.map B).prod (π x) = π (L (Normal.eval A w) x) := by
  induction w with
  | nil =>
    change π x = π (L 1 x)
    rw [map_one]; rfl
  | cons i w ih =>
    rw [List.length_cons] at hw
    change B i ((w.map B).prod (π x)) = π (L (A i * Normal.eval A w) x)
    rw [ih (by omega), hπB _ _ (hshort w hw x hx), map_mul, mul_apply_eq_comp]

/-- The strict length inequality on representatives is intentional.
After the final letter the projection still computes the correct image. -/
theorem projected_relations (hπB : ∀ i x, x ∈ W → B i (π x) = π (L (A i) x))
    (hshort : ∀ w : List ι, w.length < d → ∀ x ∈ C₀, L (Normal.eval A w) x ∈ W)
    (f : List ι →₀ K) (hl : ∀ w ∈ f.support, w.length ≤ d)
    (he : Finsupp.linearCombination K (Normal.eval A) f = 0) :
    ∀ y ∈ C₀.map π, (∑ w ∈ f.support, algebraMap K F (f w) • (w.map B).prod) y = 0 := by
  rintro _ ⟨x,hx,rfl⟩
  rw [Finsupp.linearCombination_apply, Finsupp.sum] at he
  have hh := congrArg L he
  rw [map_sum, map_zero] at hh
  have hz := congrArg (fun M : Module.End F H => π (M x)) hh
  change π ((∑ w ∈ f.support, L (f w • Normal.eval A w)) x) = π ((0 : Module.End F H) x) at hz
  rw [LinearMap.sum_apply, map_sum, LinearMap.zero_apply, map_zero] at hz
  rw [LinearMap.sum_apply, ← hz]
  apply Finset.sum_congr rfl
  intro w hw
  rw [LinearMap.smul_apply, projected_word hπB hshort hx w (hl w hw), map_smul L,
    ← IsScalarTower.algebraMap_smul F (f w) (L (Normal.eval A w)), LinearMap.smul_apply, map_smul]

/-- Evaluate an equality of free polynomials without requiring a
pre-existing action of K on V. -/
theorem power_eval (B : ι → Module.End F V) {s f : List ι →₀ K}
    (he : wordPolynomial f = wordPolynomial s ^ n) :
    (∑ w ∈ f.support, algebraMap K F (f w) • (w.map B).prod) =
    (∑ w ∈ s.support, algebraMap K F (s w) • (w.map B).prod) ^ n := by
  let : Module K V := Module.compHom V (algebraMap K F)
  let : IsScalarTower K F V := IsScalarTower.of_algebraMap_smul fun _ _ => rfl
  have hh := congrArg (FreeAlgebra.lift K B) he
  rw [map_pow, lift_wordPolynomial, lift_wordPolynomial, Finsupp.linearCombination_apply,
    Finsupp.linearCombination_apply, Finsupp.sum, Finsupp.sum] at hh
  simp only [IsScalarTower.algebraMap_smul]
  exact hh

end Cyclic

end SubspaceLength.Linear
