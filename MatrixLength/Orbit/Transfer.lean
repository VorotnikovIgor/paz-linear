module

public import MatrixLength.Linear.Cyclic

@[expose] public section

namespace SubspaceLength.Linear.OrbitTransfer
open SubspaceLength.Linear.Normal
open scoped Pointwise

variable {K Ω ι : Type*} [Field K] [Field Ω] [Algebra K Ω]
  {n d N l p b : ℕ} {A : ι → Mat K n} {B : ι → Mat Ω d}
  {G : Fin N → Fin N → Mat K n}

noncomputable def rowEval (K : Type*) [Field K] {Ω : Type*} [Field Ω] [Algebra K Ω]
    (B : ι → Mat Ω d) {N : ℕ} : (Fin N → (List ι →₀ K)) →ₗ[K] (Fin N → Mat Ω d) :=
  LinearMap.pi (fun i => (Finsupp.linearCombination K (eval B)).comp (LinearMap.proj i))

def appendPrefix (u : List ι) : List ι ↪ List ι :=
  ⟨fun w => u ++ w, fun _ _ h => List.append_cancel_left h⟩

theorem rowEval_prefix (K : Type*) [Field K] {Ω : Type*} [Field Ω] [Algebra K Ω]
    (B : ι → Mat Ω d) {N : ℕ} (P : Fin N → (List ι →₀ K)) (u : List ι) :
    rowEval K B (fun i => (P i).embDomain (appendPrefix u)) =
      fun i => eval B u * rowEval K B P i := by
  funext i
  change Finsupp.linearCombination K (eval B) ((P i).embDomain (appendPrefix u)) =
    _ * Finsupp.linearCombination K (eval B) (P i)
  rw [Finsupp.linearCombination_apply, Finsupp.linearCombination_apply, Finsupp.sum_embDomain]
  simp only [Finsupp.sum,Finset.mul_sum,mul_smul_comm]
  apply Finset.sum_congr rfl
  intro w _
  exact congrArg (fun x : Mat Ω d => P i w • x) (eval_append B u w)

end SubspaceLength.Linear.OrbitTransfer

/-!
# Joint evaluations of short polynomials

Pairing the values on the original matrices and on the projected action
remembers their common polynomial representative. Its degree controls
the part of the orbit on which an original relation still vanishes.
-/

namespace SubspaceLength.Linear.OrbitTransfer
open scoped Pointwise

variable {K F V ι : Type*} [Field K] [Field F] [Algebra K F]
    [AddCommGroup V] [Module F V] [Module K V] [IsScalarTower K F V]
    {n l t c : ℕ} {A : ι → Mat K n} {Φ : ι → Module.End F V} {C : Submodule F V}

/-- Pairs of evaluations at the same free polynomial of degree at most l. -/
noncomputable def pairs (A : ι → Mat K n) (Φ : ι → Module.End F V) (l : ℕ) :
    Submodule K (Mat K n × Module.End F V) :=
  Submodule.span K ((fun w : List ι => (Normal.eval A w, (w.map Φ).prod)) '' {w | w.length ≤ l})

theorem pairs_poly {f : List ι →₀ K} (hl : ∀ w ∈ f.support, w.length ≤ l) :
    (Finsupp.linearCombination K (Normal.eval A) f,
      Finsupp.linearCombination K (fun w : List ι => (w.map Φ).prod) f) ∈ pairs A Φ l := by
  apply (Finsupp.mem_span_image_iff_linearCombination K).mpr
  refine ⟨f, (Finsupp.mem_supported K f).mpr (fun w hw => hl w hw), ?_⟩
  apply Prod.ext <;> simp only [Finsupp.linearCombination_apply, Finsupp.sum,
    Prod.fst_sum, Prod.snd_sum] <;> rfl

theorem pairs_mono (h : l ≤ t) : pairs A Φ l ≤ pairs A Φ t :=
  Submodule.span_mono (Set.image_mono (fun _ hw => Nat.le_trans hw h))

theorem pairs_mul {X Y : Mat K n × Module.End F V}
    (hx : X ∈ pairs A Φ l) (hy : Y ∈ pairs A Φ t) : X * Y ∈ pairs A Φ (l+t) := by
  suffices h : pairs A Φ l * pairs A Φ t ≤ pairs A Φ (l+t) from
    h (Submodule.mul_mem_mul hx hy)
  unfold pairs
  rw [Submodule.span_mul_span]
  apply Submodule.span_mono
  intro x hx
  obtain ⟨_,⟨u,hu,rfl⟩,_,⟨v,hv,rfl⟩,rfl⟩ := Set.mem_mul.mp hx
  exact ⟨u ++ v, (List.length_append (as := u) (bs := v)).le.trans (Nat.add_le_add hu hv),
    by simp only [Normal.eval_append, List.map_append, List.prod_append]; rfl⟩

theorem pairs_zero {M : Module.End F V}
    (hrel : ∀ f : List ι →₀ K, (∀ w ∈ f.support, w.length ≤ c) →
      Finsupp.linearCombination K (Normal.eval A) f = 0 → ∀ x ∈ C,
      (∑ w ∈ f.support, algebraMap K F (f w) • (w.map Φ).prod) x = 0)
    (hc : l+t ≤ c) (h : (0,M) ∈ pairs A Φ l) :
    ∀ x ∈ Cyclic.orbit Φ C t, M x = 0 := by
  obtain ⟨f, hf, he⟩ := (Finsupp.mem_span_image_iff_linearCombination K).mp h
  have h₁ := congrArg Prod.fst he
  have h₂ := congrArg Prod.snd he
  simp only [Finsupp.linearCombination_apply, Finsupp.sum, Prod.fst_sum] at h₁
  simp only [Finsupp.linearCombination_apply, Finsupp.sum, Prod.snd_sum] at h₂
  have hz := Cyclic.transfer (B := Φ) (C := C) (g := l) (d := t)
    (fun z hz => hrel z (fun w hw => (hz w hw).trans hc)) f
    (fun w hw => (Finsupp.mem_supported K f).mp hf hw) h₁
  simp only [IsScalarTower.algebraMap_smul F] at hz
  rw [← h₂]
  exact hz

end SubspaceLength.Linear.OrbitTransfer

namespace SubspaceLength.Linear.OrbitTransfer
open SubspaceLength.Linear.Normal
open scoped Pointwise

variable {K F Ω ι V : Type*} [Field K] [Field F] [Field Ω] [Algebra K F] [Algebra K Ω]
  [AddCommGroup V] [Module F V] {n d N l p b e m c t : ℕ}
  {A : ι → Mat K n} {B : ι → Mat Ω d} {Φ : ι → Module.End F V} {C : Submodule F V}
  {G : Fin N → Fin N → Mat K n} {H : Fin N → Fin N → Module.End F V}

section
variable [Module K V] [IsScalarTower K F V]

noncomputable def act (K : Type*) [Field K] [Algebra K F] [Module K V] [IsScalarTower K F V]
    (Φ : ι → Module.End F V) : (List ι →₀ K) →ₗ[K] Module.End F V :=
  Finsupp.linearCombination K (fun w => (w.map Φ).prod)

theorem act_prefix (u : List ι) (f : List ι →₀ K) :
    act K Φ (f.embDomain (appendPrefix u)) = (u.map Φ).prod * act K Φ f := by
  rw [act,Finsupp.linearCombination_apply,Finsupp.linearCombination_apply,Finsupp.sum_embDomain]
  simp only [Finsupp.sum,Finset.mul_sum,mul_smul_comm]
  apply Finset.sum_congr rfl
  intro w _
  change f w • ((u ++ w).map Φ).prod = _
  rw [List.map_append,List.prod_append]

theorem eval_pairs [LinearOrder ι] [Finite ι] {X : Mat K n}
    (Φ : ι → Module.End F V) (hx : X ∈ letters A ^ l) :
    ∃ M, (X,M) ∈ pairs A Φ l := by
  rw [span_normal] at hx
  obtain ⟨f,hf,rfl⟩ := (Finsupp.mem_span_image_iff_linearCombination K).mp hx
  refine ⟨_,pairs_poly (fun w hw => ?_)⟩
  exact (Finset.mem_filter.mp ((Finsupp.mem_supported K f).mp hf hw)).2

theorem pair_row (hGH : ∀ i j, (G i j,H i j) ∈ pairs A Φ p)
    {P : Fin N → (List ι →₀ K)} (hP : ∀ i w, w ∈ (P i).support → w.length ≤ l)
    (i : Fin N) :
    ((∑ j, rowEval K A P j * G j i), (∑ j, act K Φ (P j) * H j i)) ∈ pairs A Φ (l+p) := by
  have h := Submodule.sum_mem (pairs A Φ (l+p)) (t := Finset.univ)
    (fun j _ => pairs_mul (pairs_poly (A := A) (Φ := Φ) (f := P j) (hP j)) (hGH j i))
  convert h using 1
  apply Prod.ext <;> simp only [Prod.fst_sum, Prod.snd_sum] <;> rfl

/-- A pair of compatible evaluations for each entry of a row and of its
right product suffices for transfer. The two orbit levels are independent. -/
theorem pair_transfer {a k : ℕ} (ha : l+t+a ≤ c) (hk : l+p+k ≤ c)
    (hrel : ∀ f : List ι →₀ K, (∀ w ∈ f.support, w.length ≤ c) →
      Finsupp.linearCombination K (Normal.eval A) f = 0 →
      ∀ x ∈ C, (∑ w ∈ f.support, algebraMap K F (f w) • (w.map Φ).prod) x = 0)
    (hb : ∀ f : List ι →₀ K, (∑ w ∈ f.support, algebraMap K F (f w) • (w.map Φ).prod) = 0 →
      (∑ w ∈ f.support, algebraMap K Ω (f w) • (w.map B).prod) = 0)
    (hcov : ∀ x : Fin N → V, ∃ y : Fin N → V, (∀ i, y i ∈ Cyclic.orbit Φ C k) ∧
      ∀ i, x i - (∑ j, H i j (y j)) ∈ Cyclic.orbit Φ C a)
    {R : Fin N → (List ι →₀ K)}
    (hshort : ∀ i, (rowEval K A R i,act K Φ (R i)) ∈ pairs A Φ (l+t) ∧
      ∃ M, ((∑ j, rowEval K A R j * G j i),M) ∈ pairs A Φ (l+p) ∧
        ∀ y ∈ Cyclic.orbit Φ C k, (∑ j, act K Φ (R j) * H j i) y = M y)
    (hz : rowEval K A R = 0) : rowEval K B R = 0 := by
  classical
  have h₁ (i : Fin N) : ∀ x ∈ Cyclic.orbit Φ C a, act K Φ (R i) x = 0 := by
    have h := (hshort i).1
    rw [hz,Pi.zero_apply] at h
    exact pairs_zero hrel ha h
  have h₂ (i : Fin N) : ∀ y ∈ Cyclic.orbit Φ C k, (∑ j, act K Φ (R j) * H j i) y = 0 := by
    obtain ⟨M,hM,he⟩ := (hshort i).2
    simp only [hz,Pi.zero_apply,zero_mul,Finset.sum_const_zero] at hM
    exact fun y hy => (he y hy).trans (pairs_zero hrel hk hM y hy)
  have hr (x : Fin N → V) : ∑ i, act K Φ (R i) (x i) = 0 := by
    obtain ⟨y,hy,hxy⟩ := hcov x
    calc
      _ = ∑ i, ∑ j, act K Φ (R i) (H i j (y j)) := by
        apply Finset.sum_congr rfl
        intro i _
        have h := h₁ i _ (hxy i)
        rwa [map_sub,map_sum,sub_eq_zero] at h
      _ = 0 := by
        rw [Finset.sum_comm]
        apply Finset.sum_eq_zero
        exact fun j _ => by simpa only [LinearMap.sum_apply,mul_apply_eq_comp] using h₂ j _ (hy j)
  funext i
  have hzero : act K Φ (R i) = 0 := by
    apply LinearMap.ext
    intro x
    have h := hr (fun j => if j = i then x else 0)
    rw [Finset.sum_eq_single i] at h
    · simpa using h
    · intro j _ hj
      simp [hj]
    · simp
  have hz' := hb (R i) (by
    simpa only [act,Finsupp.linearCombination_apply,Finsupp.sum,
      IsScalarTower.algebraMap_smul F] using hzero)
  change Finsupp.linearCombination K (eval B) (R i) = 0
  simpa only [Finsupp.linearCombination_apply,Finsupp.sum,eval,
    IsScalarTower.algebraMap_smul Ω] using hz'

end

end SubspaceLength.Linear.OrbitTransfer

namespace SubspaceLength.Linear.OrbitTransfer
open SubspaceLength.Linear.Normal
open scoped Pointwise

variable {K F Ω ι V : Type*} [Field K] [Field F] [Field Ω] [Algebra K F] [Algebra K Ω]
  [AddCommGroup V] [Module F V] [Module K V] [IsScalarTower K F V]
  {n d N l p k e m c t : ℕ}
  {A : ι → Mat K n} {B : ι → Mat Ω d} {Φ : ι → Module.End F V} {C : Submodule F V}
  {G : Fin N → Fin N → Mat K n} {H : Fin N → Fin N → Module.End F V}

/-- An admissible row may have degree l+t. Its product with the common
polynomial matrix needs a representative of degree l+p on the k-th orbit. -/
noncomputable def iterRows (A : ι → Mat K n) (Φ : ι → Module.End F V) (C : Submodule F V)
    (G : Fin N → Fin N → Mat K n) (H : Fin N → Fin N → Module.End F V)
    (l p t k : ℕ) : Submodule K (Fin N → (List ι →₀ K)) where
  carrier := {R | (∀ i w, w ∈ (R i).support → w.length ≤ l+t) ∧
    ∀ i, ∃ M, ((∑ j, rowEval K A R j * G j i),M) ∈ pairs A Φ (l+p) ∧
      ∀ y ∈ Cyclic.orbit Φ C k, (∑ j, act K Φ (R j) * H j i) y = M y}
  zero_mem' := by
    refine ⟨by simp, fun i => ?_⟩
    simp only [Pi.zero_apply,map_zero,zero_mul,Finset.sum_const_zero]
    exact ⟨0,Submodule.zero_mem _,fun _ _ => rfl⟩
  add_mem' := by
    classical
    intro R S hr hs
    constructor
    · intro i w hw
      rcases Finset.mem_union.mp (Finsupp.support_add hw) with h | h
      · exact hr.1 i w h
      · exact hs.1 i w h
    intro i
    obtain ⟨M,hM,hm⟩ := hr.2 i
    obtain ⟨Z,hZ,hz⟩ := hs.2 i
    simp only [Pi.add_apply,map_add,add_mul,Finset.sum_add_distrib]
    exact ⟨M+Z,Submodule.add_mem _ hM hZ,fun y hy => by
      rw [LinearMap.add_apply,hm y hy,hz y hy,LinearMap.add_apply]⟩
  smul_mem' := by
    intro r R hr
    refine ⟨fun i w hw => hr.1 i w (Finsupp.support_smul hw), fun i => ?_⟩
    obtain ⟨M,hM,hm⟩ := hr.2 i
    simp only [Pi.smul_apply,map_smul,smul_mul_assoc,← Finset.smul_sum]
    exact ⟨r • M,Submodule.smul_mem _ r hM,fun y hy => by
      rw [LinearMap.smul_apply,hm y hy,LinearMap.smul_apply]⟩

theorem short_iterRows (hGH : ∀ i j, (G i j,H i j) ∈ pairs A Φ p)
    {R : Fin N → (List ι →₀ K)} (hR : ∀ i w, w ∈ (R i).support → w.length ≤ l) :
    R ∈ iterRows A Φ C G H l p t k :=
  ⟨fun i w hw => (hR i w hw).trans (Nat.le_add_right _ _),
    fun i => ⟨_,pair_row hGH hR i,fun _ _ => rfl⟩⟩

end SubspaceLength.Linear.OrbitTransfer
