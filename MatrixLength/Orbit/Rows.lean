module

public import MatrixLength.Linear.Cuts
public import MatrixLength.Orbit.Transfer

@[expose] public section

namespace SubspaceLength.Linear
open Module Maximum
open scoped Pointwise
variable {K : Type*} [Field K] {n N : ℕ}

noncomputable def rowMul (G : Fin N → Fin N → Mat K n) :
    Module.End K (Fin N → Mat K n) where
  toFun x j := ∑ i, x i * G i j
  map_add' x y := by ext j : 1; simp [add_mul, Finset.sum_add_distrib]
  map_smul' c x := by ext j : 1; simp [Finset.smul_sum]

noncomputable def rowKer (U : Submodule K (Mat K n))
    (G : Fin N → Fin N → Mat K n) : Submodule K (Fin N → Mat K n) :=
  copies (Fin N) U ⊓ (copies (Fin N) U).comap (rowMul G)

theorem mem_rowKer {U : Submodule K (Mat K n)}
    {G : Fin N → Fin N → Mat K n} {x : Fin N → Mat K n} :
    x ∈ rowKer U G ↔ (∀ i, x i ∈ U) ∧ (∀ j, ∑ i, x i * G i j ∈ U) :=
  and_congr mem_copies mem_copies

end SubspaceLength.Linear

namespace SubspaceLength.Linear
open Module Maximum
open scoped Pointwise
variable {K : Type*} [Field K] {n N h p t u l m ℓ : ℕ} {S : Submodule K (Mat K n)}

noncomputable def rowArrowAt (U P : Submodule K (Mat K n))
    (G : Fin N → Fin N → Mat K n) :
    (Fin N → U) →ₗ[K] (Fin N → (Mat K n ⧸ P)) where
  toFun x j := P.mkQ (∑ i, (x i).val * G i j)
  map_add' x y := by ext j : 1; simp only [Pi.add_apply, Submodule.coe_add, add_mul, Finset.sum_add_distrib, map_add]
  map_smul' c x := by ext j : 1; simp [Finset.smul_sum]

theorem rowArrowAt_apply (U P : Submodule K (Mat K n))
    (G : Fin N → Fin N → Mat K n) (x : Fin N → U) (j : Fin N) :
    rowArrowAt U P G x j = P.mkQ (∑ i, (x i).val * G i j) := rfl

noncomputable def rowKerAt (U P : Submodule K (Mat K n))
    (G : Fin N → Fin N → Mat K n) : Submodule K (Fin N → Mat K n) :=
  copies (Fin N) U ⊓ (copies (Fin N) P).comap (rowMul G)

theorem mem_rowKerAt {U P : Submodule K (Mat K n)}
    {G : Fin N → Fin N → Mat K n} {x : Fin N → Mat K n} :
    x ∈ rowKerAt U P G ↔ (∀ i, x i ∈ U) ∧ (∀ j, ∑ i, x i * G i j ∈ P) :=
  and_congr mem_copies mem_copies

/-- Rank-nullity for the compression, with the kernel in the ambient row space. -/
theorem finrank_rowKerAt (U P : Submodule K (Mat K n)) (G : Fin N → Fin N → Mat K n) :
    finrank K (rowKerAt U P G) + finrank K (LinearMap.range (rowArrowAt U P G)) =
      N * finrank K U := by
  let f : (Fin N → U) →ₗ[K] (Fin N → Mat K n) :=
    { toFun := fun x i => (x i).val
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hf : Function.Injective f := by
    intro x y he
    exact funext fun i => Subtype.ext (congrFun he i)
  have he : (LinearMap.ker (rowArrowAt U P G)).map f = rowKerAt U P G := by
    ext x
    rw [mem_rowKerAt]
    constructor
    · rintro ⟨y,hy,rfl⟩
      refine ⟨fun i => (y i).property,fun j => (Submodule.Quotient.mk_eq_zero P).mp ?_⟩
      exact congrFun (LinearMap.mem_ker.mp hy) j
    · rintro ⟨hx,hx'⟩
      refine ⟨fun i => ⟨x i,hx i⟩,LinearMap.mem_ker.mpr (funext fun j => ?_),rfl⟩
      exact (Submodule.Quotient.mk_eq_zero P).mpr (hx' j)
  rw [← he, ← (Submodule.equivMapOfInjective f hf _).finrank_eq, Nat.add_comm,
    LinearMap.finrank_range_add_finrank_ker, finrank_pi_fintype]
  simp

/-- Every sufficiently large number of copies realizes the cut between two subspaces
exactly by an ordinary matrix of letters in the given space. -/
theorem rowArrowAt_realize [Infinite K] (hs : (1 : Mat K n) ∈ S)
    (U P : Submodule K (Mat K n)) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀, ∃ G : Fin N → Fin N → Mat K n,
      (∀ i j, G i j ∈ S) ∧
      finrank K (LinearMap.range (rowArrowAt U P G)) + N * finrank K P =
        N * (finrank K U + cutRank S P U) := by
  obtain ⟨N₀,hN⟩ := cut_formula_eventual hs P U
  refine ⟨N₀,fun N hn => ?_⟩
  obtain ⟨T,hT,hT'⟩ := blockRank_attained (cutSpace S P U) N
  have hex (i j : Fin N) : ∃ Y ∈ S, cutArrow P U Y = coord T j i := hT j i
  choose G hG he using hex
  have ht : rowArrowAt U P G = T := by
    apply LinearMap.ext
    intro x
    funext j
    rw [rowArrowAt_apply, map_sum]
    calc
      _ = ∑ i, T (Pi.single i (x i)) j := Finset.sum_congr rfl fun i _ =>
        DFunLike.congr_fun (he i j) (x i)
      _ = T x j := by rw [← Finset.sum_apply, ← map_sum, Finset.univ_sum_single]
  refine ⟨G,hG,?_⟩
  rw [ht,hT']
  exact hN N hn

/-- Multiply an arbitrary initial subspace by one letter at a time,
inserting the lower word space after each step. -/
theorem wordCut_sum_at (hs : (1 : Mat K n) ∈ S) (l t p : ℕ) :
    ∑ j ∈ Finset.range p, wordCut S (l+j+1) (l+t+j) ≤
      cutRank (S^p) (S^(l+p)) (S^(l+t)) := by
  obtain ⟨U,hU,hu⟩ := minCutRank_attained (S^p) (fun j => S^j) (l+p) (l+t)
  change U ≤ S^(l+t) at hU
  let Y (j : ℕ) := U*S^j ⊔ S^(l+j)
  have hy (j : ℕ) : Y j ≤ S^(l+t+j) := by
    refine sup_le ?_ (word_mono hs (by omega))
    rw [pow_add S (l+t)]
    exact Submodule.mul_le.mpr fun _ hx _ hy => Submodule.mul_mem_mul (hU hx) hy
  have hstep (j : ℕ) :
      finrank K (Y j) + wordCut S (l+j+1) (l+t+j) ≤ finrank K (Y (j+1)) := by
    have h := minCutRank_le S (fun k => S^k) (l+j+1) (hy j)
    have e : Y j * S ⊔ S^(l+j+1) = Y (j+1) := by
      unfold Y
      rw [Submodule.sup_mul, mul_assoc, ← pow_succ, ← pow_succ, sup_assoc, sup_idem,
        Nat.add_assoc l j 1]
    have hle : Y j ≤ Y (j+1) := by
      rw [← e]
      intro X hX
      exact Submodule.mem_sup_left (by simpa only [mul_one] using Submodule.mul_mem_mul hX hs)
    have hdim := Submodule.finrank_mono hle
    change wordCut S (l+j+1) (l+t+j) ≤
      finrank K ↥(Y j * S ⊔ S^(l+j+1)) - finrank K (Y j) at h
    rw [e] at h
    omega
  have hsum (k : ℕ) :
      finrank K U + ∑ j ∈ Finset.range k, wordCut S (l+j+1) (l+t+j) ≤ finrank K (Y k) := by
    induction k with
    | zero =>
      simp only [Finset.range_zero, Finset.sum_empty, Nat.add_zero]
      apply Submodule.finrank_mono
      simp only [Y, pow_zero, mul_one, le_sup_left]
    | succ k ih =>
      rw [Finset.sum_range_succ, ← Nat.add_assoc]
      exact (Nat.add_le_add_right ih _).trans (hstep k)
  rw [cutRank_layers (S^p) (fun j => S^j) (l+p) (l+t), ← hu]
  change _ ≤ finrank K (Y p) - finrank K U
  exact Nat.le_sub_of_add_le' (hsum p)

/-- Each of the p costs is at least h throughout the shorter interval. -/
theorem short_cut_bound (hs : (1 : Mat K n) ∈ S)
    (hcut : ∀ j, min h (ℓ-j) ≤ wordCut S m j) (hm : m ≤ l)
    (hl : l+t+p+h ≤ ℓ) :
    h*p ≤ cutRank (S^p) (S^(l+p)) (S^(l+t)) := by
  refine le_trans ?_ (wordCut_sum_at hs l t p)
  calc
    h*p = ∑ _j ∈ Finset.range p, h := by simp [Nat.mul_comm]
    _ ≤ _ := by
      refine Finset.sum_le_sum fun j hj => ?_
      have := Finset.mem_range.mp hj
      have hm' : Monotone (fun j : ℕ => S^j) := fun _ _ h => word_mono hs h
      have hx : wordCut S m (l+t+j) ≤ wordCut S (l+j+1) (l+t+j) :=
        minCutRank_rows S hm' (l+t+j) (by omega)
      have := hcut (l+t+j)
      omega

end SubspaceLength.Linear

namespace SubspaceLength.Linear.OrbitTransfer
open SubspaceLength.Linear.Normal Maximum
open scoped Pointwise

variable {K Ω ι : Type*} [Field K] [Field Ω] [Algebra K Ω]
  {n d N l p b : ℕ} {A : ι → Mat K n} {B : ι → Mat Ω d}
  {G : Fin N → Fin N → Mat K n}

private theorem shortEntry [LinearOrder ι] [Finite ι] {x : Mat K n}
    (hx : x ∈ letters A ^ l) :
    ∃ f : List ι →₀ K, (∀ w ∈ f.support, w.length ≤ l) ∧
      Finsupp.linearCombination K (eval A) f = x := by
  rw [span_normal] at hx
  obtain ⟨f,hf,he⟩ := (Finsupp.mem_span_image_iff_linearCombination K).mp hx
  refine ⟨f,fun w hw => ?_,he⟩
  exact (Finset.mem_filter.mp ((Finsupp.mem_supported K f).mp hf hw)).2

private theorem imageEntry {f : List ι →₀ K}
    (hf : ∀ w ∈ f.support, w.length ≤ l) :
    Finsupp.linearCombination K (eval B) f ∈ letters B ^ l := by
  rw [Finsupp.linearCombination_apply, Finsupp.sum]
  apply Submodule.sum_mem
  intro w hw
  rw [← IsScalarTower.algebraMap_smul Ω]
  exact Submodule.smul_mem _ _ (word_mono (one_mem B) (hf w hw) (eval_mem B _))

/-- Choose a polynomial representative of length at most l for each coordinate. -/
theorem shortRow [LinearOrder ι] [Finite ι] {x : Fin N → Mat K n}
    (hx : x ∈ copies (Fin N) (letters A ^ l)) :
    ∃ P : Fin N → (List ι →₀ K),
      (∀ i w, w ∈ (P i).support → w.length ≤ l) ∧ rowEval K A P = x := by
  choose P hP he using fun i => shortEntry (mem_copies.mp hx i)
  exact ⟨P,hP,funext he⟩

/-- A short row gives short values on every extension-field tuple. -/
theorem shortEval {P : Fin N → (List ι →₀ K)}
    (hP : ∀ i w, w ∈ (P i).support → w.length ≤ l) :
    rowEval K B P ∈ copies (Fin N) (letters B ^ l) :=
  mem_copies.mpr fun i => imageEntry (hP i)

/-- Short row values lie in the kernel of right multiplication by G
modulo the word space of length l+p. -/
theorem copies_le_rowKer (hG : ∀ i j, G i j ∈ letters A ^ p) :
    copies (Fin N) (letters A ^ l) ≤ rowKer (letters A ^ (l+p)) G := by
  intro x hx
  have h := mem_copies.mp hx
  refine mem_rowKer.mpr ⟨fun i => word_mono (one_mem A) (Nat.le_add_right l p) (h i), ?_⟩
  intro j
  rw [pow_add]
  exact Submodule.sum_mem _ (fun i _ => Submodule.mul_mem_mul (h i) (hG i j))

end SubspaceLength.Linear.OrbitTransfer

/-!
# Iterated continuation of rows

An admissible row R of degree at most l+t has a representative of
degree at most l+p for its product with the chosen polynomial matrix.
On the shorter orbit, any two such product representatives agree.
If the formal degree and the product degree both have one step to
spare, a single letter can therefore be prepended. The same condition
on the product works at every intermediate degree.
-/
namespace SubspaceLength.Linear.OrbitTransfer
open SubspaceLength.Linear.Normal Maximum
open scoped Pointwise

variable {K F ι V : Type*} [Field K] [Field F] [Algebra K F]
    [AddCommGroup V] [Module F V] [Module K V] [IsScalarTower K F V]
    {n N l t p k c : ℕ} {A : ι → Mat K n}
    {Φ : ι → Module.End F V} {C : Submodule F V}
    {G : Fin N → Fin N → Mat K n} {H : Fin N → Fin N → Module.End F V}
    {R : Fin N → (List ι →₀ K)}

theorem copies_le_rowKerAt (t : ℕ) (hG : ∀ i j, G i j ∈ letters A ^ p) :
    copies (Fin N) (letters A ^ l) ≤
      rowKerAt (letters A ^ (l+t)) (letters A ^ (l+p)) G := by
  intro x hx
  refine ⟨mem_copies.mpr (fun i => word_mono (one_mem A)
    (Nat.le_add_right l t) (mem_copies.mp hx i)),?_⟩
  exact (copies_le_rowKer hG hx).2

theorem pairs_word {X : Mat K n} {Y : Module.End F V} (h : (X,Y) ∈ pairs A Φ l) :
    X ∈ letters A ^ l := by
  obtain ⟨f,hf,he⟩ := (Finsupp.mem_span_image_iff_linearCombination K).mp h
  have h₁ := congrArg Prod.fst he
  simp only [Finsupp.linearCombination_apply,Finsupp.sum,Prod.fst_sum,Prod.smul_fst] at h₁
  rw [← h₁]
  apply Submodule.sum_mem
  intro w hw
  exact Submodule.smul_mem _ _ (word_mono (one_mem A)
    ((Finsupp.mem_supported K f).mp hf hw) (eval_mem A w))

theorem iterRows_kernel (hR : R ∈ iterRows A Φ C G H l p t k) :
    rowEval K A R ∈ rowKerAt (letters A ^ (l+t)) (letters A ^ (l+p)) G := by
  refine ⟨shortEval hR.1,mem_copies.mpr ?_⟩
  intro i
  obtain ⟨_,h,_⟩ := hR.2 i
  exact pairs_word h

theorem iterRows_prev (ht : 0 < t) :
    R ∈ iterRows A Φ C G H l p (t-1) k ↔
      R ∈ iterRows A Φ C G H l p t k ∧
      ∀ i w, w ∈ (R i).support → w.length ≤ l+t-1 := by
  rw [show l+t-1 = l+(t-1) by omega]
  exact ⟨fun h => ⟨⟨fun i w hw => (h.1 i w hw).trans (by omega),h.2⟩,h.1⟩,
    fun h => ⟨h.2,h.1.2⟩⟩

/-- Continuation costs just the last layer of the product coordinate.
The old degree of the row itself may be anywhere up to l+t-1. -/
theorem iterRows_step [LinearOrder ι] [Finite ι]
    (ht : 0 < t) (hp : 0 < p) (hc : l+p+k ≤ c)
    (hrel : ∀ f : List ι →₀ K, (∀ w ∈ f.support, w.length ≤ c) →
      Finsupp.linearCombination K (Normal.eval A) f = 0 →
      ∀ x ∈ C, (∑ w ∈ f.support, algebraMap K F (f w) • (w.map Φ).prod) x = 0)
    (hR : R ∈ iterRows A Φ C G H l p (t-1) k)
    (hshort : rowMul G (rowEval K A R) ∈ copies (Fin N) (letters A ^ (l+p-1))) (a : ι) :
    (fun i => (R i).embDomain (appendPrefix [a])) ∈ iterRows A Φ C G H l p t k := by
  constructor
  · intro i w hw
    rw [Finsupp.support_embDomain] at hw
    obtain ⟨v,hv,rfl⟩ := Finset.mem_map.mp hw
    change ([a] ++ v).length ≤ l+t
    have := hR.1 i v hv
    rw [List.length_append,List.length_singleton]
    omega
  intro i
  obtain ⟨M,hM,hY⟩ := hR.2 i
  have hs : ∑ j, rowEval K A R j * G j i ∈ letters A ^ (l+p-1) := mem_copies.mp hshort i
  obtain ⟨Z,hZ⟩ := eval_pairs Φ hs
  have hz := (pairs A Φ (l+p)).sub_mem hM (pairs_mono (by omega : l+p-1 ≤ l+p) hZ)
  rw [Prod.mk_sub_mk,sub_self] at hz
  have ha : (eval A [a],([a].map Φ).prod) ∈ pairs A Φ 1 :=
    Submodule.subset_span ⟨[a],show [a].length ≤ 1 from le_rfl,rfl⟩
  rw [rowEval_prefix]
  simp only [act_prefix,mul_assoc,← Finset.mul_sum]
  refine ⟨([a].map Φ).prod * Z,
    pairs_mono (by omega : 1+(l+p-1) ≤ l+p) (pairs_mul ha hZ),?_⟩
  intro y hy
  have h := pairs_zero hrel hc hz _ hy
  rw [LinearMap.sub_apply,sub_eq_zero] at h
  simp only [mul_apply_eq_comp,hY y hy,h]

end SubspaceLength.Linear.OrbitTransfer
