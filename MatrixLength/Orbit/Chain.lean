module

public import MatrixLength.Linear.Affine
public import MatrixLength.Linear.Packing
public import MatrixLength.Linear.Padding
public import MatrixLength.Orbit.Factors
public import MatrixLength.Orbit.Profile

@[expose] public section

/-!
# Dimension estimate for a transition under a uniform bound on simple factors

The transition uses the first row attaining the repeated
value and the last row with the same value. It can be applied at each
intermediate row.
-/
namespace SubspaceLength.Linear.LeastChain
open Module Maximum TensorProduct
open scoped Pointwise

universe u
variable {K : Type u} [Field K] {Λ : Type} [Fintype Λ]
  {n i k s t c h m cap q : ℕ}
  {S C : Submodule K (Mat K n)} {A : Λ → Mat K n}
  {U W V Z : ℕ → Submodule K (Mat K n)}
  {f r : List Λ →₀ K}

set_option maxHeartbeats 1200000 in
theorem repeated_cut_generic_zero {F : Type u} [Field F] [Algebra K F]
    (Ω : Type u) [Field Ω] [Algebra F Ω] [Algebra K Ω] [IsScalarTower K F Ω] [IsAlgClosed Ω]
    {p : TwistData F q} {T : (Fin q → F ⊗[K] Mat K n) →+ (Fin q → F ⊗[K] Mat K n)}
    {y : Λ × Fin q × Fin q → F} (H : LeastChain S (fun j => S^j) U W V Z i k s)
    (ht : t < s-k+1) (hC : C ≤ V (t+1))
    (hsize : SimpleFactorBound A c h m cap) (hn : h < n)
    (hmi : m ≤ i) (hic : i ≤ c) (hi : wordCut S i s = h)
    (hm : wordCut S m s = h) (hc : wordCut S c s = h)
    (hmin : ∀ j < m, wordCut S j s ≠ h)
    (ha : ∀ l, A l ∈ S) (hA : Normal.letters A = S)
    (hinj : Function.Injective (rightBlow A y))
    (hr : ∀ j ≤ i, CutDimension S (S^j) (S^(s+1)) (rightBlow A y))
    (hw : Twisted p T) (hq : Nat.Prime q) (hD : cap < q)
    (hσ : ∀ b : K, p.σ (algebraMap K F b) = algebraMap K F b)
    (hT : ∀ P, ∀ x ∈ extCopies F (Fin q) P, T x ∈ extCopies F (Fin q) P)
    (hR : ∀ x, T (rightBlow A y x) = rightBlow A y (T x))
    (hL : ∀ a x, T (leftAction F (Fin q) (A a) x) = leftAction F (Fin q) (A a) (T x))
    (hpow : wordPolynomial f = wordPolynomial r ^ n)
    (hsep : ∀ (B : Type u) [Ring B] [Algebra Ω B] [FiniteDimensional Ω B]
      (φ : FreeAlgebra K Λ →+* B), finrank Ω B < n*n → φ (wordPolynomial r) = 0) :
    CorrectedZero (fun l => leftAction F (Fin q) (A l)) (extCopies F (Fin q) (S^0))
      (extCopies F (Fin q) (Z t)) ((extCopies F (Fin q) C).map (rightBlow A y))
      ((extCopies F (Fin q) (V t)).map (rightBlow A y)) f := by
  obtain ⟨hd,hk,hl⟩ := H.slice_data ha hinj (hr i le_rfl)
  change minCutRank S (fun j => S^j) i s = h at hi
  rw [Fintype.card_fin, hi] at hd
  have hd' : ∀ x ∈ (extCopies F (Fin q) (S^(s+1))).map (rightBlow A y),
      T x ∈ (extCopies F (Fin q) (S^(s+1))).map (rightBlow A y) := by
    rintro _ ⟨x,hx,rfl⟩
    exact ⟨_,hT _ x hx,(hR x).symm⟩
  have hcw : S^c ≤ W s :=
    (H.greatest.cut s).cover_of_eq H.greatest.mono_X hic (hi.trans hc.symm)
  refine hw.repeated_cut_corrected_zero Ω hq hD hsize hA hn hmi hm hmin H.repeat_eq hinj hr
    (hT _) hd' (hT _) (extCopies_mono _ _ (H.greatest.cut s).lower)
    hk hL hl ?_ hσ hd (extCopies_mono _ _ (H.le_W ht.le))
    (Submodule.map_mono (extCopies_mono _ _ (hC.trans (H.cut _).inside)))
    ((H.optimal ht.le).exact_blow H.greatest.one ha hinj (hr i le_rfl)).2.le hpow hsep
  intro w hw' x hx'
  refine leftAction_mem ?_ hx'
  intro y hy
  have hm' := Normal.eval_mem A w
  rw [hA] at hm'
  apply hcw
  simpa only [pow_zero, mul_one] using Submodule.mul_mem_mul
    (word_mono H.greatest.one hw'.le hm') hy

set_option maxHeartbeats 1200000 in
theorem repeated_cut_shift_zero [Infinite K] (H : LeastChain S (fun j => S^j) U W V Z i k s)
    (ht : t < s-k+1) (hC : C ≤ V (t+1))
    (hsize : SimpleFactorBound A c h m cap) (hn : h < n)
    (hmi : m ≤ i) (hic : i ≤ c) (hi : wordCut S i s = h)
    (hm : wordCut S m s = h) (hc : wordCut S c s = h)
    (hmin : ∀ j < m, wordCut S j s ≠ h)
    (ha : Submodule.span K (Set.range A) = S) (hA : Normal.letters A = S)
    (hr : ∀ j ≤ i, CutDimension S (S^j) (S^(s+1)) (rightBlow A (Shift.entry K Λ q)))
    (hq : Nat.Prime q) (hD : cap < q)
    (hpow : wordPolynomial f = wordPolynomial r ^ n)
    (hsep : ∀ (Ω : Type u) [Field Ω] (B : Type u) [Ring B] [Algebra Ω B] [FiniteDimensional Ω B]
      (φ : FreeAlgebra K Λ →+* B), finrank Ω B < n*n → φ (wordPolynomial r) = 0) :
    let F := Shift.FieldOf K Λ q
    let M := rightBlow A (Shift.entry K Λ q)
    CorrectedZero (fun l => leftAction F (Fin q) (A l)) (extCopies F (Fin q) (S^0))
      (extCopies F (Fin q) (Z t)) ((extCopies F (Fin q) C).map M)
      ((extCopies F (Fin q) (V t)).map M) f := by
  let F := Shift.FieldOf K Λ q
  have hmem (a : Λ) : A a ∈ S := ha ▸ Submodule.subset_span (Set.mem_range_self a)
  exact H.repeated_cut_generic_zero (AlgebraicClosure F) ht hC hsize hn hmi hic hi hm hc hmin hmem hA
    (shift_mul_injective ha H.greatest.one q) hr (Shift.tensor_twisted K Λ q _) hq hD
    Shift.sigma_base (fun _ _ hx => Shift.tensorShift_mem hx)
    (Shift.tensorShift_blow _) (fun a => Shift.tensorShift_left (A a)) hpow (hsep _)

theorem repeated_cut_prime_zero [Infinite K] (H : LeastChain S (fun j => S^j) U W V Z i k s)
    (ht : t < s-k+1) (hd : Disjoint (V t) C) (hC : V t ⊔ C = V (t+1))
    (hsize : SimpleFactorBound A c h m cap) (hn : h < n)
    (hmi : m ≤ i) (hic : i ≤ c) (hi : wordCut S i s = h)
    (hm : wordCut S m s = h) (hc : wordCut S c s = h)
    (hmin : ∀ j < m, wordCut S j s ≠ h)
    (ha : Submodule.span K (Set.range A) = S) (hA : Normal.letters A = S)
    (hpow : wordPolynomial f = wordPolynomial r ^ n)
    (hsep : ∀ (Ω : Type u) [Field Ω] (B : Type u) [Ring B] [Algebra Ω B] [FiniteDimensional Ω B]
      (φ : FreeAlgebra K Λ →+* B), finrank Ω B < n*n → φ (wordPolynomial r) = 0) :
    ∃ N : ℕ, ∀ q ≥ N, Nat.Prime q → ∀ x : Λ × Fin q × Fin q → K,
      RegularBlock (V t) (V (t+1)) (Z t) (baseBlow (fun l => LinearMap.mulRight K (A l)) x) →
      BlockZero A (S^0) (Z t) C (V t) f (baseBlow (fun l => LinearMap.mulRight K (A l)) x) := by
  obtain ⟨N,hN⟩ := shift_all_dimension ha H.greatest.one i s
  refine ⟨max N (cap+1),?_⟩
  intro q hq hp x hx
  have hh := hN q ((le_max_left _ _).trans hq)
  have hD : cap < q := (le_max_right _ _).trans hq
  have hmem (l : Λ) : A l ∈ S := ha ▸ Submodule.subset_span (Set.mem_range_self l)
  exact H.specialize_zero ht hd hC hmem (Shift.independent K Λ q)
    (shift_mul_injective ha H.greatest.one q) (hh i le_rfl)
    (H.repeated_cut_shift_zero ht (le_sup_right.trans hC.le) hsize hn hmi hic hi hm hc hmin
      ha hA hh hp hD hpow hsep) hx

theorem repeated_cut_all_zero [Infinite K] (H : LeastChain S (fun j => S^j) U W V Z i k s)
    (ht : t < s-k+1) (hd : Disjoint (V t) C) (hC : V t ⊔ C = V (t+1))
    (hsize : SimpleFactorBound A c h m cap) (hn : h < n)
    (hmi : m ≤ i) (hic : i ≤ c) (hi : wordCut S i s = h)
    (hm : wordCut S m s = h) (hc : wordCut S c s = h)
    (hmin : ∀ j < m, wordCut S j s ≠ h)
    (ha : Submodule.span K (Set.range A) = S) (hA : Normal.letters A = S)
    (hs : Generates S) (M : Mat K n) (hM : M*M = M) :
    ∃ f : List Λ →₀ K, Finsupp.linearCombination K (Normal.eval A) f = M ∧
      ∀ {J : Type} [Fintype J] (D : blocks J S),
        RegularBlock (V t) (V (t+1)) (Z t) (rightBlock D) →
        BlockZero A (S^0) (Z t) C (V t) f (rightBlock D) := by
  have hgen : Generates (Submodule.span K (Set.range A)) := ha.symm ▸ hs
  obtain ⟨r,f,_,hpow,he,hsep⟩ :=
    separate_power_words.{u,0,u,u} (by omega) hgen M hM
  have hprime := H.repeated_cut_prime_zero ht hd hC hsize hn hmi hic hi hm hc hmin ha hA hpow hsep
  refine ⟨f,he,?_⟩
  intro J _ D
  exact padding_right_block ha (H.base_regular ht ha) hprime D

set_option maxHeartbeats 1200000 in
/-- A transition of the least cuts increases dimension by at least n
modulo the previous target under a uniform bound on the simple factors
along the constant part of the column. -/
theorem repeated_cut_transition [Infinite K] (H : LeastChain S (fun j => S^j) U W V Z i k s)
    (ht : t < s-k+1) (hsize : SimpleFactorBound A c h m cap) (hn : h < n)
    (hmi : m ≤ i) (hic : i ≤ c) (hi : wordCut S i s = h)
    (hm : wordCut S m s = h) (hc : wordCut S c s = h)
    (hmin : ∀ j < m, wordCut S j s ≠ h)
    (ha : Submodule.span K (Set.range A) = S) (hA : Normal.letters A = S)
    (hs : Generates S) (hproper : S^s ≠ ⊤) :
    n + finrank K (Z t) ≤ finrank K ↥(V (t+1) ⊔ Z t) := by
  classical
  by_contra! hsup
  have hn' : 0 < n := by omega
  have : Nonempty (Fin n) := ⟨⟨0,hn'⟩⟩
  have hy : (1 : Mat K n) ∈ S^0 := by rw [pow_zero]; exact Submodule.one_le.mp le_rfl
  have hmem (l : Λ) : A l ∈ S := ha ▸ Submodule.subset_span (Set.mem_range_self l)
  obtain ⟨C,hd,hC⟩ := IsModularLattice.exists_disjoint_and_sup_eq (H.mono_V (Nat.le_succ t))
  obtain ⟨N,hN⟩ := H.base_regular ht ha
  obtain ⟨x,hx⟩ := hN (N+1) (Nat.le_succ N)
  obtain ⟨D,hD⟩ := exists_rightBlock hmem x
  rw [← hD] at hx
  let b := finBasis K (Slice (V (t+1)) (V t))
  let b' := (finBasis K (Slice (Z (t+1)) (Z t))).reindex (finCongr (H.slice_eq ht))
  let R := blockMap (Fin (N+1)) (deltaMatrix (H.cut t).right (H.cut (t+1)).right b b')
  obtain ⟨hu,hu'⟩ := (regularBlock_iff hn' (H.cut t).right (H.cut (t+1)).right b b' D).mp hx
  have hsmall := blockMap_delta_rank_lt (J := Fin (N+1)) hs.1 (H.cut t).right
    (H.cut (t+1)).right b b' hsup
  apply hproper
  apply top_unique
  refine le_trans ?_ (H.le_X ht.le)
  suffices V t = ⊤ from this.ge
  apply top_of_corners (one_ne_zero (α := Mat K n)) _ (0 : Fin (N+1)) D.val hu
  intro M hM B hB
  obtain ⟨f,hf,hzero⟩ := H.repeated_cut_all_zero ht hd hC hsize hn hmi hic hi hm hc hmin ha hA hs M hM
  obtain ⟨q,P,hP⟩ := principal_realize hs D hu R hu' hsmall B hB
  have hout := H.corner hn' ht hd hC hmem hy b b' hP hzero 0
  rwa [hf] at hout

end SubspaceLength.Linear.LeastChain

namespace SubspaceLength.Linear
open Module
open scoped Pointwise

variable {K : Type*} [Field K] {n ℓ q g u k i s h c m l e cap : ℕ}
  {S : Submodule K (Mat K n)} {Λ : Type} [Fintype Λ] {A : Λ → Mat K n}

/-- A horizontal equality extends along both columns as far as the
translated lower layer. Any earlier row attaining the same height can
be used as the lower endpoint. -/
theorem repeated_cut_chain_rectangle (hs : (1 : Mat K n) ∈ S)
    (hi : i < k) (hks : k ≤ s)
    (hflat : wordCut S i k = wordCut S (i+1) k)
    (he : wordCut S i s = wordCut S i (s+1)) (hh : wordCut S i s = h)
    (hc : c = i+(s-k+1)) (hmi : m ≤ i) (hm : wordCut S m s = h) :
    ∀ j, m ≤ j → j ≤ c → wordCut S j s = h ∧ wordCut S j (s+1) = h := by
  have hx : Monotone (fun r : ℕ => S^r) := fun _ _ h => word_mono hs h
  have hc' : wordCut S c s = h :=
    (wordCut_fan hs hi hflat hks (by omega : i ≤ c) (by omega)).trans hh
  have hm' : wordCut S m (s+1) = h :=
    (minCutRank_eq_cols hs hx hmi (Nat.le_succ s) he).symm.trans hm
  intro j hmj hjc
  have lo : h ≤ wordCut S j (s+1) :=
    hm'.ge.trans (minCutRank_rows S hx (s+1) hmj)
  have mid : wordCut S j (s+1) ≤ wordCut S j s := minCutRank_cols S hx j (Nat.le_succ s)
  have up : wordCut S j s ≤ h := (minCutRank_rows S hx s hjc).trans hc'.le
  exact ⟨le_antisymm up (lo.trans mid), le_antisymm (mid.trans up) lo⟩

/-- The first row at height h is also the first spanning orbit index.
The transition only needs to be supplied for a single step at a time. -/
theorem short_chain_dimension_bound_of_step (hs : Generates S)
    (hi : i < k) (hks : k ≤ s)
    (hflat : wordCut S i k = wordCut S (i+1) k)
    (he : wordCut S i s = wordCut S i (s+1)) (hh : wordCut S i s = h)
    (hc : c = i+(s-k+1)) (hmi : m ≤ i) (hm : wordCut S m s = h)
    (hst : ∀ j < m, wordCut S j s < wordCut S (j+1) s)
    (hmh : m < h) (hn : h < n) (hu : k+h ≤ i+1+u) (hus : u ≤ s)
    (hhg : h ≤ g) (hg : Narrow (wordDim S) g)
    (hstep : ∀ j, m ≤ j → j < c → wordCut S j s = h → wordCut S c s = h →
      (∀ a < m, wordCut S a s ≠ h) → ∀ U W V Z,
      LeastChain S (fun r => S^r) U W V Z j s s →
      n + finrank K (Z 0) ≤ finrank K ↥(V 1 ⊔ Z 0)) :
    n*(s-u+1) + h*(h+1)/2 + (c-m-1) ≤ wordDim S s := by
  have hx : Monotone (fun r : ℕ => S^r) := fun _ _ h => word_mono hs.1 h
  have hmin (a : ℕ) (ha : a < m) : wordCut S a s ≠ h :=
    ne_of_lt ((hst a ha).trans_le ((minCutRank_rows S hx s ha).trans hm.le))
  have ha := repeated_cut_chain_rectangle hs.1 hi hks hflat he hh hc hmi hm
  have hp := repeated_cut_chain_sum hs.1 (by omega) (by omega) (by omega) ha
    (fun j hj hj' => hstep j hj hj' (ha j hj hj'.le).1 (ha c (by omega) le_rfl).1 hmin)
  have ht : (m+1)*(m+2) ≤ 2*wordDim S m := hg.triangle (by omega : m+1 ≤ g)
  have hl := repeated_cut_chain_finish (X := fun j => wordDim S j - (if j = s then c-m-1 else 0))
    hi hks hc hmh hn hu hus (by simpa [show m ≠ s by omega]) (by
      simp [show m ≠ s by omega]
      exact Nat.le_sub_of_add_le hp)
  simp at hl
  omega

/-- The shortened chain has height h and c−m steps. The bound on simple
factors of the auxiliary cyclic action gives a dimension bound at each step. -/
theorem short_chain_dimension_bound [Infinite K] (hs : Generates S)
    (hi : i < k) (hks : k ≤ s)
    (hflat : wordCut S i k = wordCut S (i+1) k)
    (he : wordCut S i s = wordCut S i (s+1)) (hh : wordCut S i s = h)
    (hc : c = i+(s-k+1)) (hmi : m ≤ i) (hm : wordCut S m s = h)
    (hst : ∀ j < m, wordCut S j s < wordCut S (j+1) s)
    (hmh : m < h) (hn : h < n) (hu : k+h ≤ i+1+u) (hus : u ≤ s)
    (hhg : h ≤ g) (hg : Narrow (wordDim S) g) (hproper : S^s ≠ ⊤)
    (ha : Submodule.span K (Set.range A) = S) (hA : Normal.letters A = S)
    (hsize : SimpleFactorBound A c h m cap) :
    n*(s-u+1) + h*(h+1)/2 + (c-m-1) ≤ wordDim S s := by
  apply short_chain_dimension_bound_of_step hs hi hks hflat he hh hc hmi hm hst hmh hn hu hus hhg hg
  intro j hmj hjc hj hc' hmin U W V Z H
  exact H.repeated_cut_transition (t := 0) (by omega) hsize hn hmj hjc.le hj hm hc' hmin
    ha hA hs hproper

end SubspaceLength.Linear

/-!
# Direct transfer and dimension bounds for iterated suffix counts

A finite bound on the orders of the simple factors conflicts with
the dimension needed for the final jumps. In particular, m+g ≤ c
is impossible by direct transfer of the original relations.
-/
namespace SubspaceLength.Linear
open Module SubspaceLength.Linear.Normal
open scoped Pointwise
universe w
variable {K : Type w} [Field K] {ι : Type} {n ℓ M g u k i s h c m l e cap : ℕ}
    {S : Submodule K (Mat K n)} {A : ι → Mat K n}

namespace IterData

/-- The lower bound for the shortened chain contradicts the upper bound
from the final increments of the word profile. -/
theorem false_of_chain_dimension_bound (d : IterData S ℓ M g u k i s h c m l e)
    (hp : n*(s-u+1) + h*(h+1)/2 ≤ wordDim S s) : False := by
  let v := M-s
  have hn := d.pos
  have hM := d.threshold
  have hu := d.cap
  have hlate := d.late
  have hv : v ≤ h := by unfold v; omega
  have hsu : M ≤ s+v := by unfold v; omega
  have ta : 2*wordDim S s + v*(v-1) ≤ 2*n^2 := d.after
  have hmult := Nat.mul_le_mul hv (Nat.add_le_add_right hv 1)
  have htail : v^2 ≤ v*(v-1)+v := by
    by_cases hv : v = 0
    · simp [hv]
    have he := congrArg (fun x => v*x) (show v-1+1=v by omega)
    nlinarith only [he]
  have hs' := Nat.mul_le_mul_left n (show M+1 ≤ (s-u+1)+u+v by omega)
  have hbound : n*(M)+v^2 ≤ n^2+n*u+n*v := by
    have he : h*(h+1) ≤ 2*(h*(h+1)/2)+1 := by omega
    nlinarith only [hp,hn,ta,hmult,htail,hs',he]
  have hl : 125*n < 100*(M-u) := by omega
  have h₁ := Nat.mul_lt_mul_of_pos_left hl hn
  have h₂ : n*(M-u)+n*u = n*M := by
    rw [← Nat.mul_add, Nat.sub_add_cancel (by omega)]
  have hsq : 4*n*v ≤ n^2+4*v^2 := by
    have h : 4*(n:ℤ)*v ≤ (n:ℤ)^2+4*(v:ℤ)^2 := by
      nlinarith only [sq_nonneg ((n:ℤ)-2*v)]
    exact_mod_cast h
  nlinarith only [hbound,h₁,h₂,hsq]

/-- If the orbit fills early enough, the unmodified normal-word test applies. -/
theorem simpleFactorBound_of_le [Fintype ι] (d : IterData S ℓ M g u k i s h c m l e)
    (ha : letters A = S) (hc : m+g ≤ c) :
    SimpleFactorBound A c h m (sizeBound ι g d.narrow.pos) := by
  intro F _ _ Ω _ _ _ _ _ V _ _ _ r twist T Φ C ht hr hcap hσ hΦ hC hdim hm hmin hrel a B hb hg
  have htr : Transfers A B g := by
    intro f hf he
    have hψ : (∑ w ∈ f.support, algebraMap K F (f w) • (w.map Φ).prod) = 0 := by
      apply LinearMap.ext
      intro x
      exact Cyclic.transfer (d := m) (B := Φ) (C := C)
        (fun z hz => hrel z (fun w hw => (hz w hw).trans (by omega))) f hf he x
        (by rw [hm]; trivial)
    have hz := hb f hψ
    simpa only [Finsupp.linearCombination_apply,Finsupp.sum,Normal.eval,
      IsScalarTower.algebraMap_smul Ω] using hz
  exact htr.bound d.narrow.pos (by rw [ha]; exact d.narrow.stop) hg

variable {Λ : Type} [Fintype Λ] {B : Λ → Mat K n}

/-- The parameters forced by an exceptionally long system exclude a
uniform bound for the simple factors of its cyclic actions. -/
theorem false_of_simpleFactorBound [Infinite K] (d : IterData S ℓ M g u k i s h c m l e)
    (ha : Submodule.span K (Set.range B) = S) (hA : Normal.letters B = S)
    (hsize : SimpleFactorBound B c h m cap) : False := by
  have hs : Generates S := ⟨d.len.1, ℓ, d.len.2.1⟩
  have hn : h < n := by
    have := d.cap
    have := d.hu
    omega
  have hproper : S^s ≠ ⊤ := d.len.2.2 s (lt_trans (Nat.lt_succ_self s) d.sl)
  have hp := short_chain_dimension_bound hs d.ik d.ks d.row d.col d.cost d.c_eq d.mi d.start
    d.strict d.mh hn d.width (d.ug.trans (d.gk.trans d.ks)) (d.hu.trans d.ug) d.narrow
    hproper ha hA hsize
  exact d.false_of_chain_dimension_bound ((Nat.le_add_right _ _).trans hp)

/-- It remains to bound the simple factors in the late case. -/
theorem false_of_late_bound [Infinite K] (d : IterData S ℓ M g u k i s h c m l e)
    (hlate : ∀ {v : ℕ} {A : Fin v → Mat K n}, Normal.letters A = S →
        c < m+g → ∃ cap, SimpleFactorBound A c h m cap) : False := by
  obtain ⟨v,A,_,h1,hA⟩ := Normal.exists_letters d.pos d.len.1
  have ha : Submodule.span K (Set.range A) = S := by
    simpa only [Normal.letters,Set.insert_eq_of_mem h1] using hA
  rcases le_or_gt (m+g) c with hc | hc
  · exact d.false_of_simpleFactorBound ha hA (d.simpleFactorBound_of_le hA hc)
  · obtain ⟨cap,hcap⟩ := hlate hA hc
    exact d.false_of_simpleFactorBound ha hA hcap

end IterData
end SubspaceLength.Linear
