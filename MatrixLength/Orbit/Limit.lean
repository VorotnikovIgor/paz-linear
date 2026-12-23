module

public import MatrixLength.Orbit.Count
public import MatrixLength.Orbit.Factors
public import MatrixLength.Orbit.Joint
public import MatrixLength.Orbit.Prefix

@[expose] public section

/-!
# A block polynomial covering the short orbit

Using arbitrary polynomial matrices instead of a single polynomial
allows the continuation length t to exceed the polynomial degree p.
The orbit estimate is an inequality for all subspaces. The block-rank
theorem supplies the common polynomial matrix at all large sizes.
-/

namespace SubspaceLength.Linear.OrbitTransfer
open Module Cyclic Maximum

variable {F ι V : Type*} [Field F] [AddCommGroup V] [Module F V]
  {N p e t h m r : ℕ} {twist : TwistData F r} {T : V →+ V}
  {Φ : ι → Module.End F V} {C P R : Submodule F V}

private def wordEmbedding (ι : Type*) (p : ℕ) :
    {w : List ι // w.length ≤ p} ↪ List ι :=
  ⟨Subtype.val,Subtype.val_injective⟩

section
variable {K : Type*} [Field K] [Algebra K F] [Module K V] [IsScalarTower K F V]

private theorem word_coord (P R : Submodule F V)
    (f : {w : List ι // w.length ≤ p} →₀ K) (x : R) :
    P.mkQ (act K Φ (f.embDomain (wordEmbedding ι p)) x) =
      (∑ w ∈ f.support, algebraMap K F (f w) • wordArrow Φ P R w) x := by
  rw [act,Finsupp.linearCombination_apply,Finsupp.sum_embDomain,Finsupp.sum,
    LinearMap.sum_apply,LinearMap.sum_apply,map_sum]
  apply Finset.sum_congr rfl
  intro w _
  rw [← IsScalarTower.algebraMap_smul F (f w),LinearMap.smul_apply,map_smul,
    LinearMap.smul_apply]
  rfl

private theorem word_matrix
    {G : (Fin N → R) →ₗ[F] (Fin N → (V ⧸ P))}
    (f : Fin N → Fin N → {w : List ι // w.length ≤ p} →₀ K)
    (hf : ∀ i j, (∑ w ∈ (f i j).support, algebraMap K F (f i j w) •
      wordArrow Φ P R w) = coord G i j) :
    columnArrow P R (fun i j => act K Φ ((f i j).embDomain (wordEmbedding ι p))) = G := by
  apply LinearMap.ext
  intro x
  funext i
  change P.mkQ (∑ j, act K Φ ((f i j).embDomain (wordEmbedding ι p)) (x j)) = G x i
  rw [map_sum]
  calc
    _ = ∑ j, G (Pi.single j (x j)) i := by
      apply Finset.sum_congr rfl
      intro j _
      rw [word_coord P R, hf]
      rfl
    _ = G x i := by rw [← Finset.sum_apply,← map_sum,Finset.univ_sum_single]

end

variable [FiniteDimensional F V]

/-- The two lengths only need to fit in the orbit, with each longer
than the total excess of the orbit dimensions over unit increments. -/
theorem nc_prefix (K : Type*) [Field K] [Infinite K] [Algebra K F]
    [Module K V] [IsScalarTower K F V]
    (ht : Twisted twist T) (hr : Nat.Prime r)
    (hΦ : ∀ i x, T (Φ i x) = Φ i (T x)) (hC : ∀ x ∈ C, T x ∈ C)
    (hdim : finrank F V = h*r) (hm : Cyclic.orbit Φ C m = ⊤)
    (hmin : ∀ j < m, Cyclic.orbit Φ C j ≠ ⊤)
    (he : e+m+1 = h) (hp : e < p) (ht' : e < t) (hspan : p+t < h) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀, ∃ f : Fin N → Fin N → List ι →₀ K,
      (∀ i j w, w ∈ (f i j).support → w.length ≤ p) ∧
      LinearMap.range (columnArrow (Cyclic.orbit Φ C (m-(t-e)))
        (Cyclic.orbit Φ C (m-p+e)) (fun i j => act K Φ (f i j))) = ⊤ := by
  let P := Cyclic.orbit Φ C (m-(t-e))
  let R := Cyclic.orbit Φ C (m-p+e)
  have hcut : ∀ U ≤ R, finrank F U + finrank F V ≤
      finrank F ↥(P ⊔ Cyclic.orbit Φ U p) + finrank F R :=
    twist_cut ht hr.pos hΦ (twist_stable ht hΦ hC _) (twist_stable ht hΦ hC _)
      (fun _ hU => stable_cut ht hr.pos hΦ hC hdim hm hmin he hp ht' hspan hU)
  obtain ⟨N₀,hN⟩ := block_descent K (wordArrow (p := p) Φ P R)
    (wordArrow_cut hcut)
  refine ⟨N₀,fun N hN' => ?_⟩
  obtain ⟨G,hG,hs⟩ := hN N hN'
  choose f hf using hG
  refine ⟨fun i j => (f i j).embDomain (wordEmbedding ι p),?_,?_⟩
  · intro i j w hw
    rw [Finsupp.support_embDomain] at hw
    obtain ⟨v,_,rfl⟩ := Finset.mem_map.mp hw
    exact v.property
  · rw [word_matrix f hf]
    exact hs

section
variable {K Ω : Type*} [Field K] [Algebra K F] [Field Ω] [Algebra K Ω]
  [Module K V] [IsScalarTower K F V] {n d l c : ℕ}
  {A : ι → Mat K n} {B : ι → Mat Ω d}
  {G : Fin N → Fin N → Mat K n} {H : Fin N → Fin N → Module.End F V}

omit [FiniteDimensional F V] in
/-- The transfer inequality holds for independent continuation and polynomial degrees. -/
theorem nc_transfer (het : e < t) (hspan : p+t ≤ m+e) (hc : l+m+e ≤ c)
    (_hm : Cyclic.orbit Φ C m = ⊤)
    (hrel : ∀ f : List ι →₀ K, (∀ w ∈ f.support, w.length ≤ c) →
      Finsupp.linearCombination K (Normal.eval A) f = 0 →
      ∀ x ∈ C, (∑ w ∈ f.support, algebraMap K F (f w) • (w.map Φ).prod) x = 0)
    (hb : ∀ f : List ι →₀ K, (∑ w ∈ f.support, algebraMap K F (f w) • (w.map Φ).prod) = 0 →
      (∑ w ∈ f.support, algebraMap K Ω (f w) • (w.map B).prod) = 0)
    (hcov : ∀ x : Fin N → V, ∃ y : Fin N → V, (∀ i, y i ∈ Cyclic.orbit Φ C (m-p+e)) ∧
        ∀ i, x i - (∑ j, H i j (y j)) ∈ Cyclic.orbit Φ C (m-(t-e))) :
    ∀ R ∈ iterRows A Φ C G H l p t (m-p+e), rowEval K A R = 0 → rowEval K B R = 0 := by
  intro R hR hz
  exact pair_transfer (G := G) (H := H) (by omega : l+t+(m-(t-e)) ≤ c)
    (by omega : l+p+(m-p+e) ≤ c) hrel hb hcov
    (fun i => ⟨pairs_poly (f := R i) (hR.1 i),hR.2 i⟩) hz

end
end SubspaceLength.Linear.OrbitTransfer

namespace SubspaceLength.Linear
open Module SubspaceLength.Linear.Normal OrbitTransfer Maximum
open scoped Pointwise

variable {K Ω ι : Type*} [Field K] [Field Ω]
    [Fintype ι] [LinearOrder ι] {n ℓ M g u k i s h c m l e p t N d : ℕ}
    {S : Submodule K (Mat K n)} {A : ι → Mat K n} {B : ι → Mat Ω d}
    {G : Fin N → Fin N → Mat K n}

theorem count_cost {K₀ J B Z U : ℕ}
    (hN : 0 < N) (hb : N*B ≤ K₀) (hk : K₀ + N*(h*p) ≤ N*Z)
    (hs : l+1 ≤ U) (hc : N*t*U ≤ t*N*J + (K₀ - N*B)) :
    h*p+t*(l+1) ≤ Z-B+t*J := by
  have hs' := Nat.mul_le_mul_left (N*t) hs
  apply Nat.le_of_mul_le_mul_left _ hN
  rw [Nat.mul_add N (h*p), Nat.mul_add N (Z-B), Nat.mul_sub, ← Nat.mul_assoc N t (l+1),
    ← Nat.mul_assoc N t J]
  rw [Nat.mul_comm t N] at hc
  omega

end SubspaceLength.Linear

/-!
# Iterating continuations beyond the length of the multiplier

A block matrix in the cyclic action eliminates the restriction t ≤ p
in the scalar choice. This gives the other half of the interval estimates.
-/
namespace SubspaceLength.Linear
open Module SubspaceLength.Linear.Normal OrbitTransfer Maximum
open scoped Pointwise
universe w

variable {K Ω : Type*} [Field K] [Field Ω] {ι : Type} [Fintype ι] [LinearOrder ι]
    {n ℓ M g u k i s h c m l e p t N d : ℕ}
    {S : Submodule K (Mat K n)} {A : ι → Mat K n} {B : ι → Mat Ω d}
    {G : Fin N → Fin N → Mat K n}

theorem OrbitBand.cost_of_count (data : OrbitBand S ℓ M g u k i s h c m l e p t)
    (ha : letters A = S) (hg : Generates (letters B))
    (hd : suffixUniformBound ι l < d) (hN : 0 < N)
    (hG : ∀ i j, G i j ∈ S^p)
    (hker : finrank K (rowKerAt (S^(l+t)) (S^(l+p)) G) + N*(h*p) ≤ N*wordDim S (l+p))
    (hcnt : N*t*(suffixes B t l).card ≤
      t*N*(wordDim S (l+p) - wordDim S (l+p-1)) +
      (finrank K (rowKerAt (S^(l+t)) (S^(l+p)) G) - N*wordDim S l)) :
    IterCost S l h p t := by
  subst S
  have hb := Submodule.finrank_mono (copies_le_rowKerAt (l := l) t hG)
  rw [dim_copies,Fintype.card_fin] at hb
  have htl : t ≤ l := by
    have := data.span
    have := data.e_eq
    have := data.gap
    have := data.pt
    have := data.ml
    omega
  have hs : l+1 ≤ (suffixes B t l).card := by
    by_contra! hh
    exact hd.not_ge (suffix_uniform_bound data.pos_l htl le_rfl (by omega) hg)
  exact count_cost hN hb hker hs hcnt

end SubspaceLength.Linear

namespace SubspaceLength.Linear
open Module SubspaceLength.Linear.Normal OrbitTransfer Maximum
open scoped Pointwise
universe w

variable {K : Type w} [Field K] [Infinite K] {ι : Type} [Fintype ι] [LinearOrder ι]
    {n ℓ M g u k i s h c m l e p t : ℕ}
    {S : Submodule K (Mat K n)} {A : ι → Mat K n}

/-- Every generating simple factor of a sufficiently large order gives all
the interval inequalities at once. -/
theorem IterData.orbit_limit (d : IterData S ℓ M g u k i s h c m l e)
    (ha : letters A = S) (_hc : c < m+g)
    (hno : (∀ p t : ℕ, OrbitBand S ℓ M g u k i s h c m l e p t → IterCost S l h p t) → False)
    :
    SimpleFactorBound A c h m (suffixUniformBound ι l) := by
  subst S
  intro F _ _ Ω _ _ _ _ _ V _ _ _ r twist T Φ C ht hr _ hσ hΦ hC hdim hm hmin hrel
    a B hb hg
  let : Module K V := Module.compHom V (algebraMap K F)
  let : IsScalarTower K F V := IsScalarTower.of_algebraMap_smul fun _ _ => rfl
  by_contra! hbig
  apply hno
  intro p t band
  have hme := d.e_eq
  have hp := band.span
  have hpe := band.gap
  have het := band.gap.trans_le band.pt
  have hc : l+m+e ≤ c := by
    have := d.cover
    have := d.l_eq
    omega
  have hnc := nc_prefix K ht hr hΦ hC hdim hm hmin hme hpe het hp
  obtain ⟨N,hN,G,H,hker,hGH,hcov⟩ := band.joint (A := A) rfl hnc
  have hpairs (i j : Fin N) : (G i j,H i j) ∈ pairs A Φ p := by
    obtain ⟨f,hf,hg,hh⟩ := hGH i j
    rw [← hg,← hh]
    simpa only [Finsupp.linearCombination_apply,Finsupp.sum,IsScalarTower.algebraMap_smul F]
      using (pairs_poly (A := A) (Φ := Φ) (f := f) hf)
  have hG (i j : Fin N) : G i j ∈ letters A ^ p := pairs_word (hpairs i j)
  apply band.cost_of_count (A := A) rfl hg hbig hN hG hker
  have htrel := nc_transfer (G := G) (H := H) het (by omega) hc hm hrel hb hcov
  exact iter_count (G := G) (W' := iterRows A Φ C G H l p (t-1) (m-p+e)) band.pos_l
    (copies_le_rowKerAt t hG)
    (fun _ h => short_iterRows hpairs h) htrel
    (fun _ h => iterRows_kernel h)
    (fun _ => iterRows_prev (by omega))
    (fun _ h => iterRows_step (by omega) (by omega) (by omega) hrel h)
    (fun _ h => (iterRows_kernel h).2)

end SubspaceLength.Linear
