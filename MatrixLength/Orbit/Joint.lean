module

public import MatrixLength.Orbit.Profile
public import MatrixLength.Orbit.Rows
public import MatrixLength.Orbit.Tangent

@[expose] public section

namespace SubspaceLength.Linear
open Module Maximum Filter
open scoped Pointwise
noncomputable section

variable {K F ι V : Type*} [Field K] [Field F] [Algebra K F]
  [AddCommGroup V] [Module F V] {n N p : ℕ}

/-- Apply the left action to a column, then take the quotient by the short orbit. -/
def columnArrow (U W : Submodule F V) (H : Fin N → Fin N → Module.End F V) :
    (Fin N → W) →ₗ[F] (Fin N → (V ⧸ U)) where
  toFun x i := U.mkQ (∑ j, H i j (x j))
  map_add' x y := by
    funext i
    simp only [Pi.add_apply, Submodule.coe_add, map_add, Finset.sum_add_distrib]
  map_smul' c x := by
    funext i
    simp only [Pi.smul_apply, Submodule.coe_smul_of_tower, map_smul, ← Finset.smul_sum,
      RingHom.id_apply]

theorem column_affine (U W : Submodule F V) (G H : Fin N → Fin N → Module.End F V)
    (z : F) :
    columnArrow U W (G + z • H) = columnArrow U W G + z • columnArrow U W H := by
  apply LinearMap.ext
  intro x
  funext i
  simp only [columnArrow,LinearMap.coe_mk,AddHom.coe_mk,Pi.add_apply,Pi.smul_apply,
    LinearMap.add_apply,LinearMap.smul_apply,Finset.sum_add_distrib,← Finset.smul_sum,
    map_add,map_smul]

theorem column_full (U W : Submodule F V) (H : Fin N → Fin N → Module.End F V) :
    LinearMap.range (columnArrow U W H) = ⊤ ↔
      ∀ x : Fin N → V, ∃ y : Fin N → V, (∀ i, y i ∈ W) ∧
        ∀ i, x i - (∑ j, H i j (y j)) ∈ U := by
  rw [LinearMap.range_eq_top]
  constructor
  · intro h x
    obtain ⟨y,hy⟩ := h (fun i => U.mkQ (x i))
    refine ⟨fun j => y j, fun j => (y j).property, fun i => ?_⟩
    apply (Submodule.Quotient.mk_eq_zero U).mp
    change U.mkQ (x i - _) = 0
    rw [map_sub,sub_eq_zero]
    exact (congrFun hy i).symm
  · intro h x
    choose z hz using fun i => U.mkQ_surjective (x i)
    obtain ⟨y,hy,hm⟩ := h z
    refine ⟨fun j => ⟨y j,hy j⟩, funext fun i => ?_⟩
    have he : U.mkQ (z i - ∑ j, H i j (y j)) = 0 := (Submodule.Quotient.mk_eq_zero U).mpr (hm i)
    rw [map_sub, sub_eq_zero, hz] at he
    exact he.symm

end
end SubspaceLength.Linear

namespace SubspaceLength.Linear
open Module Maximum Filter
open scoped Pointwise
noncomputable section

variable {K F ι V : Type*} [Field K] [Field F] [Algebra K F]
  [AddCommGroup V] [Module F V] {n N p : ℕ}

private theorem row_affine_at (U P : Submodule K (Mat K n)) (G H : Fin N → Fin N → Mat K n)
    (z : K) :
    rowArrowAt U P (G + z • H) = rowArrowAt U P G + z • rowArrowAt U P H := by
  apply LinearMap.ext
  intro x
  funext i
  simp only [rowArrowAt_apply,Pi.add_apply,Pi.smul_apply,LinearMap.add_apply,
    LinearMap.smul_apply,mul_add,mul_smul_comm,Finset.sum_add_distrib,← Finset.smul_sum,
    map_add,map_smul]

theorem common_parameterAt [Infinite K] [FiniteDimensional F V]
    (X P : Submodule K (Mat K n)) (U W : Submodule F V)
    (G D : Fin N → Fin N → Mat K n) (H E : Fin N → Fin N → Module.End F V)
    (he : LinearMap.range (columnArrow U W E) = ⊤) :
    ∃ t : K,
      finrank K (LinearMap.range (rowArrowAt X P G)) ≤
        finrank K (LinearMap.range (rowArrowAt X P (G + t • (D-G)))) ∧
      LinearMap.range (columnArrow U W (H + algebraMap K F t • (E-H))) = ⊤ := by
  have hr := OrbitPrefix.rank_open K (rowArrowAt X P G) (rowArrowAt X P (D-G))
  have hc := OrbitPrefix.rank_open K (columnArrow U W E) (columnArrow U W (E-H))
  have hi : Function.Injective (fun t : K => t-1) := fun _ _ h => sub_left_injective h
  obtain ⟨t,ht,ht'⟩ := (hr.and (hi.tendsto_cofinite.eventually hc)).exists
  refine ⟨t, ?_, ?_⟩
  · rw [row_affine_at]
    simpa using ht
  · change finrank F (LinearMap.range (columnArrow U W E)) ≤
      finrank F (LinearMap.range (columnArrow U W E +
        algebraMap K F (t-1) • columnArrow U W (E-H))) at ht'
    rw [he, ← column_affine, map_sub, map_one, sub_smul, one_smul,
      show E + (algebraMap K F t • (E-H) - (E-H)) = H + algebraMap K F t • (E-H) by
        rw [← add_sub_assoc, add_comm E, add_sub_assoc, sub_sub_cancel, add_comm]] at ht'
    exact Submodule.eq_of_le_of_finrank_le le_top ht'

variable [Module K V] [IsScalarTower K F V]

end
end SubspaceLength.Linear

/-!
# Intervals with continuation at least as long as the multiplier

The extension length t may exceed the polynomial degree p.
A block polynomial filling the orbit replaces the scalar polynomial.
The cutoff k = m-p+e lies between zero and m, so the product identity
on the k-th orbit is available at the same total degree as before.
-/
namespace SubspaceLength.Linear

variable {K : Type*} [Field K] {n : ℕ}

structure OrbitBand (S : Submodule K (Mat K n)) (ℓ M g u k i s h c m l e p t : ℕ)
    : Prop extends IterData S ℓ M g u k i s h c m l e where
  bad : c < m+g
  gap : e < p
  pt : p ≤ t
  span : p+t < h
  pos_l : 0 < l
  ml : m ≤ l

end SubspaceLength.Linear

/-!
# Simultaneous choice for two independent block rank conditions

An arbitrary matrix of free polynomials may witness the orbit cover.
For every sufficiently large size at which that cover is possible, the
chosen polynomial matrix also realizes the bound on the right kernel.
-/
namespace SubspaceLength.Linear
open Module Maximum
open scoped Pointwise
noncomputable section

variable {K F ι V : Type*} [Field K] [Field F] [Algebra K F]
  [AddCommGroup V] [Module F V] {n N p : ℕ}

variable [Module K V] [IsScalarTower K F V]

/-- Simultaneous choice for arbitrary orbits. The conclusion gives
coefficient vectors over the ground field, entry by entry. -/
theorem joint_matrixBlock [Infinite K] [FiniteDimensional F V] [LinearOrder ι] [Finite ι]
    {A : ι → Mat K n} {Φ : ι → Module.End F V}
    (X P : Submodule K (Mat K n)) {U W : Submodule F V}
    (G : Fin N → Fin N → Mat K n) (hg : ∀ i j, G i j ∈ Normal.letters A ^ p)
    {δ : Fin N → Fin N → List ι →₀ K} (hf : ∀ i j w, w ∈ (δ i j).support → w.length ≤ p)
    (hy : LinearMap.range (columnArrow U W (fun i j => OrbitTransfer.act K Φ (δ i j))) = ⊤) :
    ∃ (D : Fin N → Fin N → Mat K n) (E : Fin N → Fin N → Module.End F V),
      finrank K (LinearMap.range (rowArrowAt X P G)) ≤
        finrank K (LinearMap.range (rowArrowAt X P D)) ∧
      (∀ i j, ∃ g : List ι →₀ K, (∀ w ∈ g.support, w.length ≤ p) ∧
        Finsupp.linearCombination K (Normal.eval A) g = D i j ∧
        (∑ w ∈ g.support, algebraMap K F (g w) • (w.map Φ).prod) = E i j) ∧
      (∀ x : Fin N → V, ∃ y : Fin N → V, (∀ i, y i ∈ W) ∧
        ∀ i, x i - (∑ j, E i j (y j)) ∈ U) := by
  classical
  let M := Finsupp.supported K K {w : List ι | w.length ≤ p}
  let L := Finsupp.linearCombination K (Normal.eval A)
  let R := Finsupp.linearCombination K (fun w : List ι => (w.map Φ).prod)
  have rep (i j : Fin N) : ∃ g ∈ M, L g = G i j := by
    have hm := hg i j
    rw [Normal.span_normal] at hm
    obtain ⟨g,hg',he⟩ := (Finsupp.mem_span_image_iff_linearCombination K).mp hm
    refine ⟨g,(Finsupp.mem_supported K _).mpr ?_,he⟩
    intro w hw
    exact (Finset.mem_filter.mp ((Finsupp.mem_supported K g).mp hg' hw)).2
  choose g hmem hrep using rep
  have hδ (i j : Fin N) : δ i j ∈ M :=
    (Finsupp.mem_supported K _).mpr fun _ hw => hf i j _ hw
  let D := fun i j => L (δ i j)
  let H := fun i j => R (g i j)
  let E := fun i j => R (δ i j)
  have he : LinearMap.range (columnArrow U W E) = ⊤ := hy
  obtain ⟨t,ht,ht'⟩ := common_parameterAt X P U W G D H E he
  refine ⟨_,_,ht,?_,(column_full U W _).mp ht'⟩
  intro i j
  let b := g i j + t • (δ i j - g i j)
  have hb : b ∈ M := M.add_mem (hmem i j)
    (M.smul_mem t (M.sub_mem (hδ i j) (hmem i j)))
  refine ⟨b,fun _ hw => (Finsupp.mem_supported K b).mp hb hw, ?_, ?_⟩
  · change L (g i j + t • (δ i j - g i j)) = G i j + t • (L (δ i j) - G i j)
    rw [map_add,map_smul,map_sub,hrep]
  · have hr : (∑ w ∈ b.support, algebraMap K F (b w) • (w.map Φ).prod) = R b := by
      simp only [R, Finsupp.linearCombination_apply, Finsupp.sum, IsScalarTower.algebraMap_smul F]
    rw [hr]
    change R (g i j + t • (δ i j - g i j)) =
      R (g i j) + algebraMap K F t • (R (δ i j) - R (g i j))
    rw [map_add,map_smul,map_sub,IsScalarTower.algebraMap_smul F]

variable {ℓ M g u k i s h c m l e t : ℕ}
    {S : Submodule K (Mat K n)} {A : ι → Mat K n}
    {Φ : ι → Module.End F V} {U W : Submodule F V}

/-- A short orbit cover by a matrix of polynomials can be imposed at the
same time as the sharp right kernel bound. -/
theorem OrbitBand.joint [Infinite K] [FiniteDimensional F V] [LinearOrder ι] [Fintype ι]
    (data : OrbitBand S ℓ M g u k i s h c m l e p t)
    (ha : Normal.letters A = S)
    (hc : ∃ N₀ : ℕ, ∀ N ≥ N₀, ∃ f : Fin N → Fin N → List ι →₀ K,
      (∀ i j w, w ∈ (f i j).support → w.length ≤ p) ∧
      LinearMap.range (columnArrow U W (fun i j => OrbitTransfer.act K Φ (f i j))) = ⊤) :
    ∃ N > 0, ∃ (G : Fin N → Fin N → Mat K n) (H : Fin N → Fin N → Module.End F V),
      finrank K (rowKerAt (S^(l+t)) (S^(l+p)) G) + N*(h*p) ≤ N*wordDim S (l+p) ∧
      (∀ i j, ∃ z : List ι →₀ K, (∀ w ∈ z.support, w.length ≤ p) ∧
        Finsupp.linearCombination K (Normal.eval A) z = G i j ∧
        (∑ w ∈ z.support, algebraMap K F (z w) • (w.map Φ).prod) = H i j) ∧
      (∀ x : Fin N → V, ∃ y : Fin N → V, (∀ i, y i ∈ W) ∧
        ∀ i, x i - (∑ j, H i j (y j)) ∈ U) := by
  have hl : l+t+p+h ≤ ℓ := by
    have := data.span
    have := data.hu
    have := data.l_eq
    have := data.long
    omega
  have hs : (1 : Mat K n) ∈ S^p := by simpa using S.pow_mem_pow data.len.1 p
  obtain ⟨N₀,hr⟩ := rowArrowAt_realize hs (S^(l+t)) (S^(l+p))
  obtain ⟨N₁,hc⟩ := hc
  let N := N₀+N₁+1
  have hN : 0 < N := Nat.succ_pos _
  obtain ⟨G,hg,hG⟩ := hr N (by unfold N; omega)
  obtain ⟨f,hf,hy⟩ := hc N (by unfold N; omega)
  have hcut := Nat.mul_le_mul_left N (short_cut_bound data.len.1 data.tail data.ml hl)
  rw [Nat.mul_add] at hG
  have hg' : ∀ i j, G i j ∈ Normal.letters A ^ p := by rw [ha]; exact hg
  obtain ⟨D,E,hrank,hDE,hcov⟩ :=
    joint_matrixBlock (Φ := Φ) (S^(l+t)) (S^(l+p)) G hg' hf hy
  have := finrank_rowKerAt (S^(l+t)) (S^(l+p)) D
  exact ⟨N,hN,D,E,by unfold wordDim; omega,hDE,hcov⟩

end
end SubspaceLength.Linear
