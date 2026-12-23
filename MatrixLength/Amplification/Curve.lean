module

public import MatrixLength.Amplification.Moments

@[expose] public section

noncomputable section
namespace MatrixLength.Projective

abbrev Rect (F : Type*) (n m : ℕ) := Matrix (Fin n) (Fin m) F

end MatrixLength.Projective

end

noncomputable section
namespace MatrixLength.Projective
open Matrix Module Filter
variable {F : Type*} [Field F] {m n a b k : ℕ}
    {S : Set (Mat F n)} {E Y T : Mat F n} {U V : Rect F n m}

theorem full_iff_injective : U.rank = m ↔ Function.Injective U.mulVec := by
  change U.rank = m ↔ Function.Injective U.mulVecLin
  have h := U.mulVecLin.finrank_range_add_finrank_ker
  rw [finrank_pi,Fintype.card_fin] at h
  rw [← LinearMap.ker_eq_bot,← Submodule.finrank_eq_zero]
  change U.rank + _ = m at h
  omega

end MatrixLength.Projective

end

noncomputable section
namespace MatrixLength
open Matrix Module
variable {F : Type*} [Field F] {n m r k : ℕ} {S : Set (Mat F n)}
  {L R T : Mat F n}

theorem decompose_rank {M : Mat F n} (hr : M.rank = r) :
    ∃ U : Matrix (Fin n) (Fin r) F, ∃ P : Matrix (Fin r) (Fin n) F,
      U.rank = r ∧ P.rank = r ∧ M = U*P := by
  subst r
  obtain ⟨U,P,h⟩ := rank_factorization M
  have h₁ : M.rank ≤ U.rank := (congrArg Matrix.rank h).le.trans (rank_mul_le_left U P)
  have h₂ : M.rank ≤ P.rank := (congrArg Matrix.rank h).le.trans (rank_mul_le_right U P)
  exact ⟨U,P,le_antisymm U.rank_le_width h₁,le_antisymm P.rank_le_height h₂,h⟩

end MatrixLength

end

/-!
# Realizing a finite sum of simple poles

The first matrix is diagonal with an arbitrary finite list of
eigenvalues. The second is specified by a column and a row of blocks.
-/
noncomputable section
namespace MatrixLength.Amplification
open Matrix Module

variable {F : Type*} [Field F] {q n m : ℕ}
abbrev Nodes (m : ℕ) := Fin (m+1)

def unitBlock (F : Type*) [Field F] (q : ℕ) (i : Nodes m) : Mat F (size m q) :=
  col F m q i.val * row F m q i.val

def diagonal (q : ℕ) (z : Nodes m → F) : Mat F (size m q) :=
  ∑ i, z i • unitBlock F q i

def stack (L : Nodes m → Rect F q n) : Rect F (size m q) n :=
  ∑ i, col F m q i.val * L i

def side (R : Nodes m → Rect F n q) : Rect F n (size m q) :=
  ∑ i, R i * row F m q i.val

theorem diag_col (z : Nodes m → F) (q : ℕ) (i : Nodes m) :
    diagonal q z * col F m q i.val = z i • col F m q i.val := by
  rw [diagonal,Matrix.sum_mul,Finset.sum_eq_single i]
  · rw [Matrix.smul_mul,unitBlock,Matrix.mul_assoc,row_col F (by omega) (by omega),
      ite_eq_left rfl,Matrix.mul_one]
  · intro j _ hji
    rw [Matrix.smul_mul,unitBlock,Matrix.mul_assoc,row_col F (by omega) (by omega),
      ite_eq_right (fun h => hji (Fin.ext h)),Matrix.mul_zero,smul_zero]
  · simp

theorem diag_pow_col (z : Nodes m → F) (q : ℕ) (i : Nodes m) (j : ℕ) :
    diagonal q z ^ j * col F m q i.val = (z i)^j • col F m q i.val := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [pow_succ',Matrix.mul_assoc,ih,Matrix.mul_smul,diag_col,smul_smul,pow_succ]

theorem diag_pow (z : Nodes m → F) (q j : ℕ) :
    diagonal q z ^ j = ∑ i, (z i)^j • unitBlock F q i := by
  rw [← Matrix.mul_one (diagonal q z ^ j),← decompose F m q,
    ← Fin.sum_univ_eq_sum_range,Matrix.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [← Matrix.mul_assoc,diag_pow_col,Matrix.smul_mul,unitBlock]

theorem side_col (R : Nodes m → Rect F n q) (i : Nodes m) :
    side R * col F m q i.val = R i := by
  rw [side,Matrix.sum_mul,Finset.sum_eq_single i]
  · rw [Matrix.mul_assoc,row_col F (by omega) (by omega),ite_eq_left rfl,Matrix.mul_one]
  · intro j _ hji
    rw [Matrix.mul_assoc,row_col F (by omega) (by omega),ite_eq_right (fun h => hji (Fin.ext h)),Matrix.mul_zero]
  · simp

theorem row_stack (L : Nodes m → Rect F q n) (i : Nodes m) :
    row F m q i.val * stack L = L i := by
  rw [stack,Matrix.mul_sum,Finset.sum_eq_single i]
  · rw [← Matrix.mul_assoc,row_col F (by omega) (by omega),ite_eq_left rfl,Matrix.one_mul]
  · intro j _ hji
    rw [← Matrix.mul_assoc,row_col F (by omega) (by omega),ite_eq_right (fun h => hji (Fin.ext h.symm)),Matrix.zero_mul]
  · simp

theorem diag_moment (R : Nodes m → Rect F n q) (L : Nodes m → Rect F q n)
    (z : Nodes m → F) (j : ℕ) :
    side R * diagonal q z ^ j * stack L = ∑ i, z i ^ j • (R i * L i) := by
  rw [diag_pow,Matrix.mul_sum,Matrix.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  rw [Matrix.mul_smul,Matrix.smul_mul,unitBlock,← Matrix.mul_assoc,side_col,
    Matrix.mul_assoc,row_stack]

theorem full_left {R : Rect F n q} (hr : R.rank = q) : ∃ B : Rect F q n, B*R = 1 := by
  obtain ⟨g,hg⟩ := R.mulVecLin.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr (Projective.full_iff_injective.mp hr))
  refine ⟨Matrix.toLin'.symm g,?_⟩
  apply Matrix.toLin'.injective
  rw [Matrix.toLin'_mul,LinearEquiv.apply_symm_apply,Matrix.toLin'_one]
  exact hg

theorem full_right {L : Rect F q n} (hl : L.rank = q) : ∃ B : Rect F n q, L*B = 1 := by
  obtain ⟨B,hB⟩ := full_left (R := Lᵀ) (by rw [rank_transpose,hl])
  exact ⟨Bᵀ,by simpa using congrArg Matrix.transpose hB⟩

end MatrixLength.Amplification

end

/-!
# Interpolation and moment cancellation on a set of distinct nodes

The coefficient vectors of the interpolation basis polynomials
form a left inverse of the moment matrix. Taking the last column of that inverse
gives weights annihilating every power except the last one.
-/

noncomputable section
namespace MatrixLength.Amplification
open Polynomial Matrix
variable {F M : Type*} [Field F] [AddCommGroup M] [Module F M]
    {m : ℕ} [NeZero m] {T : Fin m → F}

private theorem node_poly (hT : Function.Injective T) (i : Fin m) :
    ∃ b : Fin m → F,
      (∀ j : Fin m, ∑ r : Fin m, b r * T j ^ r.val = if i = j then 1 else 0) ∧
      ∀ z : Fin m, z.val = m-1 → b z ≠ 0 := by
  let s := Finset.univ.erase i
  let p : F[X] := ∏ j ∈ s, (X - C (T j))
  have hm : p.Monic := monic_prod_X_sub_C T s
  have hd : p.natDegree = m-1 := by
    unfold p
    rw [natDegree_prod_of_monic _ _ (fun j _ => monic_X_sub_C (T j))]
    simp [s]
  have hn : 0 < m := NeZero.pos _
  have hval (j : Fin m) : p.eval (T j) = ∏ a ∈ s, (T j - T a) := by
    simp [p,eval_prod]
  have hi : p.eval (T i) ≠ 0 := by
    rw [hval]
    apply Finset.prod_ne_zero_iff.mpr
    intro j hj
    exact sub_ne_zero.mpr (fun h => (Finset.mem_erase.mp hj).1 (hT h.symm))
  refine ⟨fun r => (p.eval (T i))⁻¹ * p.coeff r.val,?_,?_⟩
  · intro j
    simp only [mul_assoc,← Finset.mul_sum]
    rw [Fin.sum_univ_eq_sum_range (fun r => p.coeff r * T j ^ r),
      ← eval_eq_sum_range' (by omega : p.natDegree < m)]
    split
    next he => subst j; exact inv_mul_cancel₀ hi
    next he =>
      have hj : p.eval (T j) = 0 := by
        rw [hval]
        exact Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨Ne.symm he,Finset.mem_univ j⟩)
          (sub_self _)
      rw [hj,mul_zero]
  intro z hz
  change (p.eval (T i))⁻¹ * p.coeff z.val ≠ 0
  rw [hz,← hd,hm.coeff_natDegree,mul_one]
  exact inv_ne_zero hi

theorem node_moments (hT : Function.Injective T) (i : Fin m) :
    ∃ b : Fin m → F, ∀ j : Fin m, ∑ r : Fin m, b r * T j ^ r.val =
      if i = j then 1 else 0 := by
  obtain ⟨b,hb,_⟩ := node_poly hT i
  exact ⟨b,hb⟩

theorem node_recover (hT : Function.Injective T) (i : Fin m) :
    ∃ b : Fin m → F, ∀ X : Fin m → M,
      ∑ r : Fin m, b r • (∑ j : Fin m, T j ^ r.val • X j) = X i := by
  obtain ⟨b,hb⟩ := node_moments hT i
  refine ⟨b,fun X => ?_⟩
  simp only [Finset.smul_sum,smul_smul]
  rw [Finset.sum_comm]
  simp only [← Finset.sum_smul,hb]
  simp

theorem node_weights_full (hT : Function.Injective T) :
    ∃ c : Fin m → F, (∀ i, c i ≠ 0) ∧
      ∀ j : ℕ, j < m → ∑ i : Fin m, c i * T i ^ j = if j = m-1 then 1 else 0 := by
  choose b hb hn using node_poly hT
  let B : Matrix (Fin m) (Fin m) F := Matrix.of b
  let V : Matrix (Fin m) (Fin m) F := Matrix.of fun r i => T i ^ r.val
  have he : B * V = 1 := by
    ext i j
    simpa only [Matrix.mul_apply,B,V,Matrix.of_apply,Matrix.one_apply] using hb i j
  have hm : 0 < m := NeZero.pos _
  let z : Fin m := ⟨m-1,by omega⟩
  refine ⟨fun i => b i z,fun i => hn i z rfl,?_⟩
  intro j hj
  have ht : V * B = 1 := mul_eq_one_comm.mp he
  have e := congrArg (fun A : Matrix (Fin m) (Fin m) F => A ⟨j,hj⟩ z) ht
  simpa only [Matrix.mul_apply,V,B,Matrix.of_apply,Matrix.one_apply,z,Fin.mk.injEq,
    mul_comm] using e

theorem node_weights (hT : Function.Injective T) :
    ∃ c : Fin m → F, (∀ i, c i ≠ 0) ∧
      ∀ j : ℕ, j < m-1 → ∑ i : Fin m, c i * T i ^ j = 0 := by
  obtain ⟨c,hc,h⟩ := node_weights_full hT
  exact ⟨c,hc,fun j hj => (h j (by omega)).trans (ite_eq_right hj.ne)⟩

end MatrixLength.Amplification

end

/-! # Recovering the original algebra from distinct scalar nodes -/
noncomputable section
namespace MatrixLength.Amplification
open Matrix Module

variable {F : Type*} [Field F] {n m q : ℕ} {z : Nodes m → F}
    {R : Nodes m → Rect F n q} {L : Nodes m → Rect F q n}

theorem unit_in (hz : Function.Injective z) (q : ℕ) (G : Subalgebra F (Mat F (size m q)))
    (hp : diagonal q z ∈ G) (i : Nodes m) : unitBlock F q i ∈ G := by
  obtain ⟨b,hb⟩ := node_recover (M := Mat F (size m q)) hz i
  rw [← hb (unitBlock F q)]
  apply G.sum_mem
  intro j _
  rw [← diag_pow]
  exact G.toSubmodule.smul_mem _ (G.pow_mem hp j.val)

theorem moments_generate (hz : Function.Injective z)
    (hg : Algebra.adjoin F (Set.range (fun i => R i * L i)) = ⊤) :
    Algebra.adjoin F (moments (diagonal q z) (stack L) (side R)) = ⊤ := by
  let G := Algebra.adjoin F (moments (diagonal q z) (stack L) (side R))
  apply top_unique
  rw [← hg]
  apply Algebra.adjoin_le
  rintro _ ⟨i,rfl⟩
  obtain ⟨b,hb⟩ := node_recover (M := Mat F n) hz i
  change R i * L i ∈ G
  rw [← hb (fun j => R j * L j)]
  apply G.sum_mem
  intro j _
  rw [← diag_moment]
  exact G.toSubmodule.smul_mem _ (show side R * diagonal q z ^ j.val * stack L ∈ G
    from Algebra.subset_adjoin ⟨j.val,rfl⟩)

theorem simple_generates (hz : Function.Injective z)
    (hg : Algebra.adjoin F (Set.range (fun i => R i * L i)) = ⊤)
    (hr : ∀ i, (R i).rank = q) (hl : ∀ i, (L i).rank = q) :
    Algebra.adjoin F ({diagonal q z,stack L * side R} : Set (Mat F (size m q))) = ⊤ := by
  let G := Algebra.adjoin F ({diagonal q z,stack L * side R} : Set (Mat F (size m q)))
  have hp : diagonal q z ∈ G := Algebra.subset_adjoin (Set.mem_insert _ _)
  have hu := unit_in hz q G hp
  have hg' := moments_generate hz hg
  have hb (i j : Nodes m) (B : Mat F q) :
      col F m q i.val * B * row F m q j.val ∈ G := by
    obtain ⟨X,hX⟩ := full_right (hl i)
    obtain ⟨Y,hY⟩ := full_left (hr j)
    have h := G.mul_mem (G.mul_mem (hu i) (moments_inner hg' (X*B*Y))) (hu j)
    have hx : unitBlock F q i * stack L * X = col F m q i.val := by
      rw [unitBlock,Matrix.mul_assoc (col F m q i.val) (row F m q i.val),row_stack,Matrix.mul_assoc,hX,Matrix.mul_one]
    have hy : Y * (side R * unitBlock F q j) = row F m q j.val := by
      rw [unitBlock,← Matrix.mul_assoc (side R),side_col,← Matrix.mul_assoc,hY,Matrix.one_mul]
    rw [← hx,← hy]
    simpa only [Matrix.mul_assoc] using h
  have hu' : ∑ i : Nodes m, col F m q i.val * row F m q i.val = 1 := by
    simpa only [← Fin.sum_univ_eq_sum_range] using decompose F m q
  apply top_unique
  intro M _
  rw [← Matrix.mul_one M,← Matrix.one_mul M,← hu',Matrix.sum_mul,Matrix.mul_sum]
  apply G.sum_mem
  intro j _
  rw [Matrix.sum_mul]
  apply G.sum_mem
  intro i _
  simpa only [Matrix.mul_assoc] using hb i j (row F m q i.val * M * col F m q j.val)

end MatrixLength.Amplification

end

/-! # Recovering each coefficient of a polynomial from its values at distinct nodes -/
noncomputable section
namespace MatrixLength.Amplification
open Matrix
variable {F M : Type*} [Field F] [AddCommGroup M] [Module F M]
    {m : ℕ} [NeZero m] {T : Fin m → F}

theorem node_dual (hT : Function.Injective T) (i : Fin m) :
    ∃ c : Fin m → F, ∀ X : Fin m → M,
      ∑ j : Fin m, c j • (∑ r : Fin m, T j ^ r.val • X r) = X i := by
  choose b hb using node_moments hT
  let B : Matrix (Fin m) (Fin m) F := Matrix.of b
  let V : Matrix (Fin m) (Fin m) F := Matrix.of fun r j => T j ^ r.val
  have he : B * V = 1 := by
    ext a j
    simpa only [Matrix.mul_apply,B,V,Matrix.of_apply,Matrix.one_apply] using hb a j
  have ht : V * B = 1 := mul_eq_one_comm.mp he
  have h (r : Fin m) : ∑ j : Fin m, b j i * T j ^ r.val = if r = i then 1 else 0 := by
    have e := congrArg (fun A : Matrix (Fin m) (Fin m) F => A r i) ht
    simpa only [Matrix.mul_apply,V,B,Matrix.of_apply,Matrix.one_apply,mul_comm] using e
  refine ⟨fun j => b j i,fun X => ?_⟩
  simp only [Finset.smul_sum,smul_smul]
  rw [Finset.sum_comm]
  simp only [← Finset.sum_smul,h]
  simp

end MatrixLength.Amplification

end

/-!
# Delays from matrices of bounded rank modulo scalars

The scalar shift may vary independently at each node. In particular
there is no need for a rational function describing those shifts.
-/
noncomputable section
namespace MatrixLength.Amplification
open Matrix Module Polynomial

variable {F : Type*} [Field F] {n m q s : ℕ} {S : Set (Mat F n)}
    {A : Polynomial (Mat F n)} {z c v : Nodes m → F}

def point (m : ℕ) (A : Polynomial (Mat F n)) (x : F) :=
  ∑ i : Nodes m, x ^ i.val • A.coeff i.val

def sample (A : Polynomial (Mat F n)) (z c v : Nodes m → F) (i : Nodes m) :=
  c i • (point m A (z i) - v i • (1 : Mat F n))

theorem sample_generates (hg : Algebra.adjoin F (Set.range A.coeff) = ⊤)
    (ht : ∀ i, s < i → A.coeff i = 0) (hs : s ≤ m)
    (hz : Function.Injective z) (hc : ∀ i, c i ≠ 0) (v : Nodes m → F) :
    Algebra.adjoin F (Set.range (sample A z c v)) = ⊤ := by
  let G := Algebra.adjoin F (Set.range (sample A z c v))
  have hm (i : Nodes m) : point m A (z i) ∈ G := by
    have hi : sample A z c v i ∈ G := Algebra.subset_adjoin (Set.mem_range_self i)
    have h := G.toSubmodule.smul_mem (c i)⁻¹ hi
    rw [sample,inv_smul_smul₀ (hc i)] at h
    exact (G.toSubmodule.sub_mem_iff_left (G.toSubmodule.smul_mem (v i) G.one_mem)).mp h
  apply top_unique
  rw [← hg]
  apply Algebra.adjoin_le
  rintro _ ⟨j,rfl⟩
  change A.coeff j ∈ G
  by_cases hj : s < j
  · rw [ht _ hj]; exact G.zero_mem
  obtain ⟨b,hb⟩ := node_dual (M := Mat F n) hz ⟨j,by omega⟩
  have he : ∑ i, b i • point m A (z i) = A.coeff j := hb (fun r => A.coeff r.val)
  rw [← he]
  exact G.sum_mem fun i _ => G.toSubmodule.smul_mem _ (hm i)

theorem sample_early (ht : ∀ i, s < i → A.coeff i = 0)
    (hw : ∀ j : ℕ, j < m → ∑ i, c i * z i ^ j = 0)
    (v : Nodes m → F) {j : ℕ} (hj : j+1 < m+1-s) :
    ∑ i, z i ^ j • sample A z c v i ∈ words S 0 := by
  have he : ∑ i, z i ^ j • (c i • point m A (z i)) = 0 := by
    simp only [point,Finset.smul_sum,smul_smul]
    rw [Finset.sum_comm]
    apply Finset.sum_eq_zero
    intro r _
    by_cases hr : s < r.val
    · simp [ht _ hr]
    have hm (i : Nodes m) : z i ^ j * (c i * z i ^ r.val) = c i * z i ^ (j+r.val) := by
      rw [pow_add,mul_left_comm]
    simp only [hm,← Finset.sum_smul,hw (j+r.val) (by omega),zero_smul]
  simp only [sample,smul_sub,Finset.sum_sub_distrib,he,zero_sub]
  apply Submodule.neg_mem
  exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _
    (Submodule.smul_mem _ _ (Submodule.smul_mem _ _ one_mem))

theorem choose_nodes [Infinite F] (h : ∀ x : F, ∃ u : F,
    (point m A x - u • (1 : Mat F n)).rank ≤ q) :
    ∃ (p : ℕ) (z v : Nodes m → F), p ≤ q ∧ Function.Injective z ∧
      ∀ i, (point m A (z i) - v i • (1 : Mat F n)).rank = p := by
  classical
  choose d hd using h
  let f : F → Fin (q+1) := fun x => ⟨_,Nat.lt_succ_of_le (hd x)⟩
  obtain ⟨p,hp⟩ := Finite.exists_infinite_fiber f
  let e := Infinite.natEmbedding (f ⁻¹' {p})
  let z : Nodes m → F := fun i => (e i.val).val
  refine ⟨p.val,z,fun i => d (z i),by omega,?_,?_⟩
  · intro i j he
    exact Fin.ext (e.injective (Subtype.ext he))
  · intro i
    exact congrArg Fin.val (show f (z i) = p from (e i.val).property)

theorem scaled_rank (B : Mat F n) {u : F} (hu : u ≠ 0) : (u • B).rank = B.rank := by
  have h (x : F) (C : Mat F n) : (x • C).rank ≤ C.rank := by
    simpa using rank_mul_le_right (x • (1 : Mat F n)) C
  exact le_antisymm (h _ _) (by simpa only [inv_smul_smul₀ hu] using h u⁻¹ (u • B))

end MatrixLength.Amplification

end

noncomputable section
namespace MatrixLength.Amplification
open Matrix Module Polynomial

variable {F : Type*} [Field F] {n m q s r b : ℕ} {S : Set (Mat F n)}
    {A : Polynomial (Mat F n)}

theorem point_mem (ha : Flat S 1 A) (m : ℕ) (x : F) : point m A x ∈ words S 1 :=
  Submodule.sum_mem _ fun _ _ => Submodule.smul_mem _ _ (ha _)

theorem realize [Infinite F] (ha : Flat S 1 A)
    (hg : Algebra.adjoin F (Set.range A.coeff) = ⊤)
    (ht : ∀ i, s < i → A.coeff i = 0) (hs : s ≤ m)
    (hc : ∀ x : F, ∃ u : F, (point m A x - u • (1 : Mat F n)).rank ≤ q) :
    ∃ p ≤ q, ∃ P : Mat F (size m p), ∃ U : Rect F (size m p) n, ∃ V : Rect F n (size m p),
      Algebra.adjoin F ({P,U*V} : Set (Mat F (size m p))) = ⊤ ∧
      Algebra.adjoin F (moments P U V) = ⊤ ∧ MomentBound S P U V (m+1-s) := by
  obtain ⟨p,z,v,hp,hz,he⟩ := choose_nodes hc
  obtain ⟨c,hn,hw⟩ := node_weights hz
  let D := sample A z c v
  have hD (i : Nodes m) : (D i).rank = p := (scaled_rank _ (hn i)).trans (he i)
  choose R L hr hl hRL using fun i => decompose_rank (hD i)
  have hd : Algebra.adjoin F (Set.range (fun i => R i * L i)) = ⊤ := by
    rw [← show D = (fun i => R i * L i) from funext hRL]
    exact sample_generates hg ht hs hz hn v
  refine ⟨p,hp,_,_,_,simple_generates hz hd hr hl,moments_generate hz hd,?_,?_⟩
  · intro j
    rw [diag_moment]
    apply Submodule.sum_mem
    intro i _
    rw [← hRL]
    exact Submodule.smul_mem _ _ (Submodule.smul_mem _ _
      (Submodule.sub_mem _ (point_mem ha _ _) (Submodule.smul_mem _ _ one_mem)))
  · intro j hj
    rw [diag_moment]
    simp only [← hRL]
    exact sample_early ht hw v hj

end MatrixLength.Amplification

end
