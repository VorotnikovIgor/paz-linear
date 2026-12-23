module

public import MatrixLength.Linear.Cuts
public import MatrixLength.Linear.Cyclic
public import MatrixLength.Orbit.Tangent

@[expose] public section

noncomputable section
namespace SubspaceLength.Linear.OrbitPrefix
open Module Cyclic

variable {K F Λ V : Type*} [Field K] [Field F] [Algebra K F]
    [AddCommGroup V] [Module F V] [Module K V] [IsScalarTower K F V]
    {q h m t a e : ℕ} {p : TwistData F q} {T : V →+ V}
    {Φ : Λ → Module.End F V} {C : Submodule F V}

theorem orbit_strict (hm : Cyclic.orbit Φ C m = ⊤)
    (hmin : ∀ j < m, Cyclic.orbit Φ C j ≠ ⊤) {j : ℕ} (hj : j < m) :
    Cyclic.orbit Φ C j < Cyclic.orbit Φ C (j+1) := by
  refine lt_of_le_not_ge (mono (Nat.le_succ j)) ?_
  intro he
  apply hmin j hj
  apply top_unique
  rw [← hm]
  exact plateau fun i _ hx => he (step i hx)

variable [FiniteDimensional F V]

theorem orbit_cost (ht : Twisted p T) (hB : ∀ i x, T (Φ i x) = Φ i (T x))
    (hT : ∀ x ∈ C, T x ∈ C) (hd : 0 < finrank F V)
    (hm : Cyclic.orbit Φ C m = ⊤) (hmin : ∀ j < m, Cyclic.orbit Φ C j ≠ ⊤)
    {j : ℕ} (hj : j ≤ m) : (j+1)*q ≤ finrank F (Cyclic.orbit Φ C j) := by
  have dvd (k : ℕ) := ht.dvd_stable _ (twist_stable ht hB hT k)
  induction j with
  | zero =>
    rw [zero_add, one_mul]
    apply Nat.le_of_dvd _ (dvd 0)
    by_contra! he
    have hb := Submodule.finrank_eq_zero.mp (Nat.eq_zero_of_le_zero he)
    have hbot : Cyclic.orbit Φ C m ≤ Cyclic.orbit Φ C 0 := by
      apply plateau
      intro i x hx
      rw [hb, Submodule.mem_bot] at hx ⊢
      rw [hx, map_zero]
    rw [hm, hb] at hbot
    have := Submodule.finrank_mono hbot
    rw [finrank_top,finrank_bot] at this
    omega
  | succ j ih =>
    have hlt := Submodule.finrank_lt_finrank_of_lt (orbit_strict hm hmin hj)
    have hcost := Nat.le_of_dvd (Nat.sub_pos_of_lt hlt) (Nat.dvd_sub (dvd (j+1)) (dvd j))
    rw [Nat.succ_mul]
    exact (Nat.add_le_add (ih (by omega)) hcost).trans (by omega)

end SubspaceLength.Linear.OrbitPrefix

end

/-!
# Expansion from a twisted seed

Let V_j be the orbit filtration and U a twist-stable subspace.
The p-th orbit of U plus the seed is contained in V_a + L_p U
as soon as p ≤ a. Each of its p steps costs at least the block
size unless it has already reached the entire space.
-/

namespace SubspaceLength.Linear.OrbitTransfer
open Module Cyclic Maximum

variable {F ι V : Type*} [Field F] [AddCommGroup V] [Module F V]
  {a k e h m p t r : ℕ} {twist : TwistData F r} {T : V →+ V}
  {Φ : ι → Module.End F V} {C R P U : Submodule F V}

private theorem orbit_le (h : C ≤ U) (m : ℕ) : Cyclic.orbit Φ C m ≤ Cyclic.orbit Φ U m := by
  apply Submodule.span_le.mpr
  rintro _ ⟨w,hw,x,hx,rfl⟩
  exact word_mem hw (h hx)

private theorem orbit_sup_le (ha : p ≤ a) :
    Cyclic.orbit Φ (C ⊔ U) p ≤ Cyclic.orbit Φ C a ⊔ Cyclic.orbit Φ U p := by
  apply Submodule.span_le.mpr
  rintro _ ⟨w,hw,x,hx,rfl⟩
  obtain ⟨v,hv,z,hz,rfl⟩ := Submodule.mem_sup.mp hx
  rw [map_add]
  exact Submodule.add_mem _ (Submodule.mem_sup_left (word_mem (hw.trans ha) hv))
    (Submodule.mem_sup_right (word_mem hw hz))

variable [FiniteDimensional F V]

/-- The orbit expansion bound only requires stability of the tested U. -/
theorem orbit_expand (ht : Twisted twist T)
    (hΦ : ∀ i x, T (Φ i x) = Φ i (T x)) (hC : ∀ x ∈ C, T x ∈ C)
    (hm : Cyclic.orbit Φ C m = ⊤) (hU : ∀ x ∈ U, T x ∈ U)
    (ha : p ≤ a) (hne : Cyclic.orbit Φ C a ⊔ Cyclic.orbit Φ U p ≠ ⊤) :
    finrank F U + p*r ≤ finrank F ↥(Cyclic.orbit Φ C a ⊔ Cyclic.orbit Φ U p) := by
  let X := Cyclic.orbit Φ (C ⊔ U)
  have hm' : X m = ⊤ := top_unique (hm.ge.trans (orbit_le le_sup_left _))
  have hle : X p ≤ Cyclic.orbit Φ C a ⊔ Cyclic.orbit Φ U p := orbit_sup_le ha
  have hstable : ∀ x ∈ C ⊔ U, T x ∈ C ⊔ U := by
    intro x hx
    obtain ⟨v,hv,z,hz,rfl⟩ := Submodule.mem_sup.mp hx
    rw [map_add]
    exact Submodule.add_mem _ (Submodule.mem_sup_left (hC v hv))
      (Submodule.mem_sup_right (hU z hz))
  have hdvd (j : ℕ) : r ∣ finrank F (X j) :=
    ht.dvd_stable _ (twist_stable ht hΦ hstable j)
  have grow (j : ℕ) (hj : j ≤ p) : finrank F U + j*r ≤ finrank F (X j) := by
    induction j with
    | zero =>
      rw [Nat.zero_mul,Nat.add_zero]
      exact Submodule.finrank_mono (le_sup_right.trans (seed_le _ _ _))
    | succ j ih =>
      have hlo : X j < X (j+1) := by
        refine lt_of_le_not_ge (mono (Nat.le_succ j)) ?_
        intro he
        apply hne
        have h : X m ≤ X j := plateau fun i _ hx => he (step i hx)
        exact top_unique (hm'.ge.trans (h.trans ((mono (by omega : j ≤ p)).trans hle)))
      have hlt := Submodule.finrank_lt_finrank_of_lt hlo
      have hcost := Nat.le_of_dvd (Nat.sub_pos_of_lt hlt) (Nat.dvd_sub (hdvd (j+1)) (hdvd j))
      have := ih (by omega)
      rw [Nat.succ_mul]
      omega
  exact (grow p le_rfl).trans (Submodule.finrank_mono hle)

theorem stable_cut (ht : Twisted twist T) (hr : 0 < r)
    (hΦ : ∀ i x, T (Φ i x) = Φ i (T x)) (hC : ∀ x ∈ C, T x ∈ C)
    (hdim : finrank F V = h*r) (hm : Cyclic.orbit Φ C m = ⊤)
    (hmin : ∀ j < m, Cyclic.orbit Φ C j ≠ ⊤)
    (he : e+m+1 = h) (hp : e < p) (ht' : e < t) (hspan : p+t < h)
    (hU : U ≤ Cyclic.orbit Φ C (m-p+e)) (hTU : ∀ x ∈ U, T x ∈ U) :
    finrank F U + finrank F V ≤
      finrank F ↥(Cyclic.orbit Φ C (m-(t-e)) ⊔ Cyclic.orbit Φ U p) +
      finrank F (Cyclic.orbit Φ C (m-p+e)) := by
  by_cases hz : Cyclic.orbit Φ C (m-(t-e)) ⊔ Cyclic.orbit Φ U p = ⊤
  · rw [hz,finrank_top]
    have := Submodule.finrank_mono hU
    omega
  have hcost := orbit_expand ht hΦ hC hm hTU (by omega : p ≤ m-(t-e)) hz
  have hd : 0 < finrank F V := by rw [hdim]; exact Nat.mul_pos (by omega) hr
  have hdom := OrbitPrefix.orbit_cost ht hΦ hC hd hm hmin (by omega : m-p+e ≤ m)
  have heq : h*r = (m-p+e+1)*r + p*r := by
    rw [← Nat.add_mul,show m-p+e+1+p = h by omega]
  omega

/-- Arrow associated with a single word, restricted to R and reduced modulo P. -/
noncomputable def wordArrow (Φ : ι → Module.End F V) (P R : Submodule F V)
    (w : {w : List ι // w.length ≤ p}) : R →ₗ[F] (V ⧸ P) :=
  P.mkQ.comp ((w.val.map Φ).prod.domRestrict R)

/-- A lower bound on orbit expansion gives the ordinary subspace
inequality for the span of restricted word arrows. -/
theorem wordArrow_cut
    (h : ∀ U ≤ R, finrank F U + finrank F V ≤
      finrank F ↥(P ⊔ Cyclic.orbit Φ U p) + finrank F R)
    (D : Submodule F R) (Z : Submodule F (V ⧸ P))
    (hm : ∀ B ∈ Submodule.span F (Set.range (wordArrow (p := p) Φ P R)), D.map B ≤ Z) :
    finrank F D + finrank F (V ⧸ P) ≤ finrank F Z + finrank F R := by
  let U := D.map R.subtype
  let W := Z.comap P.mkQ
  have hU : U ≤ R := by rintro _ ⟨x,_,rfl⟩; exact x.property
  have hP : P ≤ W := by
    intro x hx
    change P.mkQ x ∈ Z
    rw [show P.mkQ x = 0 from (Submodule.Quotient.mk_eq_zero P).mpr hx]
    exact Z.zero_mem
  have hle : P ⊔ Cyclic.orbit Φ U p ≤ W := by
    refine sup_le hP ?_
    apply Submodule.span_le.mpr
    rintro _ ⟨w,hw,_,⟨x,hx,rfl⟩,rfl⟩
    exact hm (wordArrow Φ P R ⟨w,hw⟩)
      (Submodule.subset_span (Set.mem_range_self _)) ⟨x,hx,rfl⟩
  have hZ : finrank F Z + finrank F P = finrank F W := by
    have h' := dim_map_ker W P.mkQ
    have he : W.map P.mkQ = Z := Submodule.map_comap_eq_of_surjective P.mkQ_surjective _
    rwa [he,Submodule.ker_mkQ,inf_eq_right.mpr hP] at h'
  have hu : finrank F U = finrank F D := Submodule.finrank_map_subtype_eq _ _
  have := h U hU
  have := Submodule.finrank_mono hle
  have := Submodule.finrank_quotient_add_finrank P
  omega

end SubspaceLength.Linear.OrbitTransfer

/-!
# Testing a cut on subspaces stable under a semilinear shift

Given a compressed orbit, take a maximum defect and choose a maximizer
of largest dimension. Its sum with the span of its shifted image is
again a maximizer. Consequently it is invariant under the shift.
This avoids requiring the coefficient endomorphism to be an automorphism.
-/

namespace SubspaceLength.Linear.OrbitTransfer
open Module

variable {F V ι : Type*} [Field F] [AddCommGroup V] [Module F V]
  {Φ : ι → Module.End F V} {P R : Submodule F V} {p q : ℕ}
  {T : V →+ V} {twist : TwistData F q}

private def push (T : V →+ V) (U : Submodule F V) : Submodule F V :=
  Submodule.span F (T '' (U : Set V))

private theorem mem_push {x : V} {U : Submodule F V} (hx : x ∈ U) : T x ∈ push T U :=
  Submodule.subset_span ⟨x,hx,rfl⟩

variable [FiniteDimensional F V]

private theorem push_le (ht : Twisted twist T) (U : Submodule F V) :
    finrank F (push T U) ≤ finrank F U := by
  let b := Module.finBasis F U
  let f := fun i => T (b i : V)
  have h : push T U ≤ Submodule.span F (Set.range f) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨x,hx,rfl⟩
    have hx' := congrArg (T ∘ U.subtype) (b.sum_repr ⟨x,hx⟩)
    simp only [Function.comp_apply,map_sum,map_smul,ht.scalar] at hx'
    rw [← show _ = T x from hx']
    exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _
      (Submodule.subset_span (Set.mem_range_self (f := f) i))
  simpa using (Submodule.finrank_mono h).trans (finrank_range_le_card f)

private theorem push_eq (ht : Twisted twist T) (hq : 0 < q) (U : Submodule F V) :
    finrank F (push T U) = finrank F U := by
  have hmem (j : ℕ) (x : V) (hx : x ∈ U) :
      T^[j] x ∈ (push T)^[j] U := by
    induction j with
    | zero => exact hx
    | succ j ih =>
      rw [Function.iterate_succ_apply',Function.iterate_succ_apply']
      exact mem_push ih
  have hsub : U ≤ (push T)^[q] U := by
    intro x hx
    apply (Submodule.smul_mem_iff _ twist.unit).mp
    rw [← ht.cycle]
    exact hmem q x hx
  have hle (i : ℕ) (hi : 1 ≤ i) :
      finrank F ↥((push T)^[i] U) ≤ finrank F (push T U) := by
    induction i, hi using Nat.le_induction with
    | base => exact le_rfl
    | succ i hi ih =>
      rw [Function.iterate_succ_apply']
      exact (push_le ht _).trans ih
  exact le_antisymm (push_le ht U) ((Submodule.finrank_mono hsub).trans (hle _ hq))

omit [FiniteDimensional F V] in
private theorem push_grow_le (hΦ : ∀ a x, T (Φ a x) = Φ a (T x))
    {U : Submodule F V} (hP : P ≤ push T P) :
    P ⊔ Cyclic.orbit Φ (push T U) p ≤ push T (P ⊔ Cyclic.orbit Φ U p) := by
  have comm (w : List ι) (x : V) : T ((w.map Φ).prod x) = (w.map Φ).prod (T x) := by
    induction w with
    | nil => rfl
    | cons a w ih =>
      simp only [List.map_cons,List.prod_cons,mul_apply_eq_comp,hΦ,ih]
  refine sup_le (hP.trans ?_) ?_
  · apply Submodule.span_le.mpr
    rintro _ ⟨x,hx,rfl⟩
    exact mem_push (Submodule.mem_sup_left hx)
  · apply Submodule.span_le.mpr
    rintro _ ⟨w,hw,x,hx,rfl⟩
    induction hx using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨y,hy,rfl⟩ := hx
      rw [← comm]
      exact mem_push (Submodule.mem_sup_right (Cyclic.word_mem hw hy))
    | zero => rw [map_zero]; exact Submodule.zero_mem _
    | add x y _ _ hx hy => rw [map_add]; exact Submodule.add_mem _ hx hy
    | smul c x _ hx => rw [map_smul]; exact Submodule.smul_mem _ _ hx

omit [FiniteDimensional F V] in
private theorem orbit_seed_le {U W : Submodule F V} (hle : U ≤ W) :
    Cyclic.orbit Φ U p ≤ Cyclic.orbit Φ W p := by
  apply Submodule.span_le.mpr
  rintro _ ⟨w,hw,x,hx,rfl⟩
  exact Cyclic.word_mem hw (hle hx)

private theorem orbit_submodular (P U W : Submodule F V) (Φ : ι → Module.End F V) (p : ℕ) :
    finrank F ↥(P ⊔ Cyclic.orbit Φ (U ⊔ W) p) +
      finrank F ↥(P ⊔ Cyclic.orbit Φ (U ⊓ W) p) ≤
    finrank F ↥(P ⊔ Cyclic.orbit Φ U p) + finrank F ↥(P ⊔ Cyclic.orbit Φ W p) := by
  rw [← Submodule.finrank_sup_add_finrank_inf_eq (P ⊔ Cyclic.orbit Φ U p)
    (P ⊔ Cyclic.orbit Φ W p)]
  refine Nat.add_le_add (Submodule.finrank_mono (sup_le (le_sup_left.trans le_sup_left) ?_))
    (Submodule.finrank_mono (le_inf (sup_le_sup le_rfl (orbit_seed_le inf_le_left))
      (sup_le_sup le_rfl (orbit_seed_le inf_le_right))))
  apply Submodule.span_le.mpr
  rintro _ ⟨w,hw,x,hx,rfl⟩
  obtain ⟨y,hy,z,hz,rfl⟩ := Submodule.mem_sup.mp hx
  rw [map_add]
  exact Submodule.add_mem _ (Submodule.mem_sup_left
    (Submodule.mem_sup_right (Cyclic.word_mem hw hy))) (Submodule.mem_sup_right
      (Submodule.mem_sup_right (Cyclic.word_mem hw hz)))

private theorem max_defect (D : Submodule F V → ℕ) (N : ℕ) (hD : ∀ U, D U ≤ N)
    (R : Submodule F V) :
    ∃ U ≤ R, (∀ W ≤ R, D W ≤ D U) ∧
      (∀ W ≤ R, D U ≤ D W → finrank F W ≤ finrank F U) := by
  classical
  let A := fun j => ∃ U ≤ R, D U = j
  obtain ⟨Z,hZ,hZ'⟩ := Nat.findGreatest_spec (P := A) (hD R) ⟨R,le_rfl,rfl⟩
  let B := fun j => ∃ U ≤ R, D U = Nat.findGreatest A N ∧ finrank F U = j
  obtain ⟨U,hU,hD',hu⟩ := Nat.findGreatest_spec (P := B)
    (Submodule.finrank_le Z) ⟨Z,hZ,hZ',rfl⟩
  have hi (W : Submodule F V) (hw : W ≤ R) : D W ≤ D U := by
    rw [hD']
    exact Nat.le_findGreatest (hD W) ⟨W,hw,rfl⟩
  refine ⟨U,hU,hi,?_⟩
  intro W hw he
  rw [hu]
  exact Nat.le_findGreatest (Submodule.finrank_le W)
    ⟨W,hw,(le_antisymm (hi W hw) he).trans hD',rfl⟩

/-- An orbit inequality verified only on subspaces stable under the
shift already holds for every subspace of the allowed domain. -/
theorem twist_cut (ht : Twisted twist T) (hq : 0 < q)
    (hΦ : ∀ a x, T (Φ a x) = Φ a (T x))
    (hP : ∀ x ∈ P, T x ∈ P) (hR : ∀ x ∈ R, T x ∈ R)
    (h : ∀ U ≤ R, (∀ x ∈ U, T x ∈ U) →
      finrank F U + finrank F V ≤ finrank F ↥(P ⊔ Cyclic.orbit Φ U p) + finrank F R) :
    ∀ U ≤ R, finrank F U + finrank F V ≤
      finrank F ↥(P ⊔ Cyclic.orbit Φ U p) + finrank F R := by
  let L := fun U => P ⊔ Cyclic.orbit Φ U p
  let D := fun U : Submodule F V => finrank F U + finrank F V - finrank F (L U)
  obtain ⟨U,hu,hmax,hgreat⟩ := max_defect D (finrank F V + finrank F V)
    (fun W => (Nat.sub_le ..).trans (Nat.add_le_add_right (Submodule.finrank_le W) _)) R
  have htp : push T P ≤ P := by
    apply Submodule.span_le.mpr
    rintro _ ⟨x,hx,rfl⟩
    exact hP x hx
  have hpt : P ≤ push T P :=
    (Submodule.eq_of_le_of_finrank_le htp (push_eq ht hq P).ge).ge
  let W := push T U
  have hw : W ≤ R := by
    apply Submodule.span_le.mpr
    rintro _ ⟨x,hx,rfl⟩
    exact hR x (hu hx)
  have he : finrank F (L W) ≤ finrank F (L U) :=
    (Submodule.finrank_mono (push_grow_le hΦ hpt)).trans (push_le ht _)
  have hwu : finrank F W = finrank F U := push_eq ht hq U
  have hjoin : D U ≤ D (U ⊔ W) := by
    have hmeet := hmax (U ⊓ W) (inf_le_left.trans hu)
    have hs := Submodule.finrank_sup_add_finrank_inf_eq U W
    have hs' : finrank F (L (U ⊔ W)) + finrank F (L (U ⊓ W)) ≤
        finrank F (L U) + finrank F (L W) := orbit_submodular P U W Φ p
    have hle := Submodule.finrank_le (L U)
    unfold D at *
    omega
  have hstable : ∀ x ∈ U, T x ∈ U := by
    have hsum := Submodule.eq_of_le_of_finrank_le le_sup_left (hgreat _ (sup_le hu hw) hjoin)
    exact fun _ hx => (show W ≤ U from le_sup_right.trans hsum.ge) (mem_push hx)
  intro Y hy
  have h₁ := hmax Y hy
  have h₂ := h U hu hstable
  change finrank F Y + finrank F V ≤ finrank F (L Y) + finrank F R
  change finrank F U + finrank F V ≤ finrank F (L U) + finrank F R at h₂
  unfold D at h₁
  omega

end SubspaceLength.Linear.OrbitTransfer

/-!
# Legal maps as linear combinations of single blocks

The same family of arrows can be placed independently at every
position. This description applies also to rectangular arrows
and does not require finite-dimensional vector spaces.
-/

namespace SubspaceLength.Linear.OrbitTransfer

variable {F U V : Type*} [Field F] [AddCommGroup U] [Module F U]
  [AddCommGroup V] [Module F V] {ι : Type*} {N : ℕ}

theorem block_span (A : ι → U →ₗ[F] V) {G : (Fin N → U) →ₗ[F] (Fin N → V)}
    (h : Maximum.Legal (Submodule.span F (Set.range A)) G) :
    G ∈ Submodule.span F (Set.range (fun x : Fin N × Fin N × ι =>
      Maximum.insert (A x.2.2) x.1 x.2.1)) := by
  let D := Submodule.span F (Set.range (fun x : Fin N × Fin N × ι =>
    Maximum.insert (A x.2.2) x.1 x.2.1))
  have hs (i j : Fin N) : Maximum.insert (Maximum.coord G i j) i j ∈ D := by
    let R : (U →ₗ[F] V) →ₗ[F] ((Fin N → U) →ₗ[F] (Fin N → V)) :=
      { toFun := fun B => Maximum.insert B i j
        map_add' := by
          intro B C
          apply LinearMap.ext
          intro x
          simp [Maximum.insert, Pi.single_add]
        map_smul' := by
          intro a B
          apply LinearMap.ext
          intro x
          simp [Maximum.insert, Pi.single_smul'] }
    have hm : Submodule.span F (Set.range A) ≤ D.comap R := by
      apply Submodule.span_le.mpr
      rintro _ ⟨a,rfl⟩
      exact Submodule.subset_span ⟨(i,j,a),rfl⟩
    exact hm (h i j)
  have he : G = ∑ j, ∑ i, Maximum.insert (Maximum.coord G i j) i j := by
    apply LinearMap.ext
    intro x
    rw [LinearMap.sum_apply]
    calc
      G x = G (∑ j, Pi.single j (x j)) := by rw [Finset.univ_sum_single]
      _ = _ := by
        rw [map_sum]
        apply Finset.sum_congr rfl
        intro j _
        rw [LinearMap.sum_apply]
        exact (Finset.univ_sum_single (G (Pi.single j (x j)))).symm
  rw [he]
  exact D.sum_mem fun j _ => D.sum_mem fun i _ => hs i j

end SubspaceLength.Linear.OrbitTransfer

/-!
# Surjectivity of large block matrices

Suppose a space of arrows has no pair of subspaces whose common
image has larger codimension than the input. A maximal block matrix
then has full row rank. The eventual block rank theorem gives such
a matrix at every sufficiently large size.
-/

namespace SubspaceLength.Linear.OrbitTransfer
open Module Maximum

variable {F V W : Type*} [Field F] [AddCommGroup V] [Module F V]
  [AddCommGroup W] [Module F W] [FiniteDimensional F V] [FiniteDimensional F W]

theorem block_surj [Infinite F] (L : Submodule F (V →ₗ[F] W))
    (h : ∀ U : Submodule F V, ∀ Z : Submodule F W, (∀ B ∈ L, U.map B ≤ Z) →
      finrank F U + finrank F W ≤ finrank F Z + finrank F V) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀, ∃ G : (Fin N → V) →ₗ[F] (Fin N → W),
      Maximum.Legal L G ∧ LinearMap.range G = ⊤ := by
  obtain ⟨r,N₀,hr⟩ := blockRank_stable L
  refine ⟨N₀,fun N hN => ?_⟩
  obtain ⟨G,hG,hg⟩ := blockRank_attained L N
  refine ⟨G,hG,?_⟩
  have hm := maximal_of_top_rank hG (h := r)
    (by rw [Fintype.card_fin,hg]; exact (hr N).2 hN) (fun q => (hr q).1)
  obtain ⟨U,Z,hmap,hker⟩ := hm.cut
  have hdim := Nat.mul_le_mul_left N (h U Z hmap)
  have hnull := G.finrank_range_add_finrank_ker
  apply Submodule.eq_top_of_finrank_eq
  refine le_antisymm (Submodule.finrank_le _) ?_
  rw [finrank_pi_fintype F (M := fun _ : Fin N => V)] at hnull
  rw [finrank_pi_fintype F (M := fun _ : Fin N => W)]
  simp only [Finset.sum_const, Finset.card_univ, smul_eq_mul, Fintype.card_fin,
    Nat.mul_add] at hnull hdim hker ⊢
  omega

end SubspaceLength.Linear.OrbitTransfer

/-!
# Block surjections with ground-field coefficients

The cut inequality gives a block surjection over the extension field.
Expanding it in single-coordinate arrows, we can specialize the
coefficients to the infinite ground field and retain surjectivity.
-/

namespace SubspaceLength.Linear.OrbitTransfer
open Module Maximum

variable {F U V ι : Type*} [Field F] [AddCommGroup U] [Module F U]
  [AddCommGroup V] [Module F V] [FiniteDimensional F U] [FiniteDimensional F V]

theorem block_descent (K : Type*) [Field K] [Infinite K] [Algebra K F] (A : ι → U →ₗ[F] V)
    (h : ∀ D : Submodule F U, ∀ Z : Submodule F V, (∀ B ∈ Submodule.span F (Set.range A), D.map B ≤ Z) →
      finrank F D + finrank F V ≤ finrank F Z + finrank F U) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀, ∃ G : (Fin N → U) →ₗ[F] (Fin N → V),
      (∀ i j, ∃ f : ι →₀ K,
        (∑ w ∈ f.support, algebraMap K F (f w) • A w) = Maximum.coord G i j) ∧
      LinearMap.range G = ⊤ := by
  let : Infinite F := Infinite.of_injective _ (algebraMap K F).injective
  let : Module K V := Module.compHom V (algebraMap K F)
  let : IsScalarTower K F V := IsScalarTower.of_algebraMap_smul fun _ _ => rfl
  obtain ⟨N₀,hN₀⟩ := block_surj (Submodule.span F (Set.range A))
    h
  refine ⟨N₀,fun N hN => ?_⟩
  obtain ⟨G,hG,hg⟩ := hN₀ N hN
  let B := fun x : Fin N × Fin N × ι => Maximum.insert (A x.2.2) x.1 x.2.1
  obtain ⟨f,hf⟩ := linear_descent (K := K) B ⟨G,block_span A hG,hg⟩
  refine ⟨_,?_,hf⟩
  intro i j
  let P : ((Fin N → U) →ₗ[F] (Fin N → V)) →ₗ[F] (U →ₗ[F] V) :=
    { toFun := fun L => Maximum.coord L i j
      map_add' := by intros; rfl
      map_smul' := by intros; rfl }
  have hs (x : Fin N × Fin N × ι) : P (B x) ∈ Submodule.span K (Set.range A) := by
    by_cases hi : i = x.1
    · by_cases hj : x.2.1 = j
      · suffices he : P (B x) = A x.2.2 from
          he.symm ▸ (show A x.2.2 ∈ Submodule.span K (Set.range A) from
            Submodule.subset_span (Set.mem_range_self _))
        apply LinearMap.ext
        intro u
        simp [P,B,Maximum.coord,Maximum.insert,hi,hj]
      · convert (Submodule.span K (Set.range A)).zero_mem using 1
        apply LinearMap.ext
        intro u
        simp [P,B,Maximum.coord,Maximum.insert,hi,hj]
    · convert (Submodule.span K (Set.range A)).zero_mem using 1
      apply LinearMap.ext
      intro u
      simp [P,B,Maximum.coord,Maximum.insert,hi]
  have hin : P (∑ x ∈ f.support, algebraMap K F (f x) • B x) ∈
      Submodule.span K (Set.range A) := by
    rw [map_sum]
    exact Submodule.sum_mem _ fun x _ => by
      rw [map_smul, IsScalarTower.algebraMap_smul F]
      exact Submodule.smul_mem _ _ (hs x)
  obtain ⟨g,hg⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp hin
  refine ⟨g,?_⟩
  rw [Finsupp.sum] at hg
  simp only [IsScalarTower.algebraMap_smul F] at hg ⊢
  exact hg

end SubspaceLength.Linear.OrbitTransfer
