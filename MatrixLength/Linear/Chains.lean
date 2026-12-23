module

public import MatrixLength.Linear.Profiles

@[expose] public section

namespace SubspaceLength.Linear

open Module
open scoped Pointwise

variable {K : Type*} [Field K] {n : ℕ}
  {S P R U W P' R' U' W' : Submodule K (Mat K n)}

/-- Optimality among all pairs satisfying the three containment conditions. -/
structure OptimalCut (S P R U W : Submodule K (Mat K n)) : Prop where
  inside : U ≤ R
  lower : P ≤ W
  right : U * S ≤ W
  minimal : ∀ U' W' : Submodule K (Mat K n), U' ≤ R → P ≤ W' → U' * S ≤ W' →
    finrank K W - finrank K U ≤ finrank K W' - finrank K U'

structure GreatestCut (S P R U W : Submodule K (Mat K n)) : Prop extends
    OptimalCut S P R U W where
  greatest : ∀ U' W' : Submodule K (Mat K n), OptimalCut S P R U' W' → U' ≤ U ∧ W' ≤ W

structure LeastCut (S P R U W : Submodule K (Mat K n)) : Prop extends
    OptimalCut S P R U W where
  least : ∀ U' W' : Submodule K (Mat K n), OptimalCut S P R U' W' → U ≤ U' ∧ W ≤ W'

private theorem cut_finrank_le (hs : (1 : Mat K n) ∈ S) (hr : U * S ≤ W) :
    finrank K U ≤ finrank K W := by
  apply Submodule.finrank_mono
  intro A hA
  exact hr (by simpa only [mul_one] using Submodule.mul_mem_mul hA hs)

theorem OptimalCut.eq_sup (h : OptimalCut S P R U W) (hs : (1 : Mat K n) ∈ S) :
    W = U * S ⊔ P := by
  have hl := sup_le h.right h.lower
  have h₁ := h.minimal U (U * S ⊔ P) h.inside le_sup_right le_sup_left
  have h₂ := cut_finrank_le hs (show U * S ≤ U * S ⊔ P from le_sup_left)
  exact (Submodule.eq_of_le_of_finrank_le hl (by omega)).symm

theorem OptimalCut.rank_eq {X : ℕ → Submodule K (Mat K n)} {i s : ℕ}
    (h : OptimalCut S (X i) (X s) U W) :
    finrank K W - finrank K U = minCutRank S X i s := by
  apply le_antisymm
  · obtain ⟨V, hV, he⟩ := minCutRank_attained S X i s
    exact (h.minimal V (V * S ⊔ X i) hV le_sup_right le_sup_left).trans he.le
  · exact (minCutRank_le S X i h.inside).trans
      (Nat.sub_le_sub_right (Submodule.finrank_mono (sup_le h.right h.lower)) _)

theorem optimalCut_of_rank {X : ℕ → Submodule K (Mat K n)} {i s : ℕ}
    (hi : U ≤ X s) (hl : X i ≤ W) (hr : U * S ≤ W)
    (he : finrank K W - finrank K U = minCutRank S X i s) :
    OptimalCut S (X i) (X s) U W := by
  refine ⟨hi, hl, hr, ?_⟩
  intro V Y hV hY hr'
  exact he.le.trans ((minCutRank_le S X i hV).trans
    (Nat.sub_le_sub_right (Submodule.finrank_mono (sup_le hr' hY)) _))

theorem exists_optimalCut (S P R : Submodule K (Mat K n)) :
    ∃ U W, OptimalCut S P R U W := by
  have hn : (Set.Iic R).Nonempty := ⟨R, Set.mem_Iic.mpr le_rfl⟩
  obtain ⟨U, hU, he⟩ := Nat.sInf_mem (hn.image (minCutCost S P))
  refine ⟨U, U * S ⊔ P, hU, le_sup_right, le_sup_left, ?_⟩
  intro V Y hV hY hr
  have hmin : minCutCost S P U ≤ minCutCost S P V :=
    he.le.trans (Nat.sInf_le ⟨V, hV, rfl⟩)
  exact hmin.trans (Nat.sub_le_sub_right (Submodule.finrank_mono (sup_le hr hY)) _)

private theorem dim_map_add_dim_inf_ker (U : Submodule K (Mat K n))
    (f : Mat K n →ₗ[K] Mat K n) :
    finrank K ↥(U.map f) + finrank K ↥(U ⊓ LinearMap.ker f) = finrank K U := by
  have hr := (f.comp U.subtype).finrank_range_add_finrank_ker
  rw [LinearMap.range_comp, Submodule.range_subtype, LinearMap.ker_comp,
    (Submodule.equivMapOfInjective U.subtype U.subtype_injective
      ((LinearMap.ker f).comap U.subtype)).finrank_eq, Submodule.map_comap_subtype] at hr
  exact hr

/-- Rank-nullity for the map from the direct sum of two input spaces
    sending a pair of matrices to f applied to the first plus the second. -/
theorem finrank_inf_comap_add_finrank_sup_map (U U' : Submodule K (Mat K n))
    (f : Mat K n →ₗ[K] Mat K n) :
    finrank K ↥(U ⊓ U'.comap f) + finrank K ↥(U' ⊔ U.map f) =
      finrank K U + finrank K U' := by
  have hk : LinearMap.ker f ≤ U'.comap f := by
    intro B hB
    change f B ∈ U'
    rw [LinearMap.mem_ker.mp hB]
    exact U'.zero_mem
  have h₁ := dim_map_add_dim_inf_ker U f
  have h₂ := dim_map_add_dim_inf_ker (U ⊓ U'.comap f) f
  rw [← Submodule.map_inf_eq_map_inf_comap, inf_assoc, inf_eq_right.mpr hk] at h₂
  have h₃ := Submodule.finrank_sup_add_finrank_inf_eq (U.map f) U'
  rw [sup_comm U' (U.map f)]
  omega

private theorem differences {u w u' w' a b c d : ℕ}
    (h₁ : u ≤ w) (h₂ : u' ≤ w') (h₃ : a ≤ b) (h₄ : c ≤ d)
    (hu : a + c = u + u') (hw : b + d = w + w')
    (ha : w - u ≤ b - a) (hc : w' - u' ≤ d - c) :
    b - a = w - u ∧ d - c = w' - u' := by omega

/-- Formula (4). No invertibility of A or nesting of the parameters is needed. -/
theorem OptimalCut.transport (h : OptimalCut S P R U W) (h' : OptimalCut S P' R' U' W')
    (hs : (1 : Mat K n) ∈ S) (A : Mat K n)
    (hU : U.map (LinearMap.mulLeft K A) ≤ R')
    (hP : P.map (LinearMap.mulLeft K A) ≤ W') :
    OptimalCut S P R (U ⊓ U'.comap (LinearMap.mulLeft K A))
      (W ⊓ W'.comap (LinearMap.mulLeft K A)) ∧
    OptimalCut S P' R' (U' ⊔ U.map (LinearMap.mulLeft K A))
      (W' ⊔ W.map (LinearMap.mulLeft K A)) := by
  let F := LinearMap.mulLeft K A
  have hiR : U ⊓ U'.comap F ≤ R := inf_le_left.trans h.inside
  have hiP : P ≤ W ⊓ W'.comap F := le_inf h.lower (Submodule.map_le_iff_le_comap.mp hP)
  have hiS : (U ⊓ U'.comap F) * S ≤ W ⊓ W'.comap F := by
    apply Submodule.mul_le.mpr
    intro B hB C hC
    refine ⟨h.right (Submodule.mul_mem_mul hB.1 hC), ?_⟩
    change A * (B * C) ∈ W'
    rw [← mul_assoc]
    exact h'.right (Submodule.mul_mem_mul (show A * B ∈ U' from hB.2) hC)
  have huR : U' ⊔ U.map F ≤ R' := sup_le h'.inside hU
  have huP : P' ≤ W' ⊔ W.map F := h'.lower.trans le_sup_left
  have huS : (U' ⊔ U.map F) * S ≤ W' ⊔ W.map F := by
    rw [Submodule.sup_mul]
    refine sup_le_sup h'.right (Submodule.mul_le.mpr ?_)
    rintro _ ⟨B, hB, rfl⟩ C hC
    exact ⟨B * C, h.right (Submodule.mul_mem_mul hB hC), (mul_assoc A B C).symm⟩
  obtain ⟨hi, hu⟩ := differences (cut_finrank_le hs h.right) (cut_finrank_le hs h'.right)
    (cut_finrank_le hs hiS) (cut_finrank_le hs huS)
    (finrank_inf_comap_add_finrank_sup_map U U' F)
    (finrank_inf_comap_add_finrank_sup_map W W' F)
    (h.minimal _ _ hiR hiP hiS) (h'.minimal _ _ huR huP huS)
  exact ⟨⟨hiR, hiP, hiS, fun V Y hV hY hr => hi.le.trans (h.minimal V Y hV hY hr)⟩,
    ⟨huR, huP, huS, fun V Y hV hY hr => hu.le.trans (h'.minimal V Y hV hY hr)⟩⟩

theorem transport_to_greatest (h : OptimalCut S P R U W) (h' : GreatestCut S P' R' U' W')
    (hs : (1 : Mat K n) ∈ S) (A : Mat K n)
    (hU : U.map (LinearMap.mulLeft K A) ≤ R')
    (hP : P.map (LinearMap.mulLeft K A) ≤ W') :
    U.map (LinearMap.mulLeft K A) ≤ U' ∧ W.map (LinearMap.mulLeft K A) ≤ W' := by
  obtain ⟨hu, hw⟩ := h'.greatest _ _ (h.transport h'.toOptimalCut hs A hU hP).2
  exact ⟨le_sup_right.trans hu, le_sup_right.trans hw⟩

theorem transport_from_least (h : LeastCut S P R U W) (h' : OptimalCut S P' R' U' W')
    (hs : (1 : Mat K n) ∈ S) (A : Mat K n)
    (hU : U.map (LinearMap.mulLeft K A) ≤ R')
    (hP : P.map (LinearMap.mulLeft K A) ≤ W') :
    U.map (LinearMap.mulLeft K A) ≤ U' ∧ W.map (LinearMap.mulLeft K A) ≤ W' := by
  obtain ⟨hu, hw⟩ := h.least _ _ (h.toOptimalCut.transport h' hs A hU hP).1
  exact ⟨Submodule.map_le_iff_le_comap.mpr (hu.trans inf_le_right),
    Submodule.map_le_iff_le_comap.mpr (hw.trans inf_le_right)⟩

private theorem transport_space (T : Submodule K (Mat K n)) (hU : T * U ≤ R')
    (hP : T * P ≤ W')
    (h : ∀ A : Mat K n, U.map (LinearMap.mulLeft K A) ≤ R' →
      P.map (LinearMap.mulLeft K A) ≤ W' →
      U.map (LinearMap.mulLeft K A) ≤ U' ∧ W.map (LinearMap.mulLeft K A) ≤ W') :
    T * U ≤ U' ∧ T * W ≤ W' := by
  have ha : ∀ A ∈ T, U.map (LinearMap.mulLeft K A) ≤ U' ∧
      W.map (LinearMap.mulLeft K A) ≤ W' := by
    intro A hA
    apply h A
    · rintro _ ⟨B, hB, rfl⟩
      exact hU (Submodule.mul_mem_mul hA hB)
    · rintro _ ⟨B, hB, rfl⟩
      exact hP (Submodule.mul_mem_mul hA hB)
  exact ⟨Submodule.mul_le.mpr (fun A hA B hB => (ha A hA).1 ⟨B, hB, rfl⟩),
    Submodule.mul_le.mpr (fun A hA B hB => (ha A hA).2 ⟨B, hB, rfl⟩)⟩

theorem transport_space_to_greatest (h : OptimalCut S P R U W)
    (h' : GreatestCut S P' R' U' W') (hs : (1 : Mat K n) ∈ S)
    (T : Submodule K (Mat K n)) (hU : T * U ≤ R') (hP : T * P ≤ W') :
    T * U ≤ U' ∧ T * W ≤ W' :=
  transport_space T hU hP (transport_to_greatest h h' hs)

theorem transport_space_from_least (h : LeastCut S P R U W)
    (h' : OptimalCut S P' R' U' W') (hs : (1 : Mat K n) ∈ S)
    (T : Submodule K (Mat K n)) (hU : T * U ≤ R') (hP : T * P ≤ W') :
    T * U ≤ U' ∧ T * W ≤ W' :=
  transport_space T hU hP (transport_from_least h h' hs)

/-- In particular, for ordered parameters the intersection and sum are
    optimal at the smaller and larger parameters, respectively. -/
theorem OptimalCut.inf_sup (h : OptimalCut S P R U W) (h' : OptimalCut S P' R' U' W')
    (hs : (1 : Mat K n) ∈ S) (hP : P ≤ P') (hR : R ≤ R') :
    OptimalCut S P R (U ⊓ U') (W ⊓ W') ∧ OptimalCut S P' R' (U ⊔ U') (W ⊔ W') := by
  have he : LinearMap.mulLeft K (1 : Mat K n) = LinearMap.id := by
    apply LinearMap.ext
    intro B
    exact one_mul B
  have hu : U.map (LinearMap.mulLeft K (1 : Mat K n)) ≤ R' := by
    rw [he, Submodule.map_id]
    exact h.inside.trans hR
  have hp : P.map (LinearMap.mulLeft K (1 : Mat K n)) ≤ W' := by
    rw [he, Submodule.map_id]
    exact hP.trans h'.lower
  have ht := h.transport h' hs 1 hu hp
  rw [he, Submodule.map_id, Submodule.map_id, Submodule.comap_id, Submodule.comap_id,
    sup_comm U' U, sup_comm W' W] at ht
  exact ht

theorem LeastCut.mono (h : LeastCut S P R U W) (h' : LeastCut S P' R' U' W')
    (hs : (1 : Mat K n) ∈ S) (hP : P ≤ P') (hR : R ≤ R') :
    U ≤ U' ∧ W ≤ W' := by
  obtain ⟨hu, hw⟩ := h.least _ _ (h.toOptimalCut.inf_sup h'.toOptimalCut hs hP hR).1
  exact ⟨hu.trans inf_le_right, hw.trans inf_le_right⟩

private theorem right_mono (h : OptimalCut S P R U W) (h' : OptimalCut S P R U' W')
    (hs : (1 : Mat K n) ∈ S) (hu : U ≤ U') : W ≤ W' := by
  rw [h.eq_sup hs]
  refine sup_le (Submodule.mul_le.mpr ?_) h'.lower
  exact fun _ hB _ hC => h'.right (Submodule.mul_mem_mul (hu hB) hC)

theorem exists_greatestCut (P R : Submodule K (Mat K n)) (hs : (1 : Mat K n) ∈ S) :
    ∃ U W, GreatestCut S P R U W := by
  let dims : Set ℕ := {d | ∃ U W, OptimalCut S P R U W ∧ finrank K U = d}
  have hn : dims.Nonempty := by
    obtain ⟨U, W, h⟩ := exists_optimalCut S P R
    exact ⟨_, U, W, h, rfl⟩
  have hb : BddAbove dims := by
    refine ⟨finrank K R, ?_⟩
    rintro _ ⟨U, W, h, rfl⟩
    exact Submodule.finrank_mono h.inside
  obtain ⟨U, W, h, he⟩ := Nat.sSup_mem hn hb
  refine ⟨U, W, h, ?_⟩
  intro V Y h'
  have hj := (h.inf_sup h' hs le_rfl le_rfl).2
  have hdim : finrank K ↥(U ⊔ V) ≤ finrank K U :=
    (le_csSup hb ⟨_, _, hj, rfl⟩).trans he.ge
  have hu : V ≤ U :=
    le_sup_right.trans (Submodule.eq_of_le_of_finrank_le le_sup_left hdim).ge
  exact ⟨hu, right_mono h' h hs hu⟩

theorem exists_leastCut (P R : Submodule K (Mat K n)) (hs : (1 : Mat K n) ∈ S) :
    ∃ U W, LeastCut S P R U W := by
  let dims : Set ℕ := {d | ∃ U W, OptimalCut S P R U W ∧ finrank K U = d}
  have hn : dims.Nonempty := by
    obtain ⟨U, W, h⟩ := exists_optimalCut S P R
    exact ⟨_, U, W, h, rfl⟩
  obtain ⟨U, W, h, he⟩ := Nat.sInf_mem hn
  refine ⟨U, W, h, ?_⟩
  intro V Y h'
  have hj := (h.inf_sup h' hs le_rfl le_rfl).1
  have hdim : finrank K U ≤ finrank K ↥(U ⊓ V) :=
    he.le.trans (Nat.sInf_le ⟨_, _, hj, rfl⟩)
  have hu : U ≤ V :=
    (Submodule.eq_of_le_of_finrank_le inf_le_left hdim).ge.trans inf_le_right
  exact ⟨hu, right_mono h h' hs hu⟩

end SubspaceLength.Linear

namespace SubspaceLength.Linear

open Module
open scoped Pointwise
variable {K : Type*} [Field K] {n : ℕ}
  {S P R U W T : Submodule K (Mat K n)}

theorem OptimalCut.enlarge_lower (h : OptimalCut S P R U W)
    {P' : Submodule K (Mat K n)} (hp : P ≤ P') (hw : P' ≤ W) :
    OptimalCut S P' R U W :=
  ⟨h.inside, hw, h.right, fun _ _ hv hy => h.minimal _ _ hv (hp.trans hy)⟩

/-- No proper enlargement within R can have the same right image. -/
theorem OptimalCut.closed (h : OptimalCut S P R U W) (hs : (1 : Mat K n) ∈ S)
    {V : Submodule K (Mat K n)} (hv : V ≤ R) (hr : V * S ≤ W) : V ≤ U := by
  have h₁ : (U ⊔ V) * S ≤ W := by rw [Submodule.sup_mul]; exact sup_le h.right hr
  have h₂ := h.minimal (U ⊔ V) W (sup_le h.inside hv) h.lower h₁
  have h₃ : U ⊔ V ≤ W := by
    intro A hA
    exact h₁ (by simpa only [mul_one] using Submodule.mul_mem_mul hA hs)
  have h₄ := Submodule.finrank_mono h₃
  have he : U = U ⊔ V := Submodule.eq_of_le_of_finrank_le le_sup_left (by omega)
  exact le_sup_right.trans he.ge

end SubspaceLength.Linear

namespace SubspaceLength.Linear

open Module
open scoped Pointwise

variable {K : Type*} [Field K] {n i j k r s t : ℕ}
  {S B C V : Submodule K (Mat K n)}
  {X U W : ℕ → Submodule K (Mat K n)}

/-- At a horizontal equality the second component contains the larger layer. -/
theorem GreatestCut.cover_of_eq (h : GreatestCut S (X i) (X s) B C)
    (hm : Monotone X) (hij : i ≤ j) (he : minCutRank S X i s = minCutRank S X j s) :
    X j ≤ C := by
  obtain ⟨Y, Z, h'⟩ := exists_optimalCut S (X j) (X s)
  have ho : OptimalCut S (X i) (X s) Y Z :=
    optimalCut_of_rank h'.inside ((hm hij).trans h'.lower) h'.right (h'.rank_eq.trans he.symm)
  exact h'.lower.trans (h.greatest Y Z ho).2

/-- The upper layer may vary freely. The horizontal equality is imposed
    only at k, and all growth conclusions start there. -/
structure GreatestChain (S : Submodule K (Mat K n))
    (X U W : ℕ → Submodule K (Mat K n)) (i k : ℕ) : Prop where
  one : (1 : Mat K n) ∈ S
  left : ∀ j, S * X j ≤ X (j+1)
  right : ∀ j, X j * S ≤ X (j+1)
  index : i < k
  flat : minCutRank S X i k = minCutRank S X (i+1) k
  cut : ∀ s, GreatestCut S (X i) (X s) (U s) (W s)

theorem exists_greatestChain (hs : (1 : Mat K n) ∈ S)
    (hl : ∀ j, S * X j ≤ X (j+1)) (hr : ∀ j, X j * S ≤ X (j+1))
    (hi : i < k) (he : minCutRank S X i k = minCutRank S X (i+1) k) :
    ∃ U W, GreatestChain S X U W i k := by
  choose U W h using (fun s => exists_greatestCut (X i) (X s) hs)
  exact ⟨U, W, hs, hl, hr, hi, he, h⟩

private theorem filtration_mono (hs : (1 : Mat K n) ∈ S)
    (hr : ∀ j, X j * S ≤ X (j+1)) : Monotone X := by
  apply monotone_nat_of_le_succ
  intro j A hA
  exact hr j (by simpa only [mul_one] using Submodule.mul_mem_mul hA hs)

private theorem orbit_le {Y : ℕ → Submodule K (Mat K n)}
    (hb : B ≤ Y k) (hstep : ∀ s, k ≤ s → S * Y s ≤ Y (s+1)) (hks : k ≤ s) :
    S ^ (s-k) * B ≤ Y s := by
  induction s, hks using Nat.le_induction with
  | base => simpa only [Nat.sub_self, pow_zero, one_mul] using hb
  | succ s hks ih =>
    rw [Nat.succ_sub hks, pow_succ', mul_assoc]
    exact Submodule.mul_le.mpr fun _ hA _ hB => hstep s hks (Submodule.mul_mem_mul hA (ih hB))

namespace GreatestChain

variable (h : GreatestChain S X U W i k)
include h

theorem mono_X : Monotone X := filtration_mono h.one h.right

theorem rank_eq (s : ℕ) : finrank K (W s) - finrank K (U s) = minCutRank S X i s :=
  (h.cut s).toOptimalCut.rank_eq

theorem cover_W (hks : k ≤ s) : X (i+1) ≤ W s :=
  (h.cut s).cover_of_eq h.mono_X (Nat.le_succ i)
    (minCutRank_eq_rows h.one h.mono_X (Nat.le_succ i) hks h.flat)

theorem step (hks : k ≤ s) : S * U s ≤ U (s+1) ∧ S * W s ≤ W (s+1) := by
  apply transport_space_to_greatest (h.cut s).toOptimalCut (h.cut (s+1)) h.one
  · exact Submodule.mul_le.mpr fun _ hA _ hB =>
      h.left s (Submodule.mul_mem_mul hA ((h.cut s).inside hB))
  · exact (h.left i).trans (h.cover_W (hks.trans (Nat.le_succ s)))

theorem step_U (hks : k ≤ s) : S * U s ≤ U (s+1) := (h.step hks).1

theorem step_W (hks : k ≤ s) : S * W s ≤ W (s+1) := (h.step hks).2

theorem orbit_W (hks : k ≤ s) : S ^ (s-k) * X (i+1) ≤ W s :=
  orbit_le (h.cover_W le_rfl) (fun _ => h.step_W) hks

theorem rank_eq_of_cover (hij : i ≤ j) (hW : X j ≤ W s) :
    minCutRank S X j s = minCutRank S X i s := by
  apply le_antisymm
  · rw [← h.rank_eq s]
    exact (minCutRank_le S X j (h.cut s).inside).trans
      (Nat.sub_le_sub_right (Submodule.finrank_mono (sup_le (h.cut s).right hW)) _)
  · exact minCutRank_rows S h.mono_X s hij

end GreatestChain

end SubspaceLength.Linear

namespace SubspaceLength.Linear

open Module
open scoped Pointwise

variable {K : Type*} [Field K] {n i k s t ℓ g : ℕ}
  {S : Submodule K (Mat K n)}
  {X U W V Z : ℕ → Submodule K (Mat K n)}

/-- The lower constraints B_t. The first step uses the full layer X (i+1). -/
def leastBase (S : Submodule K (Mat K n)) (X : ℕ → Submodule K (Mat K n)) (i : ℕ) :
    ℕ → Submodule K (Mat K n)
  | 0 => X i
  | t+1 => S ^ t * X (i+1)

structure LeastChain (S : Submodule K (Mat K n))
    (X U W V Z : ℕ → Submodule K (Mat K n)) (i k s : ℕ) : Prop where
  greatest : GreatestChain S X U W i k
  start : k ≤ s
  repeat_eq : minCutRank S X i s = minCutRank S X i (s+1)
  cut : ∀ t, LeastCut S (leastBase S X i t) (X (s+1)) (V t) (Z t)

namespace LeastChain

variable (h : LeastChain S X U W V Z i k s)
include h

theorem base_step (t : ℕ) : S * leastBase S X i t ≤ leastBase S X i (t+1) := by
  cases t with
  | zero =>
    rw [leastBase, leastBase, pow_zero, one_mul]
    exact h.greatest.left i
  | succ t =>
    rw [leastBase, leastBase, pow_succ', mul_assoc]

theorem mono_base : Monotone (leastBase S X i) := by
  apply monotone_nat_of_le_succ
  intro t A hA
  exact h.base_step t (by simpa only [one_mul] using Submodule.mul_mem_mul h.greatest.one hA)

theorem base_lower (t : ℕ) : X i ≤ leastBase S X i t :=
  h.mono_base (Nat.zero_le t)

theorem base_upper (ht : t ≤ s-k+1) : leastBase S X i t ≤ W s :=
  (h.mono_base ht).trans (h.greatest.orbit_W h.start)

theorem large_optimal (ht : t ≤ s-k+1) :
    OptimalCut S (leastBase S X i t) (X (s+1)) (U s) (W s) := by
  have ho : OptimalCut S (X i) (X (s+1)) (U s) (W s) :=
    optimalCut_of_rank ((h.greatest.cut s).inside.trans (h.greatest.mono_X (Nat.le_succ s)))
      (h.greatest.cut s).lower (h.greatest.cut s).right
      ((h.greatest.rank_eq s).trans h.repeat_eq)
  exact ho.enlarge_lower (h.base_lower t) (h.base_upper ht)

theorem le_U (ht : t ≤ s-k+1) : V t ≤ U s :=
  ((h.cut t).least _ _ (h.large_optimal ht)).1

theorem le_W (ht : t ≤ s-k+1) : Z t ≤ W s :=
  ((h.cut t).least _ _ (h.large_optimal ht)).2

theorem le_X (ht : t ≤ s-k+1) : V t ≤ X s :=
  (h.le_U ht).trans (h.greatest.cut s).inside

theorem rank_eq (ht : t ≤ s-k+1) :
    finrank K (Z t) - finrank K (V t) = minCutRank S X i s := by
  have hb := h.large_optimal ht
  have hv := h.cut t
  rw [← h.greatest.rank_eq s]
  exact le_antisymm (hv.minimal _ _ hb.inside hb.lower hb.right)
    (hb.minimal _ _ hv.inside hv.lower hv.right)

theorem mono_V : Monotone V :=
  fun t u htu => ((h.cut t).mono (h.cut u) h.greatest.one (h.mono_base htu) le_rfl).1

theorem mono_Z : Monotone Z :=
  fun t u htu => ((h.cut t).mono (h.cut u) h.greatest.one (h.mono_base htu) le_rfl).2

theorem step (ht : t < s-k+1) : S * V t ≤ V (t+1) ∧ S * Z t ≤ Z (t+1) := by
  apply transport_space_from_least (h.cut t) (h.cut (t+1)).toOptimalCut h.greatest.one
  · exact Submodule.mul_le.mpr fun _ hA _ hB =>
      h.greatest.left s (Submodule.mul_mem_mul hA (h.le_X ht.le hB))
  · exact (h.base_step t).trans (h.cut (t+1)).lower

theorem step_Z (ht : t < s-k+1) : S * Z t ≤ Z (t+1) := (h.step ht).2

theorem le_Z (t : ℕ) : V t ≤ Z t := by
  intro A hA
  exact (h.cut t).right (by simpa only [mul_one] using Submodule.mul_mem_mul hA h.greatest.one)

theorem cover_Z (t : ℕ) : X i ≤ Z t := (h.base_lower t).trans (h.cut t).lower

/-- All the least pairs also attain the original minimum. -/
theorem optimal (ht : t ≤ s-k+1) : OptimalCut S (X i) (X (s+1)) (V t) (Z t) :=
  optimalCut_of_rank (h.cut t).inside (h.cover_Z t) (h.cut t).right
    ((h.rank_eq ht).trans h.repeat_eq)

theorem equal_increments (ht : t < s-k+1) :
    finrank K (V (t+1)) - finrank K (V t) = finrank K (Z (t+1)) - finrank K (Z t) := by
  have hv := Submodule.finrank_mono (h.mono_V (show t ≤ t+1 from Nat.le_succ t))
  have hz := Submodule.finrank_mono (h.mono_Z (show t ≤ t+1 from Nat.le_succ t))
  have hs := Submodule.finrank_mono (h.le_Z t)
  have hs' := Submodule.finrank_mono (h.le_Z (t+1))
  have he := (h.rank_eq ht.le).trans (h.rank_eq (show t+1 ≤ s-k+1 from ht)).symm
  omega

theorem cover_V (t : ℕ) : X i ≤ V (t+1) := by
  have hl : X (i+1) ≤ Z 1 := by
    simpa only [leastBase, pow_zero, one_mul] using (h.cut 1).lower
  have hi := h.greatest.index
  have hk := h.start
  have hv := (h.cut 1).toOptimalCut.closed h.greatest.one
    (h.greatest.mono_X (by omega : i ≤ s+1)) ((h.greatest.right i).trans hl)
  exact hv.trans (h.mono_V (by omega))

end LeastChain

end SubspaceLength.Linear
