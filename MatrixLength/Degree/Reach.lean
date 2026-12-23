module

public import Mathlib.Algebra.Module.Submodule.Union
public import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
public import MatrixLength.Degree.Orbit

@[expose] public section

/-!
# Reducing the rank of the trace obstruction

Interpolate the image of one vector linearly. Prescribing the same transformation
on a second vector gives an endomorphism, and an eigenvector makes the two outputs
proportional. This step needs algebraic closure.
-/

noncomputable section
namespace MatrixLength
open Matrix Module
variable {F : Type*} [Field F] {n : ℕ} {S : Set (Mat F n)} {T A : Mat F n}

theorem rank_drop_of_kernel {u : Vec F n} (hu : u ∈ LinearMap.range T.mulVecLin)
    (hne : u ≠ 0) (h : A *ᵥ u = 0) : (A*T).rank < T.rank := by
  let f := A.mulVecLin.domRestrict (LinearMap.range T.mulVecLin)
  have hk : 1 ≤ finrank F (LinearMap.ker f) := by
    apply Submodule.one_le_finrank_iff.mpr
    intro he
    have hm : (⟨u, hu⟩ : LinearMap.range T.mulVecLin) ∈ LinearMap.ker f := h
    rw [he, Submodule.mem_bot] at hm
    exact hne (congrArg Subtype.val hm)
  have hdim := f.finrank_range_add_finrank_ker
  rw [Matrix.rank, Matrix.mulVecLin_mul, LinearMap.range_comp, ← LinearMap.range_domRestrict,
    Matrix.rank]
  exact Nat.lt_of_lt_of_eq (Nat.lt_add_of_pos_right hk) hdim

theorem independent_inputs (hr : 1 < T.rank) :
    ∃ x y : Vec F n, T *ᵥ x ≠ 0 ∧ ∀ c : F, c • (T *ᵥ x) ≠ T *ᵥ y := by
  obtain ⟨v, hv⟩ := Module.finrank_pos_iff_exists_ne_zero.mp
    (show 0 < finrank F (LinearMap.range T.mulVecLin) by change 0 < T.rank; omega)
  obtain ⟨x, hx⟩ := v.property
  change T *ᵥ x = v.val at hx
  have hn : T *ᵥ x ≠ 0 := fun he => hv (Subtype.ext (hx.symm.trans he))
  by_contra! h
  have hd : T.rank = 1 := by
    apply (finrank_eq_one_iff_of_ne_zero' v hv).mpr
    rintro ⟨w, y, rfl⟩
    obtain ⟨c, hc⟩ := h x y hn
    exact ⟨c, Subtype.ext (by change c • v.val = T *ᵥ y; rw [← hx]; exact hc)⟩
  omega

/-- The interpolating eigenvector can be chosen in the image of a prescribed
nonzero output map L. -/
theorem compress [IsAlgClosed F] {L : Mat F n} {k : ℕ} (hl : L ≠ 0)
    (ho : ∀ v : Vec F n, v ≠ 0 → orbit S k v = ⊤) (hr : 1 < T.rank) :
    ∃ A ∈ words S k, L*A*T ≠ 0 ∧ (L*A*T).rank < T.rank := by
  obtain ⟨x, y, hx, hy⟩ := independent_inputs hr
  let U := LinearMap.range L.mulVecLin
  let E := fun v : Vec F n => L.mulVecLin.rangeRestrict.comp ((act v).domRestrict (words S k))
  have he : LinearMap.range (E (T *ᵥ x)) = ⊤ := by
    apply LinearMap.range_eq_top.mpr
    rintro ⟨_, z, rfl⟩
    obtain ⟨B, hb, he⟩ := (show z ∈ orbit S k (T *ᵥ x) by rw [ho _ hx]; trivial)
    exact ⟨⟨B, hb⟩, Subtype.ext (congrArg L.mulVecLin he)⟩
  obtain ⟨g, hg'⟩ := (E (T *ᵥ x)).exists_rightInverse_of_surjective he
  let J : Module.End F U := (E (T *ᵥ y)).comp g
  let : Nontrivial U := Module.nontrivial_of_finrank_pos (R := F) (matrix_rank_pos hl)
  obtain ⟨c, hc⟩ := J.exists_eigenvalue
  obtain ⟨w, hw⟩ := hc.exists_hasEigenvector
  let A := (g w).val
  have ha : L *ᵥ (A *ᵥ (T *ᵥ x)) = w.val :=
    congrArg Subtype.val (DFunLike.congr_fun hg' w)
  have hb : L *ᵥ (A *ᵥ (T *ᵥ y)) = c • w.val := congrArg Subtype.val hw.apply_eq_smul
  rw [mulVec_mulVec (T *ᵥ x)] at ha
  rw [mulVec_mulVec (T *ᵥ y)] at hb
  refine ⟨A, (g w).property, ?_, ?_⟩
  · intro hz
    rw [mulVec_mulVec, hz, zero_mulVec] at ha
    exact hw.2 (Subtype.ext ha.symm)
  · apply rank_drop_of_kernel (u := c • (T *ᵥ x) - T *ᵥ y)
    · exact Submodule.sub_mem _ (Submodule.smul_mem _ _ ⟨x, rfl⟩) ⟨y, rfl⟩
    · exact sub_ne_zero.mpr (hy c)
    · rw [mulVec_sub, mulVec_smul, ha, hb, sub_self]

theorem drop_rank [IsAlgClosed F] (hg : Algebra.adjoin F S = ⊤) (hr : 1 < T.rank) :
    ∃ A ∈ words S (n-1), A*T ≠ 0 ∧ (A*T).rank < T.rank := by
  have h₁ : (1 : Mat F n) ≠ 0 := by
    intro h
    have ht : T = 0 := by simpa [h] using (one_mul T).symm
    rw [ht, Matrix.rank_zero] at hr
    omega
  simpa only [one_mul] using compress h₁ (fun _ hv => orbit_top hg hv) hr

theorem rank_ge_three [IsAlgClosed F] (hg : Algebra.adjoin F S = ⊤)
    (ht : T ≠ 0) (h : Invisible S (2*n-2) T) : 3 ≤ T.rank := by
  rw [show 2*n-2 = n-1 + (n-1) by omega] at h
  have hr := matrix_rank_pos ht
  by_cases he : T.rank = 1
  · have hi := h.shorten (A := 1) one_mem
    rw [one_mul] at hi
    exact (not_invisible_rank_one hg he hi).elim
  obtain ⟨A, ha, hne, hlt⟩ := drop_rank hg (T := T) (by omega)
  have hn := matrix_rank_pos hne
  have hne' : (A*T).rank ≠ 1 := fun he' => not_invisible_rank_one hg he' (h.shorten ha)
  omega

end MatrixLength

end

/-!
# A cyclic element and the last step of an orbit

A single element with eigenspaces of dimension at most one suffices for the
upper bound. If a vector orbit grows by exactly one dimension per step, a
generic element of the first word space has this property.
-/
noncomputable section
namespace MatrixLength
open Matrix Module
variable {F : Type*} [Field F] {n k : ℕ} {S : Set (Mat F n)}
    {T A P : Mat F n} {v : Vec F n}

/-- Every ordinary eigenspace is at most one-dimensional. -/
def SimpleKernels (A : Mat F n) : Prop :=
  ∀ c : F, finrank F (LinearMap.ker (A - c • (1 : Mat F n)).mulVecLin) ≤ 1

/-- When the image of P is nonzero and A-invariant, some shift of A kills
a nonzero vector in it. -/
theorem lower_commuting [IsAlgClosed F] (hp : P ≠ 0) (h : A * P = P * A) :
    ∃ c : F, ((A - c • (1 : Mat F n)) * P).rank < P.rank := by
  let U := LinearMap.range P.mulVecLin
  have hinv : ∀ u ∈ U, A.mulVecLin u ∈ U := by
    rintro _ ⟨x, rfl⟩
    refine ⟨A *ᵥ x, ?_⟩
    simp only [mulVecLin_apply, mulVec_mulVec, h]
  let f : Module.End F U := A.mulVecLin.restrict hinv
  let : Nontrivial U := Module.nontrivial_of_finrank_pos (R := F) (matrix_rank_pos hp)
  obtain ⟨c, hc⟩ := f.exists_eigenvalue
  obtain ⟨w, hw⟩ := hc.exists_hasEigenvector
  refine ⟨c, rank_drop_of_kernel w.property (fun e => hw.2 (Subtype.ext e)) ?_⟩
  rw [Matrix.sub_mulVec, Matrix.smul_mulVec, one_mulVec, sub_eq_zero]
  exact congrArg Subtype.val hw.apply_eq_smul

theorem simple_extract [IsAlgClosed F] (ha : A ∈ words S 1) (hs : SimpleKernels A)
    (hp : P ∈ words S k) (hc : A * P = P * A) (ht : P * T ≠ 0) :
    ∃ B ∈ words S (k + P.rank - 1), (B*T).rank = 1 := by
  suffices aux : ∀ m : ℕ, ∀ {P : Mat F n} {k : ℕ}, P ∈ words S k → A*P = P*A → P*T ≠ 0 →
      P.rank ≤ m → ∃ B ∈ words S (k + P.rank - 1), (B*T).rank = 1 from
    aux _ hp hc ht le_rfl
  intro m
  induction m with
  | zero =>
    intro P k hp hc ht hn
    have hr := matrix_rank_pos (show P ≠ 0 from fun e => ht (by rw [e, zero_mul]))
    omega
  | succ m ih =>
    intro P k hp hc ht hn
    have hp0 : P ≠ 0 := fun e => ht (by rw [e, zero_mul])
    have hpr := matrix_rank_pos hp0
    by_cases hr : (P*T).rank = 1
    · exact ⟨P, words_mono (by omega : k ≤ k + P.rank - 1) hp, hr⟩
    obtain ⟨c, hc'⟩ := lower_commuting hp0 hc
    let D := A - c • (1 : Mat F n)
    have hd : D ∈ words S 1 := Submodule.sub_mem _ ha (Submodule.smul_mem _ _ one_mem)
    have hr' : (D*P).rank < P.rank := hc'
    have hne : D * P * T ≠ 0 := by
      intro he
      rw [mul_assoc] at he
      have hle : LinearMap.range (P*T).mulVecLin ≤ LinearMap.ker D.mulVecLin := by
        rintro _ ⟨x, rfl⟩
        change D *ᵥ ((P*T) *ᵥ x) = 0
        rw [mulVec_mulVec, he, zero_mulVec]
      have hb : (P*T).rank ≤ 1 := (Submodule.finrank_mono hle).trans (hs c)
      exact hr (le_antisymm hb (matrix_rank_pos ht))
    have hc'' : A * (D * P) = D * P * A := by
      have comm : A * D = D * A := by
        unfold D
        rw [mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc, mul_one, one_mul]
      rw [← mul_assoc, comm, mul_assoc, hc, mul_assoc]
    obtain ⟨B, hb, he⟩ := ih (mul_mem hd hp) hc'' hne (by omega)
    exact ⟨B, words_mono (by omega : 1+k+(D*P).rank-1 ≤ k+P.rank-1) hb, he⟩

theorem cyclic_bound [IsAlgClosed F] (hg : Algebra.adjoin F S = ⊤)
    (ha : A ∈ words S 1) (hs : SimpleKernels A) : words S (2*n-2) = ⊤ := by
  apply rank_one_criterion hg
  intro T ht
  simpa only [Matrix.rank_one, Fintype.card_fin, zero_add] using
    simple_extract (T := T) ha hs (P := 1) (k := 0) one_mem
      (by rw [mul_one, one_mul]) (by rwa [one_mul])

theorem no_invariant (hg : Algebra.adjoin F S = ⊤) {W : Submodule F (Vec F n)}
    (hv : v ≠ 0) (h : v ∈ W) (hw : W ≠ ⊤) :
    ∃ X ∈ S, ∃ u ∈ W, X *ᵥ u ∉ W := by
  by_contra! hstab
  have incl : (Algebra.adjoin F S).toSubmodule ≤ W.comap (act v) := by
    rw [Algebra.adjoin_eq_span]
    apply Submodule.span_le.mpr
    intro X hX
    change X ∈ Submonoid.closure S at hX
    change X *ᵥ v ∈ W
    induction hX using Submonoid.closure_induction_left with
    | one => rw [Matrix.one_mulVec]; exact h
    | mul_left x hx y _ ih =>
      rw [← mulVec_mulVec]
      exact hstab x hx _ ih
  rw [hg] at incl
  apply hw
  apply top_unique
  intro y _
  obtain ⟨B, rfl⟩ := act_surjective hv y
  exact incl (show B ∈ (⊤ : Subalgebra F (Mat F n)).toSubmodule from trivial)

theorem thin_orbit (hg : Algebra.adjoin F S = ⊤) (hv : v ≠ 0)
    (h : orbit S (n-2) v ≠ ⊤) (i : ℕ) (hi : i ≤ n-1) :
    finrank F (orbit S i v) ≤ i+1 := by
  suffices aux : ∀ j, i+j ≤ n-1 → finrank F (orbit S i v) + j ≤
      finrank F (orbit S (i+j) v) by
    have h₀ := aux (n-1-i) (by omega)
    have h₁ := Submodule.finrank_le (orbit S (i+(n-1-i)) v)
    rw [finrank_pi, Fintype.card_fin] at h₁
    omega
  intro j
  induction j with
  | zero => intro; exact le_rfl
  | succ j ih =>
    intro hj
    have hn : orbit S (i+j) v ≠ ⊤ :=
      fun e => h (top_unique (e ▸ orbit_mono (S := S) (v := v) (by omega : i+j ≤ n-2)))
    have hlt : orbit S (i+j) v < orbit S (i+j+1) v :=
      lt_of_le_not_ge (orbit_mono (Nat.le_succ _)) fun hh => hn (orbit_stable hg hv hh)
    exact Nat.succ_le_of_lt ((ih (by omega)).trans_lt (Submodule.finrank_lt_finrank_of_lt hlt))

theorem moving_element [Infinite F] (hg : Algebra.adjoin F S = ⊤)
    (hv : v ≠ 0) (h : orbit S (n-2) v ≠ ⊤) :
    ∃ A ∈ words S 1, ∀ i < n-1, ∃ u ∈ orbit S i v, A *ᵥ u ∉ orbit S i v := by
  have get : ∀ i : Fin (n-1), ∃ u ∈ orbit S i.val v,
      ∃ X ∈ S, X *ᵥ u ∉ orbit S i.val v := by
    intro i
    have hn : orbit S i.val v ≠ ⊤ :=
      fun e => h (top_unique (e ▸ orbit_mono (S := S) (v := v) (by omega : i.val ≤ n-2)))
    obtain ⟨X, hx, u, hu, hm⟩ := no_invariant hg hv self_mem_orbit hn
    exact ⟨u, hu, X, hx, hm⟩
  choose u hu hx using get
  let p := fun i : Fin (n-1) => (orbit S i.val v).comap ((act (u i)).domRestrict (words S 1))
  have hp : ∀ i, p i ≠ ⊤ := by
    intro i he
    obtain ⟨X, hX, hm⟩ := hx i
    exact hm (show (⟨X, letter_mem hX⟩ : words S 1) ∈ p i by rw [he]; trivial)
  obtain ⟨A, ha⟩ := Submodule.exists_forall_notMem_of_forall_ne_top p hp
  exact ⟨A.val, A.property, fun i hi => ⟨u ⟨i,hi⟩, hu ⟨i,hi⟩, ha ⟨i,hi⟩⟩⟩

theorem cyclic_of_thin [NeZero n] [Infinite F] (hg : Algebra.adjoin F S = ⊤)
    (hv : v ≠ 0) (h : orbit S (n-2) v ≠ ⊤) :
    ∃ A ∈ words S 1, SimpleKernels A := by
  obtain ⟨A, ha, hm⟩ := moving_element hg hv h
  refine ⟨A, ha, ?_⟩
  intro c
  let D := A - c • (1 : Mat F n)
  let R := LinearMap.range D.mulVecLin
  let W := (F ∙ v) ⊔ R
  have hincl : ∀ i ≤ n-1, orbit S i v ≤ W := by
    intro i
    induction i with
    | zero =>
      intro hi
      have he : F ∙ v = orbit S 0 v :=
        Submodule.eq_of_le_of_finrank_le ((Submodule.span_singleton_le_iff_mem _ _).mpr
          self_mem_orbit) (by rw [finrank_span_singleton hv]; exact thin_orbit hg hv h _ hi)
      rw [← he]
      exact le_sup_left
    | succ i ih =>
      intro hi
      have hprev := ih (by omega)
      obtain ⟨u, hu, hnu⟩ := hm i hi
      have hn : orbit S i v ≠ ⊤ := by intro e; rw [e] at hnu; exact hnu trivial
      have hin : A *ᵥ u ∈ orbit S (i+1) v := by
        obtain ⟨B, hb, rfl⟩ := hu
        rw [act_apply, mulVec_mulVec]
        exact ⟨A*B, by rw [Nat.add_comm]; exact mul_mem ha hb, rfl⟩
      have hW : A *ᵥ u ∈ W := by
        have hd : D *ᵥ u ∈ W := Submodule.mem_sup_right (show D *ᵥ u ∈ R from ⟨u, rfl⟩)
        rw [show D = A - c • (1 : Mat F n) from rfl, Matrix.sub_mulVec, smul_mulVec,
          one_mulVec] at hd
        exact (sub_add_cancel _ _ : A *ᵥ u - c • u + c • u = A *ᵥ u) ▸
          W.add_mem hd (W.smul_mem c (hprev hu))
      have hlt : orbit S i v < orbit S (i+1) v ⊓ W :=
        lt_of_le_not_ge (le_inf (orbit_mono (Nat.le_succ _)) hprev)
          fun hr => hnu (hr ⟨hin, hW⟩)
      have hdim := (orbit_growth hg hv hn).trans_lt (Submodule.finrank_lt_finrank_of_lt hlt)
      have he : orbit S (i+1) v ⊓ W = orbit S (i+1) v :=
        Submodule.eq_of_le_of_finrank_le inf_le_left ((thin_orbit hg hv h _ hi).trans hdim)
      exact inf_eq_left.mp he
  have hfull := hincl (n-1) le_rfl
  rw [orbit_top hg hv] at hfull
  have hb := Submodule.finrank_add_le_finrank_add_finrank (F ∙ v) R
  rw [show (F ∙ v) ⊔ R = ⊤ from top_unique hfull, finrank_span_singleton hv, finrank_top,
    finrank_pi, Fintype.card_fin] at hb
  have hdim := D.mulVecLin.finrank_range_add_finrank_ker
  rw [finrank_pi, Fintype.card_fin] at hdim
  change finrank F (LinearMap.ker D.mulVecLin) ≤ 1
  change n ≤ 1 + finrank F (LinearMap.range D.mulVecLin) at hb
  omega

end MatrixLength

end

noncomputable section
namespace MatrixLength
open Matrix Module
variable {F : Type*} [Field F] {n k l d : ℕ} {S : Set (Mat F n)} {T H : Mat F n}

def reach (S : Set (Mat F n)) (k : ℕ) (T : Mat F n) : Submodule F (Vec F n) :=
  Submodule.span F {y | ∃ A ∈ words S k, ∃ x : Vec F n, A *ᵥ (T *ᵥ x) = y}

theorem range_le_reach : LinearMap.range T.mulVecLin ≤ reach S k T := by
  rintro _ ⟨v, rfl⟩
  exact Submodule.subset_span ⟨1, one_mem, v, one_mulVec _⟩

theorem reach_mono (h : k ≤ l) : reach S k T ≤ reach S l T := by
  apply Submodule.span_mono
  rintro _ ⟨A, ha, x, rfl⟩
  exact ⟨A, words_mono h ha, x, rfl⟩

theorem letter_reach {X : Mat F n} (hx : X ∈ S) {v : Vec F n} (hv : v ∈ reach S k T) :
    X *ᵥ v ∈ reach S (k+1) T := by
  induction hv using Submodule.span_induction with
  | mem v h =>
    obtain ⟨A, ha, x, rfl⟩ := h
    refine Submodule.subset_span ⟨X*A, ?_, x, ?_⟩
    · rw [Nat.add_comm]; exact mul_mem (letter_mem hx) ha
    · rw [mulVec_mulVec (T *ᵥ x) X A]
  | zero => simp
  | add x y _ _ hx hy => rw [mulVec_add]; exact Submodule.add_mem _ hx hy
  | smul c x _ hx => rw [mulVec_smul]; exact Submodule.smul_mem _ _ hx

theorem reach_stable (hg : Algebra.adjoin F S = ⊤) (ht : T ≠ 0)
    (h : reach S (k+1) T ≤ reach S k T) : reach S k T = ⊤ := by
  obtain ⟨u, hu⟩ := Module.finrank_pos_iff_exists_ne_zero.mp
    (show 0 < finrank F (LinearMap.range T.mulVecLin) from matrix_rank_pos ht)
  have hv : u.val ≠ 0 := fun e => hu (Subtype.ext e)
  have incl : (Algebra.adjoin F S).toSubmodule ≤ (reach S k T).comap (act u.val) := by
    rw [Algebra.adjoin_eq_span]
    apply Submodule.span_le.mpr
    intro X hX
    change X ∈ Submonoid.closure S at hX
    change X *ᵥ u.val ∈ reach S k T
    induction hX using Submonoid.closure_induction_left with
    | one => rw [Matrix.one_mulVec]; exact range_le_reach u.property
    | mul_left x hx y _ ih =>
      rw [← mulVec_mulVec]
      exact h (letter_reach hx ih)
  rw [hg] at incl
  apply top_unique
  intro y _
  obtain ⟨A, rfl⟩ := act_surjective hv y
  exact incl (show A ∈ (⊤ : Subalgebra F (Mat F n)).toSubmodule from trivial)

theorem fast_orbits [IsAlgClosed F] [NeZero n] (hg : Algebra.adjoin F S = ⊤)
    (h : words S (2*n-2) ≠ ⊤) (v : Vec F n) (hv : v ≠ 0) : orbit S (n-2) v = ⊤ := by
  by_contra he
  obtain ⟨A, ha, hs⟩ := cyclic_of_thin hg hv he
  exact h (cyclic_bound hg ha hs)

/-- Any rank-one multiplier of degree at most n detects a potential obstruction. -/
theorem obstruction_no_rank_one_closed [IsAlgClosed F] [NeZero n] (hg : Algebra.adjoin F S = ⊤)
    (ht : T ≠ 0) (hi : Invisible S (2*n-2) T) (hh : H ∈ words S n) :
    (H*T).rank ≠ 1 := by
  have hn : 3 ≤ n := (rank_ge_three hg ht hi).trans T.rank_le_width
  have h : words S (2*n-2) ≠ ⊤ := by
    intro htop
    apply ht
    apply Matrix.ext_iff_trace_mul_left.mpr
    intro A
    rw [mul_zero, trace_zero]
    exact hi A (by rw [htop]; trivial)
  intro hr
  rw [show 2*n-2 = n-2 + n by omega] at hi
  exact not_invisible_at (fast_orbits hg h) hr (hi.shorten hh)

theorem obstruction_no_rank_one [NeZero n] (hg : Algebra.adjoin F S = ⊤)
    (ht : T ≠ 0) (hi : Invisible S (2*n-2) T) (hh : H ∈ words S n) :
    (H*T).rank ≠ 1 := by
  intro hr
  let f := algebraMap F (AlgebraicClosure F)
  have hne : H*T ≠ 0 := by intro e; rw [e, rank_zero] at hr; contradiction
  apply obstruction_no_rank_one_closed (lift_generates f hg) (lift_nonzero f ht)
    (hi.lift f) (lift_word f hh)
  rw [← map_mul]
  exact le_antisymm ((rank_lift_le f _).trans hr.le) (matrix_rank_pos (lift_nonzero f hne))

end MatrixLength

end
