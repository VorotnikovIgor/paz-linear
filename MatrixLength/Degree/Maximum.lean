module

public import MatrixLength.Degree.Contact

@[expose] public section

noncomputable section
namespace MatrixLength
open Matrix Module
variable {F : Type*} [Field F] {n k : ℕ} {S : Set (Mat F n)} {A B : Mat F n}

def Quadratic (S : Set (Mat F n)) : Prop := ∀ X ∈ words S 1, X * X ∈ words S 1

theorem Quadratic.swap (hq : Quadratic S) (ha : A ∈ words S 1) (hb : B ∈ words S 1) :
    A*B + B*A ∈ words S 1 := by
  have h := (words S 1).sub_mem ((words S 1).sub_mem (hq (A+B)
    (Submodule.add_mem _ ha hb)) (hq A ha)) (hq B hb)
  rwa [show (A+B)*(A+B) - A*A - B*B = A*B + B*A by noncomm_ring] at h

def Deletions (S : Set (Mat F n)) (k : ℕ) (P : Mat F n) : Prop :=
  ∃ g f : Fin (k+1) → Mat F n, (∀ i, g i ∈ words S 1) ∧ (∀ i, f i ∈ words S k) ∧
    (∀ i, g i * f i - P ∈ words S k) ∧
    (∀ i j, i ≠ j → g i * f j ∈ words S k)

theorem deletions (hq : Quadratic S) (w : List (Mat F n)) (hw : ∀ X ∈ w, X ∈ S)
    (hl : w.length = k+1) : Deletions S k w.prod := by
  induction k generalizing w with
  | zero =>
    obtain ⟨X, rfl⟩ := List.length_eq_one_iff.mp hl
    refine ⟨fun _ => X, fun _ => 1, fun _ => letter_mem (hw X (by simp)),
      fun _ => one_mem, ?_, ?_⟩
    · simp
    · intro i j hij; exact (hij (Fin.ext (by omega))).elim
  | succ k ih =>
    cases w with
    | nil => simp at hl
    | cons X w =>
      have hx := letter_mem (hw X List.mem_cons_self)
      have ht : ∀ Y ∈ w, Y ∈ S := fun Y hy => hw Y (List.mem_cons_of_mem _ hy)
      have hl' : w.length = k+1 := Nat.succ.inj hl
      have hp : w.prod ∈ words S (k+1) := prod_mem _ ht hl'.le
      obtain ⟨g, f, hg, hf, hdiag, hoff⟩ := ih w ht hl'
      rw [List.prod_cons]
      refine ⟨Fin.cases X g, Fin.cases w.prod (fun i => -(X*f i)), ?_, ?_, ?_, ?_⟩
      · intro i
        cases i using Fin.cases with
        | zero => exact hx
        | succ i => exact hg i
      · intro i
        cases i using Fin.cases with
        | zero => exact hp
        | succ i =>
          have hm := mul_mem hx (hf i)
          rw [Nat.add_comm] at hm
          exact Submodule.neg_mem _ hm
      · intro i
        cases i using Fin.cases with
        | zero => simp
        | succ i =>
          simp only [Fin.cases_succ]
          have h₁ := mul_mem hx (hdiag i)
          have h₂ := mul_mem (hq.swap hx (hg i)) (hf i)
          rw [Nat.add_comm] at h₁ h₂
          convert (words S (k+1)).sub_mem h₁ h₂ using 1
          noncomm_ring
      · intro i j hij
        cases i using Fin.cases <;> cases j using Fin.cases
        · exact (hij rfl).elim
        · rename_i j
          simp only [Fin.cases_zero, Fin.cases_succ, mul_neg, ← mul_assoc]
          have h₁ := mul_mem (hq X hx) (hf j)
          rw [Nat.add_comm] at h₁
          exact Submodule.neg_mem _ h₁
        · rename_i i
          simp only [Fin.cases_zero, Fin.cases_succ]
          have h₁ := mul_mem (hq _ (hg i)) (hf i)
          have h₂ := mul_mem (hg i) (hdiag i)
          rw [Nat.add_comm] at h₁ h₂
          convert (words S (k+1)).sub_mem h₁ h₂ using 1
          noncomm_ring
        · rename_i i j
          simp only [Fin.cases_succ]
          have h₁ := mul_mem hx (hoff i j (fun e => hij (congrArg Fin.succ e)))
          have h₂ := mul_mem (hq.swap hx (hg i)) (hf j)
          rw [Nat.add_comm] at h₁ h₂
          convert (words S (k+1)).sub_mem h₁ h₂ using 1
          noncomm_ring

theorem finrank_witnesses {V : Type*} [AddCommGroup V] [Module F V] [FiniteDimensional F V]
    {U W : Submodule F V} (hu : U ≤ W) {m : ℕ} (p : Fin m → Submodule F V)
    (hp : ∀ i, U ≤ p i) (f : Fin m → V) (hf : ∀ i, f i ∈ W)
    (hdiag : ∀ i, f i ∉ p i) (hoff : ∀ i j, i ≠ j → f j ∈ p i) :
    finrank F U + m ≤ finrank F W := by
  induction m generalizing W with
  | zero => exact Submodule.finrank_mono hu
  | succ m ih =>
    have hlt : W ⊓ p 0 < W := lt_of_le_not_ge inf_le_left fun h => hdiag 0 (h (hf 0)).2
    have hb := ih (le_inf hu (hp 0)) (fun i => p i.succ) (fun i => hp i.succ)
      (fun i => f i.succ) (fun i => ⟨hf i.succ, hoff 0 i.succ (Fin.succ_ne_zero i).symm⟩)
      (fun i => hdiag i.succ) (fun i j hij => hoff _ _ (fun he => hij (Fin.succ_injective _ he)))
    exact Nat.succ_le_of_lt (hb.trans_lt (Submodule.finrank_lt_finrank_of_lt hlt))

theorem exact_word (hg : Algebra.adjoin F S = ⊤) (h : words S k ≠ ⊤) :
    ∃ w : List (Mat F n), (∀ X ∈ w, X ∈ S) ∧ w.length = k+1 ∧ w.prod ∉ words S k := by
  by_contra! he
  apply (strict_growth hg h).not_ge
  apply Submodule.span_le.mpr
  rintro _ ⟨w, hw, hl, rfl⟩
  rcases hl.eq_or_lt with h' | h'
  · exact he _ hw h'
  · exact prod_mem _ hw (Nat.lt_succ_iff.mp h')

theorem quadratic_jump (hq : Quadratic S) (hg : Algebra.adjoin F S = ⊤)
    (h : words S (k+1) ≠ ⊤) :
    finrank F (words S k) + (k+2) ≤ finrank F (words S (k+1)) := by
  obtain ⟨w, hw, hl, hp⟩ := exact_word hg h
  obtain ⟨g, f, hg', hf, hdiag, hoff⟩ := deletions hq w hw hl
  let p := fun i => (words S (k+1)).comap (LinearMap.mul F _ (g i))
  apply finrank_witnesses (words_mono (Nat.le_succ k)) p _ f hf _ hoff
  · intro i A ha
    change g i * A ∈ words S (k+1)
    rw [Nat.add_comm]
    exact mul_mem (hg' i) ha
  · intro i hi
    apply hp
    have he := (words S (k+1)).sub_mem (show g i * f i ∈ words S (k+1) from hi) (hdiag i)
    rwa [sub_sub_cancel] at he

theorem quadratic_growth [NeZero n] (hq : Quadratic S) (hg : Algebra.adjoin F S = ⊤)
    (h : words S k ≠ ⊤) :
    (k+1)*(k+2) ≤ 2 * finrank F (words S k) := by
  induction k with
  | zero => have := finrank_words_ge hg h; omega
  | succ k ih =>
    have hk : words S k ≠ ⊤ := fun e =>
      h (top_unique (e ▸ words_mono (S := S) (Nat.le_succ k)))
    nlinarith [ih hk, quadratic_jump hq hg h]

theorem bound_of_quadratic [NeZero n] (hg : Algebra.adjoin F S = ⊤) (hq : Quadratic S) :
    words S (2*n-2) = ⊤ := by
  by_contra h
  have hb := quadratic_growth hq hg h
  have hd := Submodule.finrank_lt_finrank_of_lt (lt_top_iff_ne_top.mpr h)
  rw [finrank_top, dim_mat] at hd
  have hn := NeZero.ne n
  have he : 2*n-2+2 = 2*n := by omega
  nlinarith [show 1 ≤ n by omega]

end MatrixLength

end

/-!
# Kernel dimension bounds for annihilating products

Take a minimal subproduct killing each space reached so far. The kernel
increments count two dimensions per new factor. If an increment is too
long for the prescribed word length, the earlier spaces have already gained two
dimensions per step, by the shortest connecting word argument.
-/
noncomputable section
namespace MatrixLength
open Matrix Module
variable {F : Type*} [Field F] {n i b : ℕ} [NeZero n] {S : Set (Mat F n)}
    {T A : Mat F n} {l q : List F}

def MinimalKill (S : Set (Mat F n)) (T A : Mat F n) (i : ℕ) (l : List F) : Prop :=
  Kills S T (factors A l) i ∧
  ∀ t : List F, t.Sublist l → t.length < l.length → ¬ Kills S T (factors A t) i

theorem MinimalKill.witness (hg : Algebra.adjoin F S = ⊤) (ht : T ≠ 0)
    (hi : Invisible S (2*n-2) T) (ha : A ∈ words S 1) (h : MinimalKill S T A i l)
    (hc : i + l.length ≤ n+1) {p : List F} (hp : p.Sublist l) (hs : p.length < l.length) :
    ∃ X ∈ words S i, 2 ≤ (factors A p * X * T).rank := by
  have he := h.2 p hp hs
  unfold Kills at he
  push Not at he
  obtain ⟨X,hx,hn⟩ := he
  have hne := matrix_rank_pos hn
  have h₁ := obstruction_no_rank_one hg ht hi
    (words_mono (by omega : p.length+i ≤ n) (mul_mem (factors_mem ha p) hx))
  exact ⟨X,hx,by omega⟩

theorem MinimalKill.layer (hg : Algebra.adjoin F S = ⊤) (ht : T ≠ 0)
    (hi : Invisible S (2*n-2) T) (ha : A ∈ words S 1) (h : MinimalKill S T A i l)
    (hc : i + l.length ≤ n+1) (hb : i ≤ b) (hq : q.Sublist l) :
    finrank F (reach S b T ⊓ LinearMap.ker (factors A q).mulVecLin : Submodule F (Vec F n)) +
      2 * min (b+1-i) (l.length-q.length) ≤
    finrank F (reach S b T ⊓ LinearMap.ker (factors A l).mulVecLin : Submodule F (Vec F n)) := by
  obtain ⟨r,hr,he,hsub⟩ := subproduct_split A hq
  rw [he,show l.length - q.length = r.length by omega]
  apply loss_in_reach ha (factors_comm q (A := A) (P := A) rfl).symm r hb
  · rw [← he]; exact h.1
  · intro t htr ht'
    obtain ⟨w,hw,hl,he'⟩ := hsub t htr
    rw [← he']
    exact MinimalKill.witness hg ht hi ha h hc hw (by omega)

theorem kernel_cover [IsAlgClosed F] (hg : Algebra.adjoin F S = ⊤) (ht : T ≠ 0)
    (hi : Invisible S (2*n-2) T) (ha : A ∈ words S 1) (h : MinimalKill S T A i l)
    (hc : i + l.length ≤ n+1) (hb : i ≤ b) (hd : l.length ≤ b+1) :
    2*l.length ≤ finrank F
      (reach S b T ⊓ LinearMap.ker (factors A l).mulVecLin : Submodule F (Vec F n)) := by
  induction i generalizing l with
  | zero =>
    have he := MinimalKill.layer hg ht hi ha h hc hb (List.nil_sublist l)
    rw [List.length_nil,Nat.sub_zero,Nat.sub_zero,min_eq_right hd] at he
    exact (Nat.le_add_left _ _).trans he
  | succ i ih =>
    obtain ⟨q,hq,hk,hmin⟩ := shortest_sublist (fun t => Kills S T (factors A t) i)
      (p := l) (h.1.mono (Nat.le_succ i))
    have hlen := hq.length_le
    have he := MinimalKill.layer hg ht hi ha h hc hb hq
    have hq' := ih (l := q) ⟨hk,hmin⟩ (by omega) (by omega) (by omega)
    refine le_trans ?_ he
    by_cases hs : l.length-q.length ≤ b+1-(i+1)
    · rw [min_eq_right hs]
      exact (show 2*l.length = 2*q.length+2*(l.length-q.length) by omega).le.trans
        (Nat.add_le_add_right hq' _)
    have hn := h.2 q hq (by omega)
    have hj := contact_jumps hg ht hi (factors_mem ha q) (by omega : q.length+(i+1) ≤ n)
      (fun _ hj => hk.mono (Nat.le_of_lt_succ hj)) hn (Nat.le_succ i)
    have hreach : reach S i T ≤ reach S b T ⊓ LinearMap.ker (factors A q).mulVecLin :=
      le_inf (reach_mono (by omega)) hk.le_ker
    have h₃ := rank_ge_three hg ht hi
    exact (show 2*l.length ≤ T.rank + i*2 + 2 * min (b+1-(i+1)) (l.length-q.length) by omega).trans
      (Nat.add_le_add_right (hj.trans (Submodule.finrank_mono hreach)) _)

end MatrixLength

end

/-!
# A uniform degree bound in every dimension

In a counterexample every matrix from the first word space admits a monic
annihilator of degree at most half the size. The product now vanishes on
the entire vector space, even when the trace obstruction is singular.
-/
noncomputable section
namespace MatrixLength
open Matrix Module
variable {F : Type*} [Field F] [IsAlgClosed F] {n : ℕ} [NeZero n] {S : Set (Mat F n)}
    {A T : Mat F n}

theorem shift_contact (hg : Algebra.adjoin F S = ⊤) (ht : T ≠ 0)
    (hi : Invisible S (2*n-2) T) (ha : A ∈ words S 1)
    (l : List F) (hn : factors A l ≠ 0) (hd : 2*l.length ≤ n+1)
    (k : ℕ) (hk : l.length ≤ k+1) (hcost : n < k + l.length + (factors A l).rank) :
    ¬ Kills S T (factors A l) k := by
  induction hd0 : l.length using Nat.strong_induction_on generalizing l k with
  | ind d ih =>
    subst d
    intro hz
    have hlen : 0 < l.length := by
      by_contra h
      obtain rfl := List.length_eq_zero_iff.mp (Nat.eq_zero_of_not_pos h)
      exact ht (by simpa [factors] using hz 1 one_mem)
    let b := l.length-1
    have hb : b+1 = l.length := by unfold b; omega
    have hbk : b ≤ k := by omega
    have hj := reach_between hg ht (hz.proper hn) hbk
    have hmax := hz.dim_le
    have hsmall : finrank F (reach S b T) < 2*l.length := by omega
    have hmin : MinimalKill S T A b l := by
      refine ⟨hz.mono hbk,?_⟩
      intro q hq hlt hkill
      have hqne : factors A q ≠ 0 := by
        obtain ⟨r,_,he,_⟩ := subproduct_split A hq
        intro e
        exact hn (by rw [he,e,mul_zero])
      have hpos := matrix_rank_pos hqne
      have hq' := ih q.length hlt q hqne (by omega) (n-q.length) (by omega) (by omega) rfl
      have hdim := contact_through hg ht hi (factors_mem ha q) (k := n-q.length)
        (by omega) hq' (i := b) (fun _ hl => hkill.mono hl.le)
      have h₃ := rank_ge_three hg ht hi
      omega
    have hcov := kernel_cover hg ht hi ha hmin (by omega) le_rfl hb.ge
    exact (Nat.not_lt_of_le (hcov.trans (Submodule.finrank_mono inf_le_left))) hsmall

theorem balanced_drop (hg : Algebra.adjoin F S = ⊤) (ht : T ≠ 0)
    (hi : Invisible S (2*n-2) T) (ha : A ∈ words S 1)
    (l : List F) (hn : factors A l ≠ 0) (hd : 2*l.length + (factors A l).rank ≤ n) :
    ∃ c : F, (factors A (c::l)).rank + 2 ≤ (factors A l).rank := by
  let k := n+1-l.length-(factors A l).rank
  have he := shift_contact hg ht hi ha l hn (by omega) k (by unfold k; omega) (by unfold k; omega)
  unfold Kills at he
  push Not at he
  obtain ⟨X,hX,hne⟩ := he
  exact last_shift hg ht hi ha (factors_mem ha l) (factors_comm l (A := A) (P := A) rfl).symm
    hX (by unfold k; omega) hne

theorem half_degree (hg : Algebra.adjoin F S = ⊤) (h : words S (2*n-2) ≠ ⊤)
    (ha : A ∈ words S 1) : ∃ l : List F, 2*l.length ≤ n ∧ factors A l = 0 := by
  obtain ⟨T,ht,hi⟩ := exists_invisible h
  suffices aux : ∀ i : ℕ, ∀ l : List F, (factors A l).rank ≤ i →
      2*l.length + (factors A l).rank ≤ n →
      ∃ q : List F, 2*q.length ≤ n ∧ factors A q = 0 from
    aux n [] (Matrix.rank_le_width _) (by simpa using Matrix.rank_le_width (factors A []))
  intro i
  induction i with
  | zero =>
    intro l hl hd
    refine ⟨l,by omega,?_⟩
    by_contra hne
    have := matrix_rank_pos hne
    omega
  | succ i ih =>
    intro l hl hd
    by_cases hn : factors A l = 0
    · exact ⟨l,by omega,hn⟩
    obtain ⟨c,hc⟩ := balanced_drop hg ht hi ha l hn hd
    exact ih (c::l) (by omega) (by rw [List.length_cons]; omega)

end MatrixLength

end

noncomputable section
namespace MatrixLength
open Matrix Module Polynomial
variable {F K : Type*} [Field F] [Field K] {n : ℕ} {S : Set (Mat F n)} {A : Mat F n}

/-- A product of shifts is a monic polynomial in the matrix. -/
theorem factors_polynomial (A : Mat K n) (l : List K) :
    ∃ p : K[X], p.Monic ∧ p.natDegree = l.length ∧ aeval A p = factors A l := by
  induction l with
  | nil => exact ⟨1,monic_one,natDegree_one,map_one _⟩
  | cons c l ih =>
    obtain ⟨p,hp,hd,he⟩ := ih
    refine ⟨(X-C c)*p,(monic_X_sub_C _).mul hp,?_,?_⟩
    · rw [natDegree_mul (monic_X_sub_C _).ne_zero hp.ne_zero,
        natDegree_X_sub_C,hd,List.length_cons,Nat.add_comm]
    · rw [map_mul,map_sub,aeval_X,aeval_C,Algebra.algebraMap_eq_smul_one,he,factors]

/-- A monic polynomial annihilating the extended matrix has degree at least
the minimal polynomial degree of the original matrix. -/
theorem minpoly_le_lift_annihilator [Algebra F K] (A : Mat F n)
    {p : K[X]} (hp : p.Monic) (hz : aeval ((algebraMap F K).mapMatrix A) p = 0) :
    (minpoly F A).natDegree ≤ p.natDegree := by
  by_contra! hlt
  let d := (minpoly F A).natDegree
  let f := algebraMap F K
  obtain ⟨π,hπ⟩ := Module.Projective.exists_dual_eq_one F (one_ne_zero : (1 : K) ≠ 0)
  have hcoeff (a : F) (b : K) : π (b * f a) = π b * a := by
    rw [mul_comm, mul_comm (π b)]
    unfold f
    rw [← Algebra.smul_def,map_smul,smul_eq_mul]
  have hsum : (∑ i : Fin d, p.coeff i.val • f.mapMatrix (A^i.val)) = 0 := by
    rw [p.as_sum_range' d hlt,← Fin.sum_univ_eq_sum_range] at hz
    simpa only [map_sum,aeval_monomial,← Algebra.smul_def, ← map_pow] using hz
  have hdesc : (∑ i : Fin d, π (p.coeff i.val) • A^i.val) = 0 := by
    ext j k
    have he := congrArg (fun B : Mat K n => π (B j k)) hsum
    simpa only [Matrix.sum_apply,map_sum,Matrix.smul_apply,smul_eq_mul,
      RingHom.mapMatrix_apply, Matrix.map_apply,hcoeff,Matrix.zero_apply,map_zero] using he
  have he := Fintype.linearIndependent_iff.mp (linearIndependent_pow (K := F) A)
    (fun i => π (p.coeff i.val)) hdesc ⟨p.natDegree,hlt⟩
  exact one_ne_zero (hπ.symm.trans ((congrArg π hp.coeff_natDegree.symm).trans he))

theorem minpoly_half_degree [NeZero n] (hg : Algebra.adjoin F S = ⊤)
    (h : words S (2*n-2) ≠ ⊤) (ha : A ∈ words S 1) : 2*(minpoly F A).natDegree ≤ n := by
  let f := algebraMap F (AlgebraicClosure F)
  have h' : words (liftSet f S) (2*n-2) ≠ ⊤ := fun e => h ((spans_iff_lift f).mpr e)
  obtain ⟨l,hl,hz⟩ := half_degree (lift_generates f hg) h' (lift_word f ha)
  obtain ⟨p,hp,hd,he⟩ := factors_polynomial (f.mapMatrix A) l
  have hb := minpoly_le_lift_annihilator A hp (he.trans hz)
  omega

end MatrixLength

end

noncomputable section
namespace MatrixLength
open Matrix Module Polynomial
variable {F K : Type*} [Field F] [Field K] {n : ℕ} {S : Set (Mat F n)} {A : Mat F n}

private theorem eval_factors (A : Mat F n) (l : List F) :
    aeval A (Multiset.map (fun c => X - C c) (l : Multiset F)).prod = factors A l := by
  induction l with
  | nil => simp [factors]
  | cons c l ih =>
    rw [show ((c::l : List F) : Multiset F) = c ::ₘ (l : Multiset F) from rfl,Multiset.map_cons,Multiset.prod_cons,map_mul,map_sub,aeval_X,
      aeval_C,Algebra.algebraMap_eq_smul_one,ih,factors]

theorem polynomial_as_factors [IsAlgClosed F] (A : Mat F n) (p : F[X]) :
    ∃ l : List F, l.length = p.natDegree ∧ aeval A p = p.leadingCoeff • factors A l := by
  refine ⟨p.roots.toList, ?_, ?_⟩
  · rw [Multiset.length_toList,(IsAlgClosed.splits p).natDegree_eq_card_roots]
  · rw [← eval_factors, Multiset.coe_toList, Algebra.smul_def, ← aeval_C A, ← map_mul]
    exact congrArg (aeval A) (IsAlgClosed.splits p).eq_prod_roots

end MatrixLength

end

noncomputable section
namespace MatrixLength
open Matrix Module
variable {F : Type*} [Field F] {n d r m : ℕ} {S : Set (Mat F n)} {A : Mat F n}

theorem factors_remainder (ha : A ∈ words S 1) (l : List F) (hl : l.length = m+1) :
    A^(m+1) - factors A l ∈ words S m := by
  induction m generalizing l with
  | zero =>
    obtain ⟨c,rfl⟩ := List.length_eq_one_iff.mp hl
    rw [pow_one,factors,factors,mul_one,sub_sub_cancel]
    exact Submodule.smul_mem _ _ one_mem
  | succ m ih =>
    obtain _|⟨c,l⟩ := l
    · simp at hl
    have hlen : l.length = m+1 := Nat.succ.inj hl
    have h₁ := mul_mem (ih l hlen) ha
    have h₂ := Submodule.smul_mem _ c (factors_mem ha l)
    rw [hlen] at h₂
    rw [pow_succ,factors_snoc,mul_sub,mul_smul_comm,mul_one,sub_sub_eq_add_sub,
      add_sub_right_comm,← sub_mul]
    exact Submodule.add_mem _ h₁ h₂

theorem power_from_factors (ha : A ∈ words S 1) {l : List F} (hz : factors A l = 0)
    (hd : l.length ≤ d+1) : A^(d+1) ∈ words S d := by
  let q := List.replicate (d+1-l.length) (0 : F) ++ l
  have hl : q.length = d+1 := by simp only [q,List.length_append,List.length_replicate]; omega
  have he : factors A q = 0 := by rw [show q = _ ++ l from rfl, factors_append,hz,mul_zero]
  simpa only [he,sub_zero] using factors_remainder ha q hl

end MatrixLength

end

noncomputable section
namespace MatrixLength
open Matrix Module Polynomial
variable {F : Type*} [Field F] [IsAlgClosed F] {n d : ℕ} [NeZero n]
    {S : Set (Mat F n)} {A T : Mat F n}

/-- A maximum attained in the first word space, over the current field. -/
def MaximumDegree (S : Set (Mat F n)) (D : ℕ) : Prop :=
  (∃ A ∈ words S 1, (minpoly F A).natDegree = D) ∧
    ∀ X ∈ words S 1, (minpoly F X).natDegree ≤ D

theorem maximum_degree (hg : Algebra.adjoin F S = ⊤) (h : words S (2*n-2) ≠ ⊤) :
    ∃ d : ℕ, 2 ≤ d ∧ 2*(d+1) ≤ n ∧ MaximumDegree S (d+1) := by
  classical
  let P (k : ℕ) := ∃ A ∈ words S 1, (minpoly F A).natDegree = k
  let D := Nat.findGreatest P n
  have he : P (minpoly F (1 : Mat F n)).natDegree := ⟨1,one_mem,rfl⟩
  have h₁ := minpoly_half_degree hg h (A := 1) one_mem
  have hD : P D := Nat.findGreatest_spec (by omega : (minpoly F (1 : Mat F n)).natDegree ≤ n) he
  have hmax : ∀ X ∈ words S 1, (minpoly F X).natDegree ≤ D := by
    intro X hx
    have := minpoly_half_degree hg h hx
    exact Nat.le_findGreatest (by omega) (show P _ from ⟨X,hx,rfl⟩)
  have hn : 2*D ≤ n := by
    obtain ⟨A,ha,hA⟩ := hD
    exact hA ▸ minpoly_half_degree hg h ha
  have hd : 3 ≤ D := by
    by_contra! hs
    apply h
    apply bound_of_quadratic hg
    intro X hx
    obtain ⟨l,hl,he⟩ := polynomial_as_factors X (minpoly F X)
    rw [(minpoly.monic (Algebra.IsIntegral.isIntegral (R := F) X)).leadingCoeff,
      one_smul,minpoly.aeval] at he
    have hh := hmax X hx
    simpa [pow_two] using power_from_factors (d := 1) hx he.symm (by omega)
  obtain _|d := D
  · omega
  exact ⟨d,by omega,hn,hD,hmax⟩

end MatrixLength

end
