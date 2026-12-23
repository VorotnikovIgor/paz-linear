module

public import MatrixLength.Amplification.Slope
public import MatrixLength.Degree.Pencil

@[expose] public section

/-!
# A block companion with a scalar first return

The alphabet consists of the block companion of z^(m+1)I-A(z) and the
matrix unit from the last block to the first. The first m moments
vanish. The next moment is the identity, and no nonscalar moment
can occur before index 2m+1-s if the degree of A is at most s.
-/

noncomputable section
namespace MatrixLength.Amplification.Companion
open Matrix Polynomial
variable {F : Type*} [Field F] {n m s i j : ℕ}
    {A : Polynomial (Mat F n)}

def step (m : ℕ) (A : Polynomial (Mat F n)) : Mat F (size m n) :=
  shift F m n + reset m A

theorem step_col (A : Polynomial (Mat F n)) (m j : ℕ) :
    step m A * col F m n j =
      col F m n (j+1) + col F m n 0 * (output m A * col F m n j) := by
  rw [step,reset,Matrix.add_mul,shift_col,Matrix.mul_assoc]

theorem step_start (A : Polynomial (Mat F n)) (m : ℕ) :
    row F m n 0 * step m A = output m A := by
  have h : row F m n 0 * shift F m n = 0 := by
    rw [shift, Matrix.mul_sum]
    apply Finset.sum_eq_zero
    intro j _
    rw [← Matrix.mul_assoc]
    by_cases hj : j+1 ≤ m
    · rw [row_col F (Nat.zero_le _) hj, ite_eq_right (by omega),Matrix.zero_mul]
    · rw [col_zero F (by omega : m < j+1),Matrix.mul_zero,Matrix.zero_mul]
  rw [step,reset,Matrix.mul_add,h,zero_add,← Matrix.mul_assoc,
    row_col F (Nat.zero_le _) (Nat.zero_le _),ite_eq_left rfl,Matrix.one_mul]

theorem step_prev (A : Polynomial (Mat F n)) (hi : i+1 ≤ m) :
    row F m n (i+1) * step m A = row F m n i := by
  rw [step,reset,Matrix.mul_add,← Matrix.mul_assoc,row_col F hi (Nat.zero_le _),
    ite_eq_right (by omega),Matrix.zero_mul,add_zero,shift,Matrix.mul_sum,Finset.sum_eq_single i]
  · rw [← Matrix.mul_assoc,row_col F hi hi,ite_eq_left rfl,Matrix.one_mul]
  · intro j _ hji
    rw [← Matrix.mul_assoc]
    by_cases hj : j+1 ≤ m
    · rw [row_col F hi hj,ite_eq_right (by omega),Matrix.zero_mul]
    · rw [col_zero F (by omega : m < j+1),Matrix.mul_zero,Matrix.zero_mul]
  · exact fun h => (h (Finset.mem_range.mpr (by omega))).elim

theorem step_row (A : Polynomial (Mat F n)) (hi : i ≤ m) (hj : j ≤ i) :
    row F m n i * step m A ^ j = row F m n (i-j) := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [pow_succ,← Matrix.mul_assoc,ih (by omega)]
    conv_lhs => rw [show i-j=i-(j+1)+1 by omega]
    exact step_prev _ (by omega)

theorem before (A : Polynomial (Mat F n)) (hi : i ≤ m) (hj : j < i) :
    row F m n i * step m A ^ j * col F m n 0 = 0 := by
  rw [step_row A hi hj.le,row_col F (by omega : i-j ≤ m) (Nat.zero_le _),ite_eq_right (by omega)]

theorem after (A : Polynomial (Mat F n)) (hi : i ≤ m) (hj : i ≤ j) :
    row F m n i * step m A ^ j = row F m n 0 * step m A ^ (j-i) := by
  conv_lhs => rw [← Nat.add_sub_of_le hj,pow_add,← Matrix.mul_assoc,step_row A hi le_rfl,
    Nat.sub_self]

theorem early (ht : ∀ i, s < i → A.coeff i = 0) (hj : j < m-s) :
    row F m n 0 * step m A ^ (j+1) * col F m n 0 = 0 := by
  rw [pow_succ',← Matrix.mul_assoc,step_start,output,Matrix.sum_mul,Matrix.sum_mul]
  apply Finset.sum_eq_zero
  intro i hi
  by_cases he : s < m-i
  · rw [ht _ he,Matrix.zero_mul,Matrix.zero_mul,Matrix.zero_mul]
  rw [Matrix.mul_assoc _ (row F m n i),Matrix.mul_assoc,before A
    (Nat.le_of_lt_succ (Finset.mem_range.mp hi)) (by omega),Matrix.mul_zero]

theorem read (ht : ∀ i, s < i → A.coeff i = 0) (hs : 2*s ≤ m) (hj : j ≤ m) :
    row F m n 0 * step m A ^ (j+1) * col F m n 0 = A.coeff (m-j) := by
  rw [pow_succ',← Matrix.mul_assoc,step_start,output,Matrix.sum_mul,Matrix.sum_mul,
    Finset.sum_eq_single j]
  · rw [Matrix.mul_assoc _ (row F m n j),step_row A hj le_rfl,Nat.sub_self,Matrix.mul_assoc,
      row_col F (Nat.zero_le _) (Nat.zero_le _),ite_eq_left rfl,Matrix.mul_one]
  · intro i hi hij
    have hi' := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
    rw [Matrix.mul_assoc _ (row F m n i),Matrix.mul_assoc]
    by_cases h : j < i
    · rw [before A hi' h,Matrix.mul_zero]
    by_cases he : s < m-i
    · rw [ht _ he,Matrix.zero_mul]
    rw [after A hi' (by omega),show j-i=(j-i-1)+1 by omega,early ht (by omega),
      Matrix.mul_zero]
  · exact fun h => (h (Finset.mem_range.mpr (by omega))).elim

theorem generates (hg : Algebra.adjoin F (Set.range A.coeff) = ⊤)
    (ht : ∀ i, s < i → A.coeff i = 0) (hs : 2*s ≤ m) :
    Algebra.adjoin F (moments (step m A) (col F m n 0) (row F m n m)) = ⊤ := by
  apply top_unique
  rw [← hg]
  apply Algebra.adjoin_le
  rintro _ ⟨i,rfl⟩
  by_cases hi : s < i
  · rw [ht i hi]; exact Subalgebra.zero_mem _
  apply Algebra.subset_adjoin
  refine ⟨m+(m-i+1),?_⟩
  change row F m n m * step m A ^ (m+(m-i+1)) * col F m n 0 = _
  rw [pow_add,← Matrix.mul_assoc,step_row A le_rfl le_rfl,Nat.sub_self,
    read ht hs (by omega),Nat.sub_sub_self (by omega)]

theorem pair (hg : Algebra.adjoin F
    (moments (step m A) (col F m n 0) (row F m n m)) = ⊤) :
    Algebra.adjoin F ({step m A,col F m n 0 * row F m n m} :
      Set (Mat F (size m n))) = ⊤ := by
  let G := Algebra.adjoin F ({step m A,col F m n 0 * row F m n m} :
    Set (Mat F (size m n)))
  have hP : step m A ∈ G := Algebra.subset_adjoin (Set.mem_insert _ _)
  have hc (i : ℕ) (Z : Mat F n) : col F m n i * Z * row F m n m ∈ G := by
    induction i with
    | zero => exact moments_inner hg Z
    | succ i ih =>
      have h := G.mul_mem hP ih
      rw [← Matrix.mul_assoc,← Matrix.mul_assoc,step_col,Matrix.add_mul,Matrix.add_mul] at h
      exact (G.toSubmodule.add_mem_iff_left (by
        rw [Matrix.mul_assoc (col F m n 0) _ Z]
        exact moments_inner hg _)).mp h
  apply top_unique
  intro X _
  rw [← Matrix.one_mul X,← Matrix.mul_one (1*X),← decompose F m n,Matrix.sum_mul,
    Matrix.sum_mul]
  apply G.sum_mem
  intro i _
  rw [Matrix.mul_sum]
  apply G.sum_mem
  intro j hj
  have h := G.mul_mem (hc i (row F m n i * X * col F m n j)) (G.pow_mem hP (m-j))
  rw [Matrix.mul_assoc _ (row F m n m),step_row A le_rfl (by omega),
    Nat.sub_sub_self (Nat.le_of_lt_succ (Finset.mem_range.mp hj))] at h
  simpa only [Matrix.mul_assoc] using h

end MatrixLength.Amplification.Companion

end

/-!
# Degree bounds for block companion moments

Each nonzero moment of index `j` belongs to `words S k` for some
`k ≤ d` satisfying `(m+1-s)*(k+1) ≤ j+1`.
-/
noncomputable section
namespace MatrixLength.Amplification.Companion
open Matrix Polynomial

variable {F : Type*} [Field F] {n m s d : ℕ} {S : Set (Mat F n)}
    {A : Polynomial (Mat F n)}

private theorem feedback_short (ha : Flat S 1 A) (ht : ∀ i, s < i → A.coeff i = 0)
    (hs : s ≤ m) (j k : ℕ) (hk : j < (m+1-s)*(k+1)) :
    row F m n 0 * step m A ^ j * col F m n 0 ∈ words S k := by
  induction j using Nat.strongRecOn generalizing k with
  | ind j ih =>
    cases j with
    | zero =>
      rw [pow_zero,Matrix.mul_one,row_col F (Nat.zero_le _) (Nat.zero_le _),ite_eq_left rfl]
      exact one_mem
    | succ j =>
      rw [pow_succ',←Matrix.mul_assoc,step_start,output,Matrix.sum_mul,Matrix.sum_mul]
      apply Submodule.sum_mem
      intro i hi
      have hi' := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
      by_cases he : s < m-i
      · rw [ht _ he,Matrix.zero_mul,Matrix.zero_mul,Matrix.zero_mul]
        exact Submodule.zero_mem _
      rw [Matrix.mul_assoc _ (row F m n i),Matrix.mul_assoc]
      by_cases hij : j < i
      · rw [before A hi' hij,Matrix.mul_zero]
        exact Submodule.zero_mem _
      have heq : step m A ^ j = step m A ^ i * step m A ^ (j-i) := by
        rw [← pow_add,Nat.add_sub_of_le (Nat.le_of_not_gt hij)]
      rw [heq,← Matrix.mul_assoc (row F m n i),step_row A hi' le_rfl,
        Nat.sub_self]
      cases k with
      | zero => rw [Nat.zero_add,Nat.mul_one] at hk; omega
      | succ k =>
        rw [Nat.mul_succ] at hk
        rw [Nat.add_comm k 1]
        exact mul_mem (ha _) (ih (j-i) (by omega) k (by omega))

private theorem all_powers (hD : MaximumDegree S (d+1)) {X : Mat F n} (hx : X ∈ words S 1)
    (k : ℕ) : X^k ∈ words S d := by
  have h : X^k ∈ Submodule.span F (Set.range fun i : Fin (minpoly F X).natDegree =>
      X^i.val) := (Algebra.IsIntegral.isIntegral (R := F) X).mem_span_pow
        ⟨Polynomial.X ^ k, by simp⟩
  refine (Submodule.span_le.mpr ?_ : Submodule.span F
    (Set.range fun i : Fin (minpoly F X).natDegree => X^i.val) ≤ words S d) h
  rintro _ ⟨i,rfl⟩
  have hpow (j : ℕ) : X^j ∈ words S j := by
    induction j with
    | zero => rw [pow_zero]; exact one_mem
    | succ j ih => rw [pow_succ]; exact mul_mem ih hx
  exact words_mono (Nat.le_of_lt_succ (i.isLt.trans_le (hD.2 X hx))) (hpow _)

-- The block equations express the companion resolvent using the degree bound.
private theorem feedback {t : F} (ht : t ≠ 0)
    {R : Rect F (size m n) n} {Z : Mat F n}
    (he : ∀ i ≤ m, row F m n i * R = t^i • Z) :
    output m A * R = (t^m • point m A t⁻¹) * Z := by
  rw [output,Matrix.sum_mul,← Finset.sum_range_reflect]
  unfold point Nodes
  rw [Fin.sum_univ_eq_sum_range (fun i => t⁻¹ ^ i • A.coeff i),Finset.smul_sum,Matrix.sum_mul]
  apply Finset.sum_congr rfl
  intro i hi
  have hi' := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
  have ht' : t^m * (t⁻¹)^i = t^(m-i) := by
    conv_lhs => rw [← Nat.sub_add_cancel hi',pow_add]
    rw [mul_assoc,← mul_pow,mul_inv_cancel₀ ht,one_pow,mul_one]
  rw [Nat.add_sub_cancel,Nat.sub_sub_self hi',Matrix.mul_assoc,he _ (by omega),
    Matrix.mul_smul,smul_smul,ht',Matrix.smul_mul]

private theorem solve_short (hD : MaximumDegree S (d+1)) {X Y : Mat F n}
    (hx : X ∈ words S 1) (he : X*Y = 1) : Y ∈ words S d := by
  have hu : IsUnit X := IsUnit.of_mul_eq_one Y he
  let L := Algebra.adjoin F {X}
  have hxL : X ∈ L := Algebra.subset_adjoin (Set.mem_singleton _)
  let f := LinearMap.mulLeft F (⟨X,hxL⟩ : L)
  have hi : Function.Injective f :=
    fun _ _ e => Subtype.ext (hu.mul_right_inj.mp (congrArg Subtype.val e))
  obtain ⟨Z,hZ⟩ := LinearMap.surjective_of_injective hi 1
  have hz : X*Z.val = 1 := congrArg Subtype.val hZ
  have h : Y ∈ Algebra.adjoin F {X} := (hu.mul_right_inj.mp (hz.trans he.symm)) ▸ Z.property
  rw [Algebra.adjoin_singleton_eq_range_aeval] at h
  obtain ⟨p,rfl⟩ := h
  change aeval X p ∈ words S d
  rw [aeval_eq_sum_range]
  exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (all_powers hD hx i)

private theorem resolvent (ha : Flat S 1 A) (hD : MaximumDegree S (d+1))
    (t : F) (ht : IsUnit (1-t • step m A).det) :
    row F m n m * (1-t • step m A)⁻¹ * col F m n 0 ∈ words S d := by
  let R := (1-t • step m A)⁻¹ * col F m n 0
  let Z := row F m n 0 * R
  have he (i : ℕ) (hi : i ≤ m) :
      row F m n i * R - t • (row F m n i * step m A * R) =
        if i = 0 then 1 else 0 := by
    have h₀ : (1-t • step m A) * R = col F m n 0 := by
      rw [show R = _ from rfl,← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ ht, Matrix.one_mul]
    have h := congrArg (fun B => row F m n i * B) h₀
    simpa only [Matrix.sub_mul,Matrix.one_mul,Matrix.smul_mul,Matrix.mul_sub,
      Matrix.mul_smul,← Matrix.mul_assoc,row_col F hi (Nat.zero_le _)] using h
  have hR (i : ℕ) (hi : i ≤ m) : row F m n i * R = t^i • Z := by
    induction i with
    | zero => rw [pow_zero,one_smul]
    | succ i ih =>
      have e := he (i+1) hi
      rw [ite_eq_right (by omega),step_prev _ hi,ih (by omega),smul_smul,←pow_succ',
        sub_eq_zero] at e
      exact e
  rw [Matrix.mul_assoc,hR m le_rfl]
  apply Submodule.smul_mem
  have hz := he 0 (Nat.zero_le _)
  rw [ite_eq_left rfl,step_start] at hz
  by_cases h : t = 0
  · rw [h,zero_smul,sub_zero] at hz
    change Z = 1 at hz
    rw [hz]
    exact one_mem
  rw [feedback h hR] at hz
  apply solve_short hD (Submodule.sub_mem _ one_mem
    (Submodule.smul_mem _ (t*t^m) (point_mem ha m t⁻¹)))
  rw [Matrix.sub_mul,Matrix.one_mul,Matrix.smul_mul,←smul_smul,←Matrix.smul_mul]
  exact hz

private theorem capped [Infinite F] (ha : Flat S 1 A)
    (hD : MaximumDegree S (d+1)) (j : ℕ) :
    row F m n m * step m A ^ j * col F m n 0 ∈ words S d := by
  let f : Mat F (size m n) →ₗ[F] Mat F n :=
    { toFun := fun X => row F m n m * X * col F m n 0
      map_add' := by intros; rw [Matrix.mul_add,Matrix.add_mul]
      map_smul' := by intros; rw [Matrix.mul_smul,Matrix.smul_mul]; rfl }
  change step m A ^ j ∈ (words S d).comap f
  exact powers_of_resolvent (fun t h => resolvent ha hD t h) j

/-- Word length and weight bounds for a nonzero moment. -/
theorem moment_length_bound [Infinite F] (ha : Flat S 1 A) (ht : ∀ i, s < i → A.coeff i = 0)
    (hs : s ≤ m) (hD : MaximumDegree S (d+1)) (j : ℕ) :
    row F m n m * step m A ^ j * col F m n 0 = 0 ∨
    ∃ k ≤ d, (m+1-s)*(k+1) ≤ j+1 ∧
      row F m n m * step m A ^ j * col F m n 0 ∈ words S k := by
  by_cases hj : j < m
  · exact Or.inl (before A le_rfl hj)
  right
  let k := (j-m)/(m+1-s)
  have hk : j-m < (m+1-s)*(k+1) := by
    rw [Nat.mul_comm]
    exact (Nat.div_lt_iff_lt_mul (by omega : 0 < m+1-s)).mp (Nat.lt_succ_self k)
  have hle : (m+1-s)*(k+1) ≤ j+1 := by
    rw [Nat.mul_succ,Nat.mul_comm _ k]
    have := Nat.div_mul_le_self (j-m) (m+1-s)
    unfold k
    omega
  by_cases hkd : k ≤ d
  · refine ⟨k,hkd,hle,?_⟩
    rw [after A le_rfl (by omega)]
    exact feedback_short ha ht hs _ k hk
  exact ⟨d,le_rfl,(Nat.mul_le_mul_left _ (by omega : d+1 ≤ k+1)).trans hle,
    capped ha hD j⟩

end MatrixLength.Amplification.Companion

end

/-!
# An integer refinement of the first-step degree bound

A product of r moments has word length at most r*d. The moment
indices give a second bound on the sum of the word length and r.
-/
noncomputable section
namespace MatrixLength.Amplification
open Matrix Module Polynomial

variable {F : Type*} [Field F] {n N t d l k : ℕ} {S : Set (Mat F n)}
    {P : Mat F N} {U : Rect F N n} {V : Rect F n N} {T : Mat F n}

/-- Uniform and weighted bounds on the word lengths of nonzero moments. -/
def WeightedMomentBound (S : Set (Mat F n)) (P : Mat F N) (U : Rect F N n) (V : Rect F n N)
    (d t : ℕ) : Prop :=
  ∀ j : ℕ, V*P^j*U = 0 ∨ ∃ b ≤ d, t*(b+1) ≤ j+1 ∧ V*P^j*U ∈ words S b

theorem WeightedMomentBound.read (h : WeightedMomentBound S P U V d t) (w : List (Mat F N))
    (hw : ∀ X ∈ w, X ∈ ({P,U*V} : Set (Mat F N))) (j : ℕ) :
    ∃ b r, b ≤ r*d ∧ t*(b+r) ≤ j+w.length+1 ∧ V*P^j*w.prod*U ∈ words S b := by
  have hx (i : ℕ) : ∃ b r, b ≤ r*d ∧ t*(b+r) ≤ i+1 ∧ V*P^i*U ∈ words S b := by
    rcases h i with hz | ⟨b,hb,ht,hm⟩
    · exact ⟨0,0,by simp,by simp,by rw [hz]; exact Submodule.zero_mem _⟩
    exact ⟨b,1,by simpa using hb,ht,hm⟩
  induction w generalizing j with
  | nil => simpa using hx j
  | cons X w ih =>
    have hX := hw X (List.mem_cons_self ..)
    specialize ih (fun Z hZ => hw _ (List.mem_cons_of_mem _ hZ))
    rw [List.prod_cons,List.length_cons]
    rcases hX with rfl|hX
    · obtain ⟨b,r,hb,ht,he⟩ := ih (j+1)
      rw [pow_succ] at he
      exact ⟨b,r,hb,by omega,by simpa only [Matrix.mul_assoc] using he⟩
    obtain rfl : X = U*V := hX
    obtain ⟨b,r,hb,ht,he⟩ := hx j
    obtain ⟨c,s,hc,hu,hf⟩ := ih 0
    rw [pow_zero,Matrix.mul_one] at hf
    exact ⟨b+c,r+s,by rw [Nat.add_mul]; omega,
      by rw [show b+c+(r+s) = b+r+(c+s) by omega, Nat.mul_add]; omega,
      by simpa only [Matrix.mul_assoc] using mul_mem he hf⟩

theorem WeightedMomentBound.transport (h : WeightedMomentBound S P U V d t) (hd : 0 < d)
    (hi : Invisible S l T) (hk : k+1 < t*((l+1)+(l/d+1))) :
    Invisible {P,U*V} k (U*T*V) := by
  intro M hM
  induction hM using Submodule.span_induction with
  | zero => simp
  | add X Y _ _ hx hy => rw [Matrix.add_mul,trace_add,hx,hy,add_zero]
  | smul c X _ hx => rw [Matrix.smul_mul,trace_smul,hx,smul_zero]
  | mem M hM =>
    obtain ⟨w,hw,hl,rfl⟩ := hM
    obtain ⟨b,r,hb,ht,he⟩ := h.read w hw 0
    have hle : b ≤ l := by
      by_contra! hn
      have hr := (Nat.div_lt_iff_lt_mul hd).mpr (hn.trans_le hb)
      have := Nat.mul_le_mul_left t (show (l+1)+(l/d+1) ≤ b+r by omega)
      omega
    rw [pow_zero,Matrix.mul_one] at he
    rw [← Matrix.mul_assoc,trace_mul_comm _ V]
    simpa only [Matrix.mul_assoc] using hi _ (words_mono hle he)

/-- A bound on pairs in large sizes implies a bound on the sum of
the length and the minimum number of moments needed to realize it. -/
theorem PairSlope.weighted_degree [Infinite F] {a b : ℕ} [NeZero n]
    (h : PairSlope F a b) (hb : 0 < b) (hd : 0 < d) (hg : Algebra.adjoin F S = ⊤)
    (hD : MaximumDegree S (d+1)) (hf : words S l ≠ ⊤) :
    b * ((l+1) + (l/d+1)) ≤ a*n := by
  by_contra! hbad
  let s := finrank F (words S 1)
  let c := l+1+l/d
  have hc : a*n < b*(c+1) := by rwa [show c+1 = (l+1)+(l/d+1) by unfold c; omega]
  obtain ⟨A,hA⟩ := encode hg
  obtain ⟨K,hK⟩ := h (n+1) (Nat.succ_pos _)
  let m := K+2*s+b*(n+1)*(s*(c+1)+1)
  have hs : 2*s < m := by
    have : 0 < b*(n+1)*(s*(c+1)+1) := Nat.mul_pos (Nat.mul_pos hb (Nat.succ_pos n))
      (Nat.succ_pos (s*(c+1)))
    unfold m; omega
  have hm := Companion.generates hA.gen hA.tail hs.le
  have hp := Companion.pair hm
  have hN : m+1 ≤ size m n := Nat.le_mul_of_pos_right _ (NeZero.pos n)
  have : NeZero (size m n) := ⟨by omega⟩
  have hl := hK _ (le_trans (show K ≤ m+1 by unfold m;omega) hN) _ _ hp
  have hw := PairSlope.sample_cost le_rfl hc
    (show b*(n+1)*(s*(c+1)+1) ≤ m by unfold m; omega) (by omega) hl
  rw [show c+1 = (l+1)+(l/d+1) by unfold c; omega] at hw
  have hC : WeightedMomentBound S (Companion.step m A) (col F m n 0) (row F m n m) d (m+1-s) :=
    Companion.moment_length_bound hA.flat hA.tail (by omega) hD
  obtain ⟨T,ht,hi⟩ := exists_invisible hf
  exact ht (moments_faithful hm hi (by
    by_contra hne
    exact (hC.transport hd hi hw).not_full hne (at_length hp)))

end MatrixLength.Amplification

end
