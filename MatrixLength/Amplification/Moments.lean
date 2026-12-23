module

public import MatrixLength.Degree.Orbit

@[expose] public section

noncomputable section
namespace MatrixLength.Amplification
open Matrix Polynomial Module
variable {F : Type*} [Field F] {n k a b : ℕ} {S : Set (Mat F n)}
    {A B : Polynomial (Mat F n)}

def Flat (S : Set (Mat F n)) (k : ℕ) (A : Polynomial (Mat F n)) :=
  ∀ i, A.coeff i ∈ words S k

end MatrixLength.Amplification

end

noncomputable section
namespace MatrixLength.Amplification
open Matrix Module

abbrev Rect (F : Type*) (p q : ℕ) := Matrix (Fin p) (Fin q) F
abbrev size (m n : ℕ) := (m+1)*n

variable (F : Type*) [Field F] (m n : ℕ)

def slot (i : Fin (m+1)) (a : Fin n) : Fin (size m n) :=
  finProdFinEquiv (i,a)

def col (i : ℕ) : Rect F (size m n) n :=
  if h : i ≤ m then
    (1 : Mat F (size m n)).submatrix (Equiv.refl _) (slot m n ⟨i,by omega⟩)
  else 0

def row (i : ℕ) : Rect F n (size m n) := (col F m n i)ᵀ

variable {m n} {i j : ℕ}

theorem col_zero (hi : m < i) : col F m n i = 0 := dite_eq_right (by omega)

theorem row_col (hi : i ≤ m) (hj : j ≤ m) :
    row F m n i * col F m n j = if i = j then 1 else 0 := by
  unfold row col
  rw [dite_eq_left hi,dite_eq_left hj,transpose_submatrix,transpose_one,submatrix_mul_equiv,Matrix.one_mul]
  ext a b
  simp only [submatrix_apply,Matrix.one_apply,slot,EmbeddingLike.apply_eq_iff_eq,
    Prod.mk.injEq,Fin.mk.injEq]
  by_cases he : i = j <;> simp [he,Matrix.one_apply]

theorem decompose (m n : ℕ) :
    ∑ i ∈ Finset.range (m+1), col F m n i * row F m n i = 1 := by
  rw [← Fin.sum_univ_eq_sum_range]
  ext a b
  obtain ⟨⟨i,x⟩,rfl⟩ := (finProdFinEquiv (m := m+1) (n := n)).surjective a
  obtain ⟨⟨j,y⟩,rfl⟩ := (finProdFinEquiv (m := m+1) (n := n)).surjective b
  rw [Matrix.sum_apply]
  have hi (z : Fin (m+1)) : z.val ≤ m := by omega
  simp [Matrix.mul_apply,col,row,hi,slot,Matrix.one_apply,ite_and]

def shift (m n : ℕ) : Mat F (size m n) :=
  ∑ j ∈ Finset.range (m+1), col F m n (j+1) * row F m n j

theorem shift_col (m n i : ℕ) : shift F m n * col F m n i = col F m n (i+1) := by
  by_cases hi : i ≤ m
  · rw [shift,Matrix.sum_mul,Finset.sum_eq_single i]
    · rw [Matrix.mul_assoc,row_col F hi hi,ite_eq_left rfl,Matrix.mul_one]
    · intro j hj hji
      rw [Matrix.mul_assoc,row_col F (Nat.le_of_lt_succ (Finset.mem_range.mp hj)) hi,
        ite_eq_right hji,Matrix.mul_zero]
    · exact fun h => (h (Finset.mem_range.mpr (by omega))).elim
  · rw [col_zero F (by omega : m < i),Matrix.mul_zero,col_zero F (by omega : m < i+1)]

end MatrixLength.Amplification

end

noncomputable section
namespace MatrixLength.Amplification
open Matrix Module Polynomial

variable {F : Type*} [Field F] {n m s i j : ℕ} {S : Set (Mat F n)}
    {A B : Polynomial (Mat F n)}

def output (m : ℕ) (A : Polynomial (Mat F n)) : Rect F n (size m n) :=
  ∑ j ∈ Finset.range (m+1), A.coeff (m-j) * row F m n j

end MatrixLength.Amplification

end

noncomputable section
namespace MatrixLength.Amplification
open Matrix Module Polynomial

variable {F : Type*} [Field F] {n m s : ℕ} {S : Set (Mat F n)}
    {A B : Polynomial (Mat F n)}

structure Data (S : Set (Mat F n)) (s : ℕ) (A : Polynomial (Mat F n)) : Prop where
  flat : Flat S 1 A
  first : A.coeff 0 = 1
  tail : ∀ i, s < i → A.coeff i = 0
  gen : Algebra.adjoin F (Set.range A.coeff) = ⊤

def reset (m : ℕ) (A : Polynomial (Mat F n)) : Mat F (size m n) :=
  col F m n 0 * output m A

end MatrixLength.Amplification

end

noncomputable section
namespace MatrixLength.Amplification
open Matrix Module Polynomial

variable {F : Type*} [Field F] {n : ℕ} {S : Set (Mat F n)} {T : Mat F n}

theorem encode_spanning (hg : Algebra.adjoin F S = ⊤) :
    ∃ A : Polynomial (Mat F n), Data S (finrank F (words S 1)) A ∧
      S ⊆ Submodule.span F (Set.range (fun i : ℕ => A.coeff (i+1))) := by
  let s := finrank F (words S 1)
  let b := Module.finBasis F (words S 1)
  let A : Polynomial (Mat F n) := 1 + ∑ i : Fin s, monomial (i.val+1) (b i).val
  have h₀ : A.coeff 0 = 1 := by simp [A]
  have ha (i : Fin s) : A.coeff (i.val+1) = (b i).val := by
    unfold A
    rw [coeff_add,coeff_one,ite_eq_right (by omega),zero_add,finsetSum_coeff,Finset.sum_eq_single i]
    · rw [coeff_monomial_apply,ite_eq_left rfl]
    · intro j _ hji
      rw [coeff_monomial_apply,ite_eq_right (by omega)]
    · simp
  have ht (i : ℕ) (hi : s < i) : A.coeff i = 0 := by
    unfold A
    rw [coeff_add,coeff_one,ite_eq_right (by omega),zero_add,finsetSum_coeff]
    apply Finset.sum_eq_zero
    intro j _
    rw [coeff_monomial_apply,ite_eq_right (by omega)]
  refine ⟨A,⟨?_,h₀,ht,?_⟩,?_⟩
  · intro i
    cases i with
    | zero => rw [h₀]; exact one_mem
    | succ i =>
      by_cases hi : i < s
      · rw [ha ⟨i,hi⟩]
        exact (b ⟨i,hi⟩).property
      · rw [ht _ (by omega)]
        exact Submodule.zero_mem _
  · let G := Algebra.adjoin F (Set.range A.coeff)
    have he : (⊤ : Submodule F (words S 1)) ≤ G.toSubmodule.comap (words S 1).subtype := by
      rw [← b.span_eq]
      apply Submodule.span_le.mpr
      rintro _ ⟨i,rfl⟩
      change (b i).val ∈ Algebra.adjoin F (Set.range A.coeff)
      exact Algebra.subset_adjoin ⟨_,ha i⟩
    apply top_unique
    rw [← hg]
    apply Algebra.adjoin_le
    intro M hM
    exact he (Submodule.mem_top (x := (⟨M,letter_mem hM⟩ : words S 1)))
  · let U := Submodule.span F (Set.range (fun i : ℕ => A.coeff (i+1)))
    have he : (⊤ : Submodule F (words S 1)) ≤ U.comap (words S 1).subtype := by
      rw [← b.span_eq]
      apply Submodule.span_le.mpr
      rintro _ ⟨i,rfl⟩
      exact Submodule.subset_span (Set.mem_range.mpr ⟨i.val,ha i⟩)
    intro M hM
    exact he (Submodule.mem_top (x := (⟨M,letter_mem hM⟩ : words S 1)))

theorem encode (hg : Algebra.adjoin F S = ⊤) :
    ∃ A : Polynomial (Mat F n), Data S (finrank F (words S 1)) A := by
  obtain ⟨A,h,_⟩ := encode_spanning hg
  exact ⟨A,h⟩

end MatrixLength.Amplification

end

noncomputable section
namespace MatrixLength.Amplification
open Matrix Module
variable {F : Type*} [Field F] {n N l k t : ℕ} {S : Set (Mat F n)}
    {P : Mat F N} {U : Rect F N n} {V : Rect F n N} {T : Mat F n}

def moments (P : Mat F N) (U : Rect F N n) (V : Rect F n N) :=
  Set.range (fun j : ℕ => V * P^j * U)

structure MomentBound (S : Set (Mat F n)) (P : Mat F N) (U : Rect F N n) (V : Rect F n N)
    (t : ℕ) : Prop where
  all : ∀ j : ℕ, V*P^j*U ∈ words S 1
  early : ∀ j : ℕ, j+1 < t → V*P^j*U ∈ words S 0

theorem MomentBound.read (h : MomentBound S P U V t) (w : List (Mat F N))
    (hw : ∀ X ∈ w, X ∈ ({P,U*V} : Set (Mat F N))) (j : ℕ) :
    ∃ k, t*k ≤ j+w.length+1 ∧ V*P^j*w.prod*U ∈ words S k := by
  have hx (i : ℕ) : ∃ b, t*b ≤ i+1 ∧ V*P^i*U ∈ words S b := by
    by_cases hb : i+1 < t
    · exact ⟨0,by simp,h.early _ hb⟩
    exact ⟨1,by simpa using le_of_not_gt hb,h.all i⟩
  induction w generalizing j with
  | nil => simpa using hx j
  | cons X w ih =>
    have hX := hw X (List.mem_cons_self ..)
    specialize ih (fun Z hZ => hw _ (List.mem_cons_of_mem _ hZ))
    rw [List.prod_cons,List.length_cons]
    rcases hX with rfl|hX
    · obtain ⟨b,hb,he⟩ := ih (j+1)
      rw [pow_succ] at he
      exact ⟨b,by omega,by simpa only [Matrix.mul_assoc] using he⟩
    obtain rfl : X = U*V := hX
    obtain ⟨b,hb,he⟩ := hx j
    obtain ⟨c,hc,hf⟩ := ih 0
    rw [pow_zero,Matrix.mul_one] at hf
    exact ⟨b+c,by rw [Nat.mul_add]; omega,by simpa only [Matrix.mul_assoc] using mul_mem he hf⟩

theorem MomentBound.transport (h : MomentBound S P U V t) (hi : Invisible S l T) (hk : k+1 < t*(l+1)) :
    Invisible {P,U*V} k (U*T*V) := by
  intro M hM
  induction hM using Submodule.span_induction with
  | zero => simp
  | add X Y _ _ hx hy => rw [Matrix.add_mul,trace_add,hx,hy,add_zero]
  | smul c X _ hx => rw [Matrix.smul_mul,trace_smul,hx,smul_zero]
  | mem M hM =>
    obtain ⟨w,hw,hl,rfl⟩ := hM
    obtain ⟨b,hb,he⟩ := h.read w hw 0
    have hle : b ≤ l := by
      by_contra! hn
      have := Nat.mul_le_mul_left t (show l+1 ≤ b by omega)
      omega
    rw [pow_zero,Matrix.mul_one] at he
    rw [← Matrix.mul_assoc,trace_mul_comm _ V]
    simpa only [Matrix.mul_assoc] using hi _ (words_mono hle he)

theorem moments_inner (hg : Algebra.adjoin F (moments P U V) = ⊤) (M : Mat F n) :
    U*M*V ∈ Algebra.adjoin F ({P,U*V} : Set (Mat F N)) := by
  let G := Algebra.adjoin F ({P,U*V} : Set (Mat F N))
  have hp : P ∈ G := Algebra.subset_adjoin (Set.mem_insert _ _)
  have hq : U*V ∈ G := Algebra.subset_adjoin (Set.mem_insert_of_mem _ (Set.mem_singleton _))
  have hx : M ∈ (Algebra.adjoin F (moments P U V)).toSubmodule := by rw [hg];trivial
  rw [Algebra.adjoin_eq_span] at hx
  induction hx using Submodule.span_induction with
  | smul a X _ he =>
    rw [Matrix.mul_smul,Matrix.smul_mul]
    exact G.toSubmodule.smul_mem _ he
  | add X Y _ _ hx hy => rw [Matrix.mul_add,Matrix.add_mul]; exact G.add_mem hx hy
  | zero => simp
  | mem X hx =>
    change X ∈ Submonoid.closure (moments P U V) at hx
    induction hx using Submonoid.closure_induction_left with
    | one => simpa using hq
    | mul_left X hx Y _ ih =>
      obtain ⟨i,rfl⟩ := hx
      simpa only [Matrix.mul_assoc] using G.mul_mem (G.mul_mem hq (G.pow_mem hp i)) ih

theorem moments_faithful (hg : Algebra.adjoin F (moments P U V) = ⊤)
    (hi : Invisible S l T) (hz : U*T*V = 0) : T = 0 := by
  apply Matrix.ext_iff_trace_mul_left.mpr
  intro M
  rw [Matrix.mul_zero,trace_zero]
  have hx : M ∈ (Algebra.adjoin F (moments P U V)).toSubmodule := by rw [hg];trivial
  rw [Algebra.adjoin_eq_span] at hx
  induction hx using Submodule.span_induction with
  | smul a X _ he => rw [Matrix.smul_mul,trace_smul,he,smul_zero]
  | add X Y _ _ hx hy => rw [Matrix.add_mul,trace_add,hx,hy,add_zero]
  | zero => simp
  | mem X hx =>
    change X ∈ Submonoid.closure (moments P U V) at hx
    have he : X = 1 ∨ ∃ A : Mat F N, X = V*A*U := by
      induction hx using Submonoid.closure_induction_left with
      | one => exact Or.inl rfl
      | mul_left Z hZ Y _ ih =>
        obtain ⟨j,rfl⟩ := hZ
        rcases ih with rfl|⟨A,rfl⟩
        · exact Or.inr ⟨P^j,by simp⟩
        · exact Or.inr ⟨P^j * U * V * A,by simp only [Matrix.mul_assoc]⟩
    rcases he with rfl|⟨A,rfl⟩
    · exact hi _ one_mem
    rw [Matrix.mul_assoc,Matrix.mul_assoc,trace_mul_comm V,Matrix.mul_assoc,hz,
      Matrix.mul_zero,trace_zero]

end MatrixLength.Amplification

end

noncomputable section
namespace MatrixLength.Reflection
open Matrix Module LinearMap

variable {F ι : Type*} [Field F] {n a k : ℕ}
    {S : Set (Mat F n)} {X : ι → Mat F n}

theorem scale_words (h : ∀ i, X i ∈ words S a) :
    words (Set.range X) k ≤ words S (a*k) := by
  apply Submodule.span_le.mpr
  rintro _ ⟨l,hl,hk,rfl⟩
  apply words_mono (Nat.mul_le_mul_left a hk)
  clear hk
  induction l with
  | nil => exact one_mem
  | cons A l ih =>
    obtain ⟨i,rfl⟩ := hl A (List.mem_cons_self ..)
    rw [List.prod_cons,List.length_cons,Nat.mul_succ,Nat.add_comm]
    exact mul_mem (h i) (ih (fun B hb => hl B (List.mem_cons_of_mem _ hb)))

end MatrixLength.Reflection

end
