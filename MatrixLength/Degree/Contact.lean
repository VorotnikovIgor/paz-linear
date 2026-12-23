module

public import MatrixLength.Degree.Reach

@[expose] public section

noncomputable section
namespace MatrixLength
open Matrix Module
variable {F : Type*} [Field F] {n k : ℕ} {S : Set (Mat F n)} {T A P D R : Mat F n}

/-- Rank lost when multiplying P on the left by D. -/
theorem rank_loss (D P : Mat F n) :
    (D*P).rank + finrank F (LinearMap.range P.mulVecLin ⊓ LinearMap.ker D.mulVecLin :
      Submodule F (Vec F n)) = P.rank := by
  let U := LinearMap.range P.mulVecLin
  have e := (D.mulVecLin.domRestrict U).finrank_range_add_finrank_ker
  rw [LinearMap.range_domRestrict, LinearMap.ker_domRestrict,
    ← Submodule.finrank_map_subtype_eq, Submodule.map_comap_subtype] at e
  rw [Matrix.rank, Matrix.mulVecLin_mul, LinearMap.range_comp]
  exact e

theorem lost_rank_ge (him : LinearMap.range R.mulVecLin ≤ LinearMap.range P.mulVecLin)
    (hk : D*R = 0) : (D*P).rank + R.rank ≤ P.rank := by
  have hx : LinearMap.range R.mulVecLin ≤ LinearMap.ker D.mulVecLin := by
    rintro _ ⟨x, rfl⟩
    change D *ᵥ (R *ᵥ x) = 0
    rw [mulVec_mulVec, hk, zero_mulVec]
  exact (Nat.add_le_add_left (Submodule.finrank_mono (le_inf him hx)) _).trans (rank_loss D P).le

def factors (A : Mat F n) : List F → Mat F n
  | [] => 1
  | c :: t => (A - c • (1 : Mat F n)) * factors A t

theorem factor_comm (c : F) (hp : A*P = P*A) :
    (A - c • (1 : Mat F n)) * P = P * (A - c • (1 : Mat F n)) := by
  rw [sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, one_mul, mul_one, hp]

theorem factors_comm (l : List F) (hp : A*P = P*A) :
    factors A l * P = P * factors A l := by
  induction l with
  | nil => simp [factors]
  | cons c l ih => rw [factors, mul_assoc, ih, ← mul_assoc, factor_comm _ hp, mul_assoc]

theorem next_comm (c : F) (hp : A*P = P*A) :
    A * ((A - c • (1 : Mat F n)) * P) = (A - c • (1 : Mat F n)) * P * A := by
  rw [← mul_assoc, ← factor_comm c (A := A) (P := A) rfl, mul_assoc, hp, mul_assoc]

theorem factors_snoc (A : Mat F n) (l : List F) (c : F) :
    factors A (c::l) = factors A l * (A - c • (1 : Mat F n)) := by
  apply Eq.symm
  rw [factors]
  apply factors_comm
  rw [mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc, mul_one, one_mul]

theorem factors_mem (ha : A ∈ words S 1) (l : List F) : factors A l ∈ words S l.length := by
  induction l with
  | nil => exact one_mem
  | cons c t ih =>
    rw [List.length_cons, Nat.add_comm, factors]
    exact mul_mem (Submodule.sub_mem _ ha (Submodule.smul_mem _ _ one_mem)) ih

end MatrixLength

end

noncomputable section
namespace MatrixLength
open Matrix Module
variable {F : Type*} [Field F] {n k d : ℕ} {S : Set (Mat F n)} {T H A P R : Mat F n}

theorem connect_at (h : reach S k T = ⊤) (hh : H ≠ 0) :
    ∃ A ∈ words S k, H*A*T ≠ 0 := by
  by_contra! hz
  have hle : reach S k T ≤ LinearMap.ker H.mulVecLin := by
    apply Submodule.span_le.mpr
    rintro _ ⟨A, ha, x, rfl⟩
    change H *ᵥ (A *ᵥ (T *ᵥ x)) = 0
    rw [mulVec_mulVec (T *ᵥ x), mulVec_mulVec, hz A ha, zero_mulVec]
  rw [h] at hle
  apply hh
  apply Matrix.mulVec_injective
  funext v
  rw [zero_mulVec]
  exact hle (Submodule.mem_top (x := v))

theorem shifted_mem (ha : A ∈ words S 1) (c : F) :
    A - c • (1 : Mat F n) ∈ words S 1 :=
  Submodule.sub_mem _ ha (Submodule.smul_mem _ _ one_mem)

theorem range_left_of_comm (hc : A*P = P*A) (c : F) :
    LinearMap.range ((A - c • (1 : Mat F n))*P).mulVecLin ≤ LinearMap.range P.mulVecLin := by
  rw [factor_comm c hc, Matrix.mulVecLin_mul]
  exact LinearMap.range_comp_le_range _ _

end MatrixLength

end

noncomputable section
namespace MatrixLength
open Matrix Module
variable {F : Type*} [Field F] {n k d : ℕ} {S : Set (Mat F n)} {T A P B : Mat F n}

/-- Successively lower a commuting matrix, stopping just before the image
of B*T would be killed. -/
theorem last_shift [IsAlgClosed F] [NeZero n] (hg : Algebra.adjoin F S = ⊤)
    (ht : T ≠ 0) (hi : Invisible S (2*n-2) T) (ha : A ∈ words S 1)
    (hp : P ∈ words S d) (hc : A*P = P*A) (hb : B ∈ words S k)
    (hcost : d + k + P.rank ≤ n+1) (hne : P*B*T ≠ 0) :
    ∃ c : F, ((A - c • (1 : Mat F n))*P).rank + 2 ≤ P.rank := by
  suffices aux : ∀ m : ℕ, ∀ {R : Mat F n} {j : ℕ}, R.rank ≤ m → R ∈ words S j →
      A*R = R*A → j + k + R.rank ≤ n+1 → R*B*T ≠ 0 →
      LinearMap.range R.mulVecLin ≤ LinearMap.range P.mulVecLin →
      ∃ c : F, ((A - c • (1 : Mat F n))*P).rank + 2 ≤ P.rank from
    aux _ le_rfl hp hc hcost hne le_rfl
  intro m
  induction m with
  | zero =>
    intro R j hr _ _ _ hne _
    have := matrix_rank_pos (show R ≠ 0 from fun e => hne (by rw [e, zero_mul, zero_mul]))
    omega
  | succ m ih =>
    intro R j hr hw hcomm hbound hn hrp
    have hr0 : R ≠ 0 := fun e => hn (by rw [e, zero_mul, zero_mul])
    obtain ⟨c, hdrop⟩ := lower_commuting hr0 hcomm
    let D := A - c • (1 : Mat F n)
    change (D*R).rank < R.rank at hdrop
    by_cases hz : D * R * B * T = 0
    · have hw' : R * B ∈ words S n :=
        words_mono (by have := matrix_rank_pos hr0; omega : j+k ≤ n) (mul_mem hw hb)
      have h₂ : 2 ≤ (R*B*T).rank := by
        have := obstruction_no_rank_one hg ht hi hw'
        have := matrix_rank_pos hn
        omega
      have him : LinearMap.range (R*B*T).mulVecLin ≤ LinearMap.range P.mulVecLin := by
        rw [mul_assoc, mulVecLin_mul]
        exact (LinearMap.range_comp_le_range _ _).trans hrp
      rw [mul_assoc D R B, mul_assoc D (R*B) T] at hz
      exact ⟨c, (Nat.add_le_add_left h₂ _).trans (lost_rank_ge him hz)⟩
    · have hw' : D * R ∈ words S (1+j) := mul_mem (shifted_mem ha c) hw
      exact ih (R := D*R) (j := 1+j) (by omega) hw' (next_comm c hcomm) (by omega) hz
        ((range_left_of_comm hcomm c).trans hrp)

end MatrixLength

end

/-!
# The rank of a shortest connecting word

If P w T is nonzero and every shorter product vanishes, each cut of w
factors the product through a successive quotient of the spaces reached
from the image of T. Its rank bounds each increment from below.
-/
noncomputable section
namespace MatrixLength
open Matrix Module
variable {F : Type*} [Field F] {n k i j : ℕ} {S : Set (Mat F n)}
    {T P : Mat F n} {w : List (Mat F n)}

def Kills (S : Set (Mat F n)) (T P : Mat F n) (i : ℕ) : Prop :=
  ∀ X ∈ words S i, P*X*T = 0

theorem Kills.mono (h : Kills S T P i) (hle : j ≤ i) : Kills S T P j :=
  fun X hx => h X (words_mono hle hx)

theorem Kills.le_ker (h : Kills S T P i) : reach S i T ≤ LinearMap.ker P.mulVecLin := by
  apply Submodule.span_le.mpr
  rintro _ ⟨X,hX,x,rfl⟩
  change P *ᵥ (X *ᵥ (T *ᵥ x)) = 0
  rw [mulVec_mulVec (T *ᵥ x),mulVec_mulVec,h X hX,zero_mulVec]

theorem Kills.proper (h : Kills S T P i) (hp : P ≠ 0) : reach S i T ≠ ⊤ := by
  intro he
  obtain ⟨X,hx,hn⟩ := connect_at he hp
  exact hn (h X hx)

theorem Kills.dim_le (h : Kills S T P i) : finrank F (reach S i T) + P.rank ≤ n := by
  have he := P.mulVecLin.finrank_range_add_finrank_ker
  rw [finrank_pi,Fintype.card_fin,add_comm] at he
  exact (Nat.add_le_add_right (Submodule.finrank_mono h.le_ker) _).trans he.le

theorem reach_between (hg : Algebra.adjoin F S = ⊤) (ht : T ≠ 0)
    (h : reach S k T ≠ ⊤) (hle : i ≤ k) :
    finrank F (reach S i T) + (k-i) ≤ finrank F (reach S k T) := by
  induction k with
  | zero =>
    obtain rfl : i = 0 := Nat.eq_zero_of_le_zero hle
    exact le_rfl
  | succ k ih =>
    by_cases he : i = k+1
    · rw [he,Nat.sub_self,Nat.add_zero]
    have h₀ : reach S k T ≠ ⊤ :=
      fun e => h (top_unique (e ▸ reach_mono (S := S) (T := T) (Nat.le_succ k)))
    have h₁ := ih h₀ (by omega)
    have hs : reach S k T < reach S (k+1) T :=
      lt_of_le_not_ge (reach_mono (Nat.le_succ _)) fun hh => h₀ (reach_stable hg ht hh)
    have h₂ := Submodule.finrank_lt_finrank_of_lt hs
    omega

theorem exists_contact (h : ¬ Kills S T P k) :
    ∃ w : List (Mat F n), (∀ X ∈ w, X ∈ S) ∧ w.length ≤ k ∧ P*w.prod*T ≠ 0 := by
  by_contra! he
  apply h
  intro X hx
  induction hx using Submodule.span_induction with
  | mem X hx =>
    obtain ⟨w,hw,hl,rfl⟩ := hx
    exact he _ hw hl
  | zero => simp
  | add X Y _ _ hx hy => rw [mul_add,add_mul,hx,hy,add_zero]
  | smul c X _ hx => rw [mul_smul_comm,smul_mul_assoc,hx,smul_zero]

theorem contact_step (hw : ∀ X ∈ w, X ∈ S) (hmin : ∀ j < w.length, Kills S T P j)
    (hi : i < w.length) :
    finrank F (reach S i T) + (P*w.prod*T).rank ≤ finrank F (reach S (i+1) T) := by
  let a := w.length - (i+1)
  let D := P * (w.take a).prod
  let R := reach S (i+1) T
  have h₁ : reach S i T ≤ LinearMap.ker D.mulVecLin := by
    apply Kills.le_ker
    intro X hx
    have ht := prod_mem (S := S) (w.take a) (fun _ hy => hw _ (List.mem_of_mem_take hy))
      (by rw [List.length_take]; exact min_le_left _ _ : (w.take a).length ≤ a)
    unfold D
    rw [mul_assoc P]
    exact hmin (a+i) (by unfold a; omega) _ (mul_mem ht hx)
  have h₂ : LinearMap.range (P*w.prod*T).mulVecLin ≤ R.map D.mulVecLin := by
    rintro _ ⟨v,rfl⟩
    have ht := prod_mem (S := S) (w.drop a) (fun _ hy => hw _ (List.mem_of_mem_drop hy))
      (by rw [List.length_drop]; unfold a; omega : (w.drop a).length ≤ i+1)
    refine ⟨_,Submodule.subset_span ⟨_,ht,v,rfl⟩,?_⟩
    have hprod : (w.take a).prod * (w.drop a).prod = w.prod := by
      rw [← List.prod_append,List.take_append_drop]
    unfold D
    rw [mulVecLin_apply,mulVecLin_apply,mulVec_mulVec,mulVec_mulVec,
      mul_assoc P (w.take a).prod,hprod]
  have hd := (D.mulVecLin.domRestrict R).finrank_range_add_finrank_ker
  rw [LinearMap.range_domRestrict,LinearMap.ker_domRestrict,
    ← Submodule.finrank_map_subtype_eq,Submodule.map_comap_subtype,add_comm] at hd
  exact (Nat.add_le_add (Submodule.finrank_mono (le_inf (reach_mono (Nat.le_succ i)) h₁))
    (Submodule.finrank_mono h₂)).trans hd.le

theorem contact_growth (hw : ∀ X ∈ w, X ∈ S) (hmin : ∀ j < w.length, Kills S T P j)
    (hi : i ≤ w.length) :
    T.rank + i * (P*w.prod*T).rank ≤ finrank F (reach S i T) := by
  induction i with
  | zero =>
    rw [zero_mul,add_zero]
    exact Submodule.finrank_mono range_le_reach
  | succ i ih =>
    rw [Nat.succ_mul,← add_assoc]
    exact (Nat.add_le_add_right (ih (by omega)) _).trans (contact_step hw hmin hi)

theorem contact_jumps [NeZero n] (hg : Algebra.adjoin F S = ⊤) (ht : T ≠ 0)
    (hi : Invisible S (2*n-2) T) (hp : P ∈ words S j) (hle : j+k ≤ n)
    (hm : ∀ l < k, Kills S T P l) (hne : ¬ Kills S T P k) (hb : i ≤ k) :
    T.rank + i*2 ≤ finrank F (reach S i T) := by
  obtain ⟨w,hw,hl,hw'⟩ := exists_contact hne
  have hwmem := prod_mem w hw le_rfl
  have hk : w.length = k := le_antisymm hl (le_of_not_gt fun e => hw' (hm _ e _ hwmem))
  have h₁ := obstruction_no_rank_one hg ht hi (words_mono
    (by omega : j+w.length ≤ n) (mul_mem hp hwmem))
  have h₂ := matrix_rank_pos hw'
  have h₃ : 2 ≤ (P*w.prod*T).rank := by omega
  exact (Nat.add_le_add_left (Nat.mul_le_mul_left _ h₃) _).trans
    (contact_growth hw (by rw [hk]; exact hm) (by omega))

theorem contact_through [NeZero n] (hg : Algebra.adjoin F S = ⊤) (ht : T ≠ 0)
    (hi : Invisible S (2*n-2) T) (hp : P ∈ words S j) (hle : j+k ≤ n)
    (hne : ¬ Kills S T P k) (hm : ∀ l < i, Kills S T P l) :
    T.rank + i*2 ≤ finrank F (reach S i T) := by
  classical
  have h : ∃ l, ¬ Kills S T P l := ⟨k,hne⟩
  have hk := Nat.find_min' h hne
  exact contact_jumps hg ht hi hp (by omega : j+Nat.find h ≤ n)
    (fun _ hl => not_not.mp (Nat.find_min h hl)) (Nat.find_spec h)
    (le_of_not_gt fun e => Nat.find_spec h (hm _ e))

end MatrixLength

end

noncomputable section
namespace MatrixLength
open Matrix Module
variable {F : Type*} [Field F] {n : ℕ}

theorem factors_append (A : Mat F n) (l r : List F) :
    factors A (l ++ r) = factors A l * factors A r := by
  induction l with
  | nil => simp [factors]
  | cons c t ih => rw [List.cons_append, factors, ih, factors, mul_assoc]

end MatrixLength

end

/-!
# Counting kernel dimensions inside an earlier reach space

A product of shifts kills the space reached after i steps. Omitting
a shift leaves rank at least two for a suitable word of length at most
i. Moving the remaining shifts to the right places these two dimensions
in the next kernel quotient, at a cost of one step per moved shift.
-/

noncomputable section
namespace MatrixLength
open Matrix Module
variable {F : Type*} [Field F] {n i b : ℕ} {S : Set (Mat F n)} {A R T : Mat F n}

private theorem kernel_layer {M : Submodule F (Vec F n)} {P D Y : Mat F n}
    (hm : LinearMap.range Y.mulVecLin ≤ M) (hz : D*P*Y = 0) :
    finrank F (M ⊓ LinearMap.ker P.mulVecLin : Submodule F (Vec F n)) + (P*Y).rank ≤
    finrank F (M ⊓ LinearMap.ker (D*P).mulVecLin : Submodule F (Vec F n)) := by
  have hk : LinearMap.ker P.mulVecLin ≤ LinearMap.ker (D*P).mulVecLin := by
    rw [mulVecLin_mul]
    exact LinearMap.ker_le_ker_comp _ _
  let V := M ⊓ LinearMap.ker (D*P).mulVecLin
  have hy : LinearMap.range Y.mulVecLin ≤ V := by
    apply le_inf hm
    rintro _ ⟨x,rfl⟩
    rw [LinearMap.mem_ker,mulVecLin_apply,mulVecLin_apply,mulVec_mulVec,hz,zero_mulVec]
  have hle : (P*Y).rank ≤ finrank F (V.map P.mulVecLin) := by
    rw [Matrix.rank,mulVecLin_mul,LinearMap.range_comp]
    exact Submodule.finrank_mono (Submodule.map_mono hy)
  have hd := (P.mulVecLin.domRestrict V).finrank_range_add_finrank_ker
  rw [LinearMap.range_domRestrict,LinearMap.ker_domRestrict,
    ← Submodule.finrank_map_subtype_eq,Submodule.map_comap_subtype] at hd
  have he : V ⊓ LinearMap.ker P.mulVecLin = M ⊓ LinearMap.ker P.mulVecLin := by
    unfold V
    rw [inf_assoc,inf_eq_right.mpr hk]
  rw [he,Nat.add_comm] at hd
  exact (Nat.add_le_add_left hle _).trans hd.le

private theorem commute_prefix (hc : A*R = R*A) (q l : List F) (X T : Mat F n) :
    factors A l * R * (factors A q * X * T) = factors A (q ++ l) * R * X * T := by
  have h : A * (factors A l * R) = factors A l * R * A := by
    rw [← mul_assoc,← factors_comm l (A := A) (P := A) rfl, mul_assoc,hc,mul_assoc]
  rw [factors_append,mul_assoc (factors A q) (factors A l) R,factors_comm q h]
  simp only [mul_assoc]

private theorem loss_in_reach_aux (ha : A ∈ words S 1) (hc : A*R = R*A)
    (l q : List F) (hi : i ≤ b) (hz : ∀ X ∈ words S i, factors A (q ++ l) * R * X * T = 0)
    (h : ∀ t : List F, t.Sublist l → t.length < l.length →
      ∃ X ∈ words S i, 2 ≤ (factors A (q ++ t) * R * X * T).rank) :
    finrank F (reach S b T ⊓ LinearMap.ker R.mulVecLin : Submodule F (Vec F n)) +
      2 * min (b-i+1-q.length) l.length ≤
    finrank F (reach S b T ⊓ LinearMap.ker (factors A l * R).mulVecLin :
      Submodule F (Vec F n)) := by
  induction l generalizing q with
  | nil => rw [factors,one_mul]; simp
  | cons c l ih =>
    have hh := ih (q ++ [c]) (by rw [← List.append_cons]; exact hz)
      (fun t ht hlt => by
        rw [← List.append_cons]
        exact h (c::t) (ht.cons_cons c) (by simpa only [List.length_cons] using Nat.succ_lt_succ hlt))
    let P := factors A l * R
    let D := A - c • (1 : Mat F n)
    have he : factors A (c::l) * R = D*P := by rw [factors,mul_assoc]
    rw [he]
    by_cases hcost : q.length + i ≤ b
    · obtain ⟨X,hx,hX⟩ := h l (List.sublist_cons_self c l) (by simp)
      let Y := factors A q * X * T
      have hm : LinearMap.range Y.mulVecLin ≤ reach S b T := by
        rintro _ ⟨x,rfl⟩
        exact Submodule.subset_span ⟨factors A q * X,
          words_mono hcost (mul_mem (factors_mem ha q) hx),x,mulVec_mulVec x _ _⟩
      have hy : D*P*Y = 0 := by
        unfold Y
        rw [← he,commute_prefix hc]
        exact hz X hx
      have hr : 2 ≤ (P*Y).rank := by
        unfold P Y
        rw [commute_prefix hc]
        exact hX
      have hk := (Nat.add_le_add_left hr _).trans (kernel_layer hm hy)
      have hsum := (Nat.add_le_add_right hh 2).trans hk
      have heq : min (b-i+1-q.length) (c::l).length =
          min (b-i+1-(q++[c]).length) l.length + 1 := by
        rw [List.length_cons,List.length_append,List.length_singleton]
        omega
      rw [heq,Nat.mul_succ,← Nat.add_assoc]
      exact hsum
    · have hker : LinearMap.ker P.mulVecLin ≤ LinearMap.ker (D*P).mulVecLin := by
        rw [mulVecLin_mul D P]
        exact LinearMap.ker_le_ker_comp _ _
      have h₀ : b-i+1-q.length = 0 := by omega
      have h₁ : b-i+1-(q ++ [c]).length = 0 := by rw [List.length_append]; omega
      simp only [h₀,h₁,Nat.zero_min,mul_zero,add_zero] at hh ⊢
      exact hh.trans (Submodule.finrank_mono (inf_le_inf_left _ hker))

theorem loss_in_reach (ha : A ∈ words S 1) (hc : A*R = R*A) (l : List F)
    (hi : i ≤ b) (hz : ∀ X ∈ words S i, factors A l * R * X * T = 0)
    (h : ∀ t : List F, t.Sublist l → t.length < l.length →
      ∃ X ∈ words S i, 2 ≤ (factors A t * R * X * T).rank) :
    finrank F (reach S b T ⊓ LinearMap.ker R.mulVecLin : Submodule F (Vec F n)) +
      2 * min (b+1-i) l.length ≤
    finrank F (reach S b T ⊓ LinearMap.ker (factors A l * R).mulVecLin :
      Submodule F (Vec F n)) := by
  rw [show b+1-i = b-i+1 from by omega]
  simpa only [List.length_nil,Nat.sub_zero] using
    loss_in_reach_aux (b := b) ha hc l [] hi hz (fun t ht hlt => h t ht hlt)

end MatrixLength

end

/-! # Splitting products of commuting shifts while retaining sublists -/
namespace MatrixLength

/-- A sublist determines a complementary list, with each repeated root
counted separately. Adding any sublist of the complement to the selected
factors still yields a subproduct of the original list. -/
theorem subproduct_split {F : Type*} [Field F] {n : ℕ} {q p : List F}
    (A : Mat F n) (h : q.Sublist p) :
    ∃ l : List F, l.length + q.length = p.length ∧ factors A p = factors A l * factors A q ∧
      ∀ t : List F, t.Sublist l → ∃ w : List F, w.Sublist p ∧ w.length = t.length + q.length ∧
        factors A w = factors A t * factors A q := by
  induction h with
  | slnil =>
    refine ⟨[],rfl,by simp [factors],fun t ht => ⟨t,ht,rfl,?_⟩⟩
    simp [factors]
  | cons a h ih =>
    obtain ⟨l,hl,hf,hs⟩ := ih
    refine ⟨a::l,by simp only [List.length_cons]; omega,?_,?_⟩
    · rw [factors,hf,factors,mul_assoc]
    intro t ht
    rcases List.sublist_cons_iff.mp ht with ht | ⟨r,rfl,hr⟩
    · obtain ⟨w,hw,hwlen,hwf⟩ := hs t ht
      exact ⟨w,hw.cons a,hwlen,hwf⟩
    · obtain ⟨w,hw,hwlen,hwf⟩ := hs r hr
      refine ⟨a::w,hw.cons_cons a,by simp only [List.length_cons]; omega,?_⟩
      rw [factors,hwf,factors,mul_assoc]
  | cons_cons a h ih =>
    obtain ⟨l,hl,hf,hs⟩ := ih
    refine ⟨l,by simp only [List.length_cons]; omega,?_,?_⟩
    · rw [factors_snoc,factors_snoc,hf,mul_assoc]
    intro t ht
    obtain ⟨w,hw,hwlen,hwf⟩ := hs t ht
    refine ⟨a::w,hw.cons_cons a,by simp only [List.length_cons]; omega,?_⟩
    rw [factors_snoc,factors_snoc,hwf,mul_assoc]

/-- Choose a sublist satisfying P for which every proper sublist fails P. -/
theorem shortest_sublist {F : Type*} {p : List F} (P : List F → Prop) (h : P p) :
    ∃ q : List F, q.Sublist p ∧ P q ∧
      ∀ w : List F, w.Sublist q → w.length < q.length → ¬P w := by
  classical
  have hex : ∃ k : ℕ, ∃ q : List F, q.Sublist p ∧ P q ∧ q.length = k :=
    ⟨p.length,p,List.Sublist.refl _,h,rfl⟩
  obtain ⟨q,hq,hp,hk⟩ := Nat.find_spec hex
  refine ⟨q,hq,hp,fun w hw hlt hP => ?_⟩
  exact Nat.find_min hex (hlt.trans_eq hk) ⟨w,hw.trans hq,hP,rfl⟩

end MatrixLength
