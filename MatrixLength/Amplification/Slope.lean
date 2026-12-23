module

public import MatrixLength.Amplification.Curve
public import MatrixLength.Degree.Maximum

@[expose] public section

noncomputable section
namespace MatrixLength.Amplification
open Matrix Polynomial Module

variable {F : Type*} [Field F] {n b D i : ℕ} {A R T : Mat F n} {S : Set (Mat F n)}

theorem product_loss (A B : Mat F n) :
    A.rank + B.rank ≤ n + (A*B).rank := by
  let U := LinearMap.range B.mulVecLin
  have h := (A.mulVecLin.domRestrict U).finrank_range_add_finrank_ker
  rw [LinearMap.range_domRestrict,LinearMap.ker_domRestrict,
    ← Submodule.finrank_map_subtype_eq,Submodule.map_comap_subtype] at h
  have he := A.mulVecLin.finrank_range_add_finrank_ker
  rw [finrank_pi,Fintype.card_fin] at he
  have hl : finrank F (U ⊓ LinearMap.ker A.mulVecLin : Submodule F (Vec F n)) ≤
      finrank F (LinearMap.ker A.mulVecLin) := Submodule.finrank_mono inf_le_right
  rw [Matrix.rank,Matrix.rank,Matrix.rank,mulVecLin_mul,LinearMap.range_comp]
  change A.rank + finrank F U ≤ n + finrank F (Submodule.map A.mulVecLin U)
  change A.rank + _ = _ at he
  rw [← h, Nat.add_comm (finrank F (Submodule.map A.mulVecLin U)), ← Nat.add_assoc]
  exact Nat.add_le_add_right ((Nat.add_le_add_left hl _).trans he.le) _

theorem shift_loss (l : List F) (h : ∀ u : F, n ≤ (A-u • (1 : Mat F n)).rank + b) :
    n ≤ (factors A l).rank + b*l.length := by
  induction l with
  | nil => simp [factors]
  | cons u l ih =>
    have hp := product_loss (A-u • (1 : Mat F n)) (factors A l)
    have hu := h u
    rw [factors,List.length_cons,Nat.mul_succ]
    omega

variable [IsAlgClosed F]

theorem degree_shift (hd : (minpoly F A).natDegree ≤ D) (hb : b*D < n) :
    ∃ u : F, (A-u • (1 : Mat F n)).rank + b+1 ≤ n := by
  by_contra! h
  obtain ⟨l,hl,he⟩ := polynomial_as_factors A (minpoly F A)
  rw [minpoly.aeval,(minpoly.monic (Algebra.IsIntegral.isIntegral (R := F) A)).leadingCoeff,
    one_smul] at he
  have hh := shift_loss (A := A) (b := b) l (fun u => by have := h u; omega)
  rw [← he,rank_zero,zero_add] at hh
  exact hb.not_ge (hh.trans (Nat.mul_le_mul_left b (hl.le.trans hd)))

end MatrixLength.Amplification

end

noncomputable section
namespace MatrixLength.Amplification
open Matrix Polynomial

variable {F : Type*} [Field F] {a b n m p q s k d : ℕ}
    {S : Set (Mat F n)} {A : Polynomial (Mat F n)}

/-- For b positive this says that the limsup of length divided by
dimension for generating pairs over F is at most a/b. -/
def PairSlope (F : Type*) [Field F] (a b : ℕ) : Prop :=
  ∀ i : ℕ, 0 < i → ∃ K : ℕ, ∀ (N : ℕ) [NeZero N], K ≤ N →
    ∀ P Q : Mat F N, Algebra.adjoin F ({P,Q} : Set (Mat F N)) = ⊤ →
      b*i * length ({P,Q} : Set (Mat F N)) ≤ (a*i+1)*N

namespace PairSlope

theorem sample_cost {l : ℕ} (hp : p ≤ q) (hk : a*q < b*(k+1))
    (hm : b*(q+1)*(s*(k+1)+1) ≤ m) (hs : s ≤ m)
    (hl : b*(q+1)*l ≤ (a*(q+1)+1)*size m p) :
    l+1 < (m+1-s)*(k+1) := by
  let c := b*(q+1)
  have hq : (a*(q+1)+1)*p + 1 ≤ c*(k+1) := by
    calc
      _ ≤ (a*(q+1)+1)*q + 1 := Nat.add_le_add_right (Nat.mul_le_mul_left _ hp) _
      _ = (a*q+1)*(q+1) := by ring
      _ ≤ b*(k+1)*(q+1) := Nat.mul_le_mul_right _ hk
      _ = _ := by unfold c; ring
  have h : c*l + (m+1) ≤ c*((m+1)*(k+1)) := by
    calc
      _ ≤ (a*(q+1)+1)*size m p + (m+1) := Nat.add_le_add_right hl _
      _ = ((a*(q+1)+1)*p+1)*(m+1) := by rw [size]; ring
      _ ≤ c*(k+1)*(m+1) := Nat.mul_le_mul_right _ hq
      _ = _ := by ring
  change c*(s*(k+1)+1) ≤ m at hm
  rw [Nat.mul_add, Nat.mul_one] at hm
  have he : c*((m+1-s)*(k+1)) + c*(s*(k+1)) = c*((m+1)*(k+1)) := by
    rw [← Nat.mul_add,← Nat.add_mul,Nat.sub_add_cancel (by omega)]
  by_contra! hn
  have hf := Nat.mul_le_mul_left c hn
  rw [Nat.mul_add c l,Nat.mul_one] at hf
  omega

/-- Transfer from pairs of arbitrarily large size to one polynomial family
whose values have rank at most q after scalar shifts. -/
theorem curve [Infinite F] (h : PairSlope F a b) (hb : 0 < b)
    (ha : Flat S d A) (hg : Algebra.adjoin F (Set.range A.coeff) = ⊤)
    (ht : ∀ i, s < i → A.coeff i = 0)
    (hc : ∀ m : ℕ, s ≤ m → ∀ x : F, ∃ u : F,
      (point m A x - u • (1 : Mat F n)).rank ≤ q) :
    words S (d*(a*q/b)) = ⊤ := by
  let k := a*q/b
  have hk : a*q < b*(k+1) := by
    rw [Nat.mul_comm b]
    exact (Nat.div_lt_iff_lt_mul hb).mp (Nat.lt_succ_self k)
  obtain ⟨K,hK⟩ := h (q+1) (Nat.succ_pos _)
  let m := K + s + b*(q+1)*(s*(k+1)+1)
  have hm : s ≤ m := by unfold m; omega
  obtain ⟨p,hp,P,U,V,hP,hU,hc'⟩ := realize
    (fun i => letter_mem (Set.mem_range_self i)) hg ht hm (hc m hm)
  apply top_unique
  refine le_trans ?_ (Reflection.scale_words (k := k) ha)
  by_contra hn
  obtain ⟨T,ht,hi⟩ := exists_invisible (show words (Set.range A.coeff) k ≠ ⊤ from
    fun e => hn e.ge)
  apply ht
  apply moments_faithful hU hi
  by_cases hz : p = 0
  · subst p
    have he : size m 0 = 0 := by simp [size]
    have : IsEmpty (Fin (size m 0)) := by rw [he]; infer_instance
    ext i
    exact isEmptyElim i
  have hN : m+1 ≤ size m p := Nat.le_mul_of_pos_right _ (Nat.pos_of_ne_zero hz)
  have : NeZero (size m p) := ⟨by omega⟩
  have hl := hK _ (le_trans (show K ≤ m+1 by unfold m; omega) hN) P (U*V) hP
  have hcost := sample_cost hp hk (show b*(q+1)*(s*(k+1)+1) ≤ m by unfold m; omega) hm hl
  by_contra hne
  exact (hc'.transport hi hcost).not_full hne (at_length hP)

/-- The special case of a bound on all scalar-shift ranks in W₁. -/
theorem shifts [Infinite F] (h : PairSlope F a b) (hb : 0 < b)
    (hg : Algebra.adjoin F S = ⊤)
    (hc : ∀ X ∈ words S 1, ∃ u : F, (X - u • (1 : Mat F n)).rank ≤ q) :
    words S (a*q/b) = ⊤ := by
  obtain ⟨A,hA⟩ := encode hg
  simpa only [one_mul] using h.curve hb hA.flat hA.gen hA.tail
    (fun m _ x => hc _ (point_mem hA.flat m x))

theorem degree [IsAlgClosed F] (h : PairSlope F a b) (hb : 0 < b)
    (hg : Algebra.adjoin F S = ⊤) (hD : MaximumDegree S d) (hk : k*d < n) :
    words S (a*(n-(k+1))/b) = ⊤ := by
  apply h.shifts hb hg
  intro X hx
  obtain ⟨u,hu⟩ := degree_shift (hD.2 X hx) hk
  exact ⟨u,by omega⟩

end PairSlope
end MatrixLength.Amplification

end
