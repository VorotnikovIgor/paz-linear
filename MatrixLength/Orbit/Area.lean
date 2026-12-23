module

public import MatrixLength.Orbit.Joint

@[expose] public section

namespace SubspaceLength.Linear
open Module
open scoped Pointwise
variable {K : Type*} [Field K] {n ℓ M g u k i s h c m l e p t : ℕ}
  {S : Submodule K (Mat K n)}

/-- Excess over p steps of size h. -/
noncomputable def iterY (S : Submodule K (Mat K n)) (l h p : ℕ) : ℕ :=
  wordDim S (l+p) - wordDim S l - h*p

theorem IterData.excess_eq (d : IterData S ℓ M g u k i s h c m l e)
    (hu : 3*u ≤ M) (hp : p ≤ h) :
    wordDim S l + h*p + iterY S l h p = wordDim S (l+p) := by
  have hm : Monotone (fun j : ℕ => S^j) := fun _ _ hj => word_mono d.len.1 hj
  have := d.hu
  have := d.mh
  have := d.long
  have := d.l_eq
  have hb : wordDim S l + h*p ≤ wordDim S (l+p) := by
    induction p with
    | zero => simp
    | succ p ih =>
      have hh : h ≤ wordCut S m (l+p) :=
        (le_min le_rfl (by omega : h ≤ ℓ-(l+p))).trans (d.tail (l+p))
      have hj : wordDim S (l+p) + wordCut S m (l+p) ≤ wordDim S (l+p+1) :=
        minCutRank_jump hm (fun j => (pow_succ S j).ge) (by omega : m ≤ l+p)
      have := ih (by omega)
      rw [Nat.mul_succ, ← Nat.add_assoc, ← Nat.add_assoc l p 1]
      omega
  unfold iterY
  omega

theorem IterData.excess_step (d : IterData S ℓ M g u k i s h c m l e)
    (hu : 3*u ≤ M) (hp : 0 < p) (hp' : p ≤ h)
    (hc : IterCost S l h p t) :
    t*(iterY S l h (p-1)+(l+1-h)) ≤ (t+1)*iterY S l h p := by
  have := d.hu
  have := d.l_eq
  have h₁ := d.excess_eq hu hp'
  have h₂ := d.excess_eq hu (by omega : p-1 ≤ h)
  rw [← Nat.add_sub_assoc (show 1 ≤ p from hp)] at h₂
  have h₃ : h*p = h*(p-1)+h := by rw [← Nat.mul_succ, Nat.succ_eq_add_one, Nat.sub_add_cancel (show 1 ≤ p from hp)]
  have h₄ : wordDim S (l+p) - wordDim S (l+p-1) + iterY S l h (p-1) + (l+1-h) =
      iterY S l h p + (l+1) := by
    have := d.narrow.mono (by omega : l+p-1 ≤ l+p)
    omega
  have h₅ := congrArg (fun x => t*x) h₄
  simp only [Nat.mul_add] at h₅
  unfold IterCost at hc
  rw [Nat.mul_succ] at hc
  rw [Nat.add_mul, one_mul, Nat.mul_add]
  omega

end SubspaceLength.Linear

/-!
# An exact quadratic bound from long continuations

For p up to half of h−1, set t = h−1−p and J = l+1−h. The endpoint
cost at p gives (t+1)Y(p) ≥ t(Y(p−1)+J). The invariant below is the
lower bound on the corresponding sum of reciprocals. The proof
keeps all denominators cleared and absorbs the rounding at the midpoint.
-/

namespace SubspaceLength.Linear
variable {K : Type*} [Field K] {n ℓ M g u k i s h c m l e p t : ℕ}
  {S : Submodule K (Mat K n)}

private theorem orbit_advance {J X Y : ℕ}
    (hx : 2*p*(t+1)*J ≤ (p+2*t+3)*X)
    (hy : t*(X+J) ≤ (t+1)*Y) :
    2*(p+1)*t*J ≤ (p+2*t+2)*Y := by
  apply Nat.le_of_mul_le_mul_left _ (show 0 < (p+2*t+3)*(t+1) by positivity)
  linarith only [Nat.mul_le_mul_left (t*(p+2*t+2)) hx,
    Nat.mul_le_mul_left ((p+2*t+2)*(p+2*t+3)) hy,
    Nat.zero_le (t*J*p*(p+1))]

/-- The invariant after p steps reads 2 p t J ≤ (h+t) Y(p) with t=h−1−p. -/
private theorem orbit_midpoint {J : ℕ} {Y : ℕ → ℕ}
    (hh : 4 ≤ h) (hp : p = (h-1)/2)
    (hstep : ∀ j t, 0 < j → j ≤ p → j+t+1 = h → t*(Y (j-1)+J) ≤ (t+1)*Y j) :
    (h-2)*J ≤ 3*Y p := by
  have hbound (j : ℕ) (hj : j ≤ p) (t : ℕ) (ht : j+t+1 = h) :
      2*j*t*J ≤ (j+2*t+1)*Y j := by
    induction j generalizing t with
    | zero => simp
    | succ j ih =>
      have hx := ih (by omega) (t+1) (by omega)
      rw [show j+2*(t+1)+1=j+2*t+3 by omega] at hx
      have hy := hstep (j+1) t (by omega) hj ht
      rw [Nat.add_sub_cancel] at hy
      rw [show j+1+2*t+1=j+2*t+2 by omega]
      exact orbit_advance hx hy
  let t := h-1-p
  have he : p+t+1 = h := by unfold t; omega
  have hmid := hbound p le_rfl t he
  have hpt : (p+2*t+1)*(h-2) ≤ 6*p*t := by
    rcases (show t=p ∨ t=p+1 by omega) with ht | ht
    · rw [ht]
      have heq := congrArg (fun x : ℕ => (p+2*p+1)*x) (show h-2+1=2*p by omega)
      linarith only [heq,Nat.zero_le p]
    · rw [ht,show h-2=2*p by omega]
      linarith
  apply Nat.le_of_mul_le_mul_left _ (show 0 < p+2*t+1 by omega)
  linarith only [hmid, Nat.mul_le_mul_right J hpt]

/-- The initial area inequality keeps the midpoint away from the small
values where integer rounding might be significant. -/
private theorem IterData.orbit_height (d : IterData S ℓ M g u k i s h c m l e)
    (hc : c < m+g) (hlarge : 9*n^2 ≤ 2*M^2) : 4 ≤ h := by
  have hg := d.gk
  have hk := d.early
  have hu := d.ug
  have hm := d.mh
  have hh := d.hu
  have he := d.cover
  have ha : (g:ℤ)^2+2*((M:ℤ)-g)*u ≤ 2*(n:ℤ)^2+(u:ℤ)^2 := by
    rw [← Nat.cast_sub (show g ≤ M by omega)]
    exact_mod_cast d.area
  have hm' : 9*(n:ℤ)^2 ≤ 2*(M:ℤ)^2 := by exact_mod_cast hlarge
  by_contra! hf
  have hq : (M:ℤ)-u-g = 1 := by omega
  have hl : 7 ≤ (M:ℤ) := by omega
  have hn : ((M:ℤ)-u-g)^2=1 := by rw [hq]; norm_num
  nlinarith only [ha,hm',sq_nonneg ((M:ℤ)-2*g),hn,hl]

private theorem orbit_area_contra {J Y : ℕ}
    (hl : l+u+h=M) (hlarge : 9*n^2 ≤ 2*M^2)
    (hu : 3*u ≤ M) (hh : 4 ≤ h) (hhu : h ≤ u) (hp : 2*p < h)
    (hj : J+h=l+1) (hy : (h-2)*J ≤ 3*Y)
    (ha : 2*(h*p+Y)+l^2+2*u*(u+h) ≤ 2*n^2+2*u*p+u^2) : False := by
  have hM : 9*(n:ℤ)^2 ≤ 2*((l:ℤ)+u+h)^2 := by rw [← hl] at hlarge; exact_mod_cast hlarge
  have hY : ((h:ℤ)-2)*((l:ℤ)+1-h) ≤ 3*Y := by
    rw [show (l:ℤ)+1-h=J by omega, show (h:ℤ)-2=((h-2 : ℕ) : ℤ) by omega]
    exact_mod_cast hy
  have hA : 2*((h:ℤ)*p+Y)+(l:ℤ)^2+2*u*((u:ℤ)+h) ≤ 2*(n:ℤ)^2+2*u*p+(u:ℤ)^2 := by
    exact_mod_cast ha
  let D : ℤ := (l:ℤ)+h-2*u
  let z : ℤ := (u:ℤ)-h
  have hz : 0 ≤ z := by unfold z; omega
  have hd : 0 ≤ D := by unfold D; omega
  have ht : 0 ≤ ((h:ℤ)-1-2*p)*z := mul_nonneg (by omega) hz
  have hb : 0 ≤ ((h:ℤ)-4)*z := mul_nonneg (by omega) hz
  have hdz := mul_nonneg hd hz
  have h₁ := sq_nonneg (5*D-6)
  have h₂ := sq_nonneg (6*z-1)
  unfold D z at *
  linarith only [hM,hY,hA,ht,hb,hdz,h₁,h₂,show 4 ≤ (h:ℤ) by omega]

/-- All the long continuation costs together exclude 9n² ≤ 2M².
The argument needs no error term and no lower cutoff on n. -/
theorem IterData.orbit_impossible (d : IterData S ℓ M g u k i s h c m l e)
    (hc : c < m+g) (hlarge : 9*n^2 ≤ 2*M^2)
    (hcost : ∀ p t, OrbitBand S ℓ M g u k i s h c m l e p t → IterCost S l h p t) :
    False := by
  have hu := d.three_le_of_sq hlarge
  have hh := d.orbit_height hc hlarge
  have hl := d.l_eq
  have he := d.e_eq
  have hv := d.cover
  have hhu := d.hu
  let p := (h-1)/2
  have hp : 2*p < h := by unfold p; omega
  have hmid : (h-2)*(l+1-h) ≤ 3*iterY S l h p := by
    apply orbit_midpoint hh rfl
    intro j t hj hjp ht
    apply d.excess_step hu hj (by omega)
    rcases le_or_gt j e with hje | hje
    · have hx := d.excess_eq hu (by omega : j ≤ h)
      have hw := d.narrow.before (l+j) (by omega) (by omega)
      exact Nat.add_le_add (by omega) (Nat.mul_le_mul_left t (by omega))
    exact hcost _ _ ⟨d,hc,hje,by omega,by omega,by omega,by omega⟩
  have hb := d.interval_bound p (by omega) (by omega) (by omega)
  have hx := d.excess_eq hu (by omega : p ≤ h)
  rw [← hx, Nat.add_assoc (wordDim S l), Nat.add_sub_cancel_left,
    show M-l=u+h by omega] at hb
  exact orbit_area_contra hl hlarge hu hh hhu hp (by omega) hmid hb

end SubspaceLength.Linear
