module

public import MatrixLength.Linear.Chains

@[expose] public section

namespace SubspaceLength.Linear
open scoped Pointwise
variable {K : Type*} [Field K] {n a b j t s : ℕ} {S : Submodule K (Mat K n)}

/-- A row equality spreads by one row per additional column. -/
theorem wordCut_fan (hs : (1 : Mat K n) ∈ S) (hab : a < b)
    (he : wordCut S a b = wordCut S (a+1) b)
    (hbs : b ≤ s) (haj : a ≤ j) (hj : j ≤ a+1+(s-b)) :
    wordCut S j s = wordCut S a s := by
  obtain ⟨U, W, h⟩ := exists_greatestChain (X := fun i : ℕ => S^i) hs
    (fun i => (pow_succ' S i).ge) (fun i => (pow_succ S i).ge) hab he
  have hW : S^(s-b) * S^(a+1) ≤ W s := h.orbit_W hbs
  rw [← pow_add] at hW
  exact h.rank_eq_of_cover haj ((word_mono hs (by omega : j ≤ s-b+(a+1))).trans hW)

/-- If the last two columns agree at row t+1, any repeated entry in the
last column at rows a,a+1 with a ≤ t forces constancy through row t+2. -/
theorem wordCut_plateau (hs : (1 : Mat K n) ∈ S) (ht : t < b)
    (hc : wordCut S (t+1) b = wordCut S (t+1) (b+1))
    (he : wordCut S a (b+1) = wordCut S (a+1) (b+1))
    (haj : a ≤ j) (hj : j ≤ t+2) :
    wordCut S j (b+1) = wordCut S a (b+1) := by
  have hm : Monotone (fun i : ℕ => S^i) := fun _ _ h => word_mono hs h
  have col (i : ℕ) (hi : i ≤ t+1) : wordCut S i b = wordCut S i (b+1) :=
    minCutRank_eq_cols hs hm hi (Nat.le_succ b) hc
  induction j, haj using Nat.le_induction with
  | base => rfl
  | succ j haj ih =>
    by_cases hja : j = a
    · subst j
      exact he.symm
    have h1 := ih (by omega)
    have h2 : wordCut S (j-1) (b+1) = wordCut S j (b+1) := by
      apply le_antisymm
      · exact minCutRank_rows S hm _ (by omega : j-1 ≤ j)
      · rw [h1]
        exact minCutRank_rows S hm _ (by omega : a ≤ j-1)
    have h3 : wordCut S (j-1) b = wordCut S (j-1+1) b := by
      rw [show j-1+1 = j by omega, col (j-1) (by omega), col j (by omega)]
      exact h2
    exact (wordCut_fan hs (by omega : j-1 < b) h3 (Nat.le_succ b)
      (by omega : j-1 ≤ j+1) (by omega)).trans (h2.trans h1)

end SubspaceLength.Linear

namespace SubspaceLength.Linear
open Module
open scoped Pointwise

variable {K : Type*} [Field K] {n i k s t : ℕ} {S : Submodule K (Mat K n)}
  {X U W V Z : ℕ → Submodule K (Mat K n)}

theorem leastBase_word (S : Submodule K (Mat K n)) (i t : ℕ) :
    leastBase S (fun j => S^j) i t = S^(i+t) := by
  cases t with
  | zero => rfl
  | succ t =>
    rw [leastBase, ← pow_add, show t + (i+1) = i+t.succ by omega]

/-- If a transition is nontrivial, a new word already lies in the
intersection of the new input with the old output. -/
theorem LeastChain.word_strict (h : LeastChain S (fun j => S^j) U W V Z i k s)
    (ht : t < s-k+1) (hne : ¬ V (t+1) ≤ V t) :
    V t < V (t+1) ⊓ Z t := by
  refine lt_of_le_not_ge (le_inf (h.mono_V (Nat.le_succ _)) (h.le_Z t)) ?_
  intro hbad
  have hb := (h.cut t).lower
  have hc := (h.cut (t+1)).lower
  rw [leastBase_word] at hb hc
  have hj : S^(i+t) ≤ V (t+1) := by
    apply (h.cut (t+1)).toOptimalCut.closed h.greatest.one
    · exact word_mono h.greatest.one (by have := h.greatest.index; have := h.start; omega)
    · rw [← pow_succ, show i+t+1 = i+(t+1) by omega]
      exact hc
  have hj' := (le_inf hj hb).trans hbad
  have hl : leastBase S (fun j => S^j) i (t+1) ≤ Z t := by
    rw [leastBase_word, ← Nat.add_assoc, pow_succ]
    exact (Submodule.mul_le.mpr fun _ hA _ hB => Submodule.mul_mem_mul (hj' hA) hB).trans
      (h.cut t).right
  exact hne ((h.cut (t+1)).least _ _
    ((h.optimal ht.le).enlarge_lower (h.base_lower (t+1)) hl)).1

/-- The contribution of a word transition exceeds the rank of the identity
map on its two quotients by at least one. -/
theorem LeastChain.word_gain (h : LeastChain S (fun j => S^j) U W V Z i k s)
    (ht : t < s-k+1) (hn : 0 < n)
    (h18 : n + finrank K (Z t) ≤ finrank K ↥(V (t+1) ⊔ Z t)) :
    n+1 + finrank K (V t) ≤ finrank K (V (t+1)) := by
  have hne : ¬ V (t+1) ≤ V t := by
    intro hle
    rw [sup_eq_right.mpr (hle.trans (h.le_Z t))] at h18
    omega
  have := Submodule.finrank_lt_finrank_of_lt (h.word_strict ht hne)
  have := Submodule.finrank_sup_add_finrank_inf_eq (V (t+1)) (Z t)
  omega

end SubspaceLength.Linear

/-!
# Shortening the initial segment of a chain of word cuts

The first row of a given height has strictly increasing predecessors
when the two columns agree there. The horizontal equality at the
earlier column then gives a whole rectangle with that same height.
-/

namespace SubspaceLength.Linear
open scoped Pointwise

variable {K : Type*} [Field K] {n i k s h c m u : ℕ} {S : Submodule K (Mat K n)}

/-- A repetition before the first attainment would force an earlier
attainment by propagation along the two equal columns. -/
theorem repeated_cut_chain_strict (hs : (1 : Mat K n) ∈ S) (his : i < s)
    (he : wordCut S i s = wordCut S i (s+1)) (hh : wordCut S i s = h)
    (hmi : m ≤ i) (hfirst : ∀ j < m, wordCut S j s ≠ h) :
    ∀ j < m, wordCut S j s < wordCut S (j+1) s := by
  have hmono : Monotone (fun a : ℕ => S^a) := fun _ _ h => word_mono hs h
  have hcol (a : ℕ) (ha : a ≤ i) : wordCut S a s = wordCut S a (s+1) :=
    minCutRank_eq_cols hs hmono ha (Nat.le_succ s) he
  intro j hj
  apply lt_of_le_of_ne (minCutRank_rows S hmono s (Nat.le_succ j))
  intro hrep
  have hrep' := (hcol j (by omega)).symm.trans (hrep.trans (hcol (j+1) (by omega)))
  have hp := wordCut_plateau hs (by omega : i-1 < s) (hcol (i-1+1) (by omega))
    hrep' (by omega : j ≤ i) (by omega)
  exact hfirst j hj ((hcol j (by omega)).trans (hp.symm.trans (he.symm.trans hh)))

/-- Both columns stay at height h throughout the shortened chain. -/
theorem repeated_cut_chain_index (hs : Generates S) (hi : i < k) (hks : k ≤ s)
    (hflat : wordCut S i k = wordCut S (i+1) k)
    (he : wordCut S i s = wordCut S i (s+1)) (hh : wordCut S i s = h)
    (hc : c = i+(s-k+1)) (hproper : S^s ≠ ⊤) :
    ∃ m, m < h ∧ m ≤ i ∧ wordCut S m s = h ∧
      (∀ j < m, wordCut S j s < wordCut S (j+1) s) ∧
      ∀ j, m ≤ j → j ≤ c → wordCut S j s = h ∧ wordCut S j (s+1) = h := by
  classical
  have hmono : Monotone (fun a : ℕ => S^a) := fun _ _ h => word_mono hs.1 h
  have hex : ∃ j, wordCut S j s = h := ⟨i,hh⟩
  let m := Nat.find hex
  have hmi : m ≤ i := Nat.find_min' hex hh
  have hmh : wordCut S m s = h := Nat.find_spec hex
  have hr := repeated_cut_chain_strict hs.1 (hi.trans_le hks) he hh hmi
    (fun _ hj => Nat.find_min hex hj)
  have hpos : 0 < wordCut S 0 s := by
    apply minCutRank_pos hs
    change ¬ S^0 * ⊤ ≤ S^s
    rw [pow_zero,one_mul]
    exact fun h => hproper (top_unique h)
  have hg (j : ℕ) (hj : j ≤ m) : j < wordCut S j s := by
    induction j with
    | zero => exact hpos
    | succ j ih => exact lt_of_le_of_lt (ih (by omega)) (hr j hj)
  refine ⟨m,(hg m le_rfl).trans_eq hmh,hmi,hmh,hr,?_⟩
  intro j hmj hjc
  have hms : wordCut S m (s+1) = h :=
    (minCutRank_eq_cols hs.1 hmono hmi (Nat.le_succ s) he).symm.trans hmh
  have hcs : wordCut S c s = h :=
    (wordCut_fan hs.1 hi hflat hks (by omega : i ≤ c) (by omega)).trans hh
  have hlo : h ≤ wordCut S j (s+1) :=
    hms.ge.trans (minCutRank_rows S hmono (s+1) hmj)
  have hhi : wordCut S j s ≤ h :=
    (minCutRank_rows S hmono s hjc).trans hcs.le
  have hmid : wordCut S j (s+1) ≤ wordCut S j s := minCutRank_cols S hmono j (Nat.le_succ s)
  exact ⟨le_antisymm hhi (hlo.trans hmid),le_antisymm (hmid.trans hhi) hlo⟩

/-- Replacing an initial segment by the triangular estimate gives the
same lower bound for every possible starting index m below h. -/
theorem repeated_cut_chain_finish {X : ℕ → ℕ} (_hi : i < k) (hks : k ≤ s)
    (hc : c = i+(s-k+1)) (hm : m < h) (hn : h < n) (hu : k+h ≤ i+1+u)
    (hus : u ≤ s) (ht : (m+1)*(m+2) ≤ 2*X m) (hp : n*(c-m)+X m ≤ X s) :
    n*(s-u+1) + h*(h+1)/2 ≤ X s := by
  let d := h-(m+1)
  have hd : m+1+d = h := by unfold d; omega
  have hlen : s-u+1+d ≤ c-m := by omega
  have he : h*(h+1) ≤ (m+1)*(m+2) + 2*n*d := by
    rw [← hd]
    nlinarith only [Nat.mul_le_mul_right d (show m+2+d ≤ n by omega)]
  have hl := Nat.mul_le_mul_left n hlen
  rw [Nat.mul_add] at hl
  rw [Nat.mul_assoc] at he
  omega

open Module

set_option maxHeartbeats 350000 in

/-- Summing the dimension estimates for successive least cuts over a
constant interval gives one extra dimension per transition after the first. -/
theorem repeated_cut_chain_sum (hs : (1 : Mat K n) ∈ S) (hn : 0 < n)
    (hmc : m < c) (hcs : c ≤ s)
    (ha : ∀ j, m ≤ j → j ≤ c → wordCut S j s = h ∧ wordCut S j (s+1) = h)
    (hstep : ∀ j, m ≤ j → j < c → ∀ U W V Z,
      LeastChain S (fun r => S^r) U W V Z j s s →
      n + finrank K (Z 0) ≤ finrank K ↥(V 1 ⊔ Z 0)) :
    n*(c-m)+wordDim S m+(c-m-1) ≤ wordDim S s := by
  classical
  choose V Z hcut using fun j : ℕ => exists_leastCut (S^j) (S^(s+1)) hs
  have chain (j : ℕ) (hj : m ≤ j) (hj' : j < c) :
      ∃ U W, LeastChain S (fun r => S^r) U W
        (fun t => V (j+t)) (fun t => Z (j+t)) j s s := by
    obtain ⟨U,W,hg⟩ := exists_greatestChain (X := fun r => S^r) hs
      (fun r => (pow_succ' S r).ge) (fun r => (pow_succ S r).ge)
      (by omega : j < s) ((ha j hj hj'.le).1.trans (ha (j+1) (by omega) hj').1.symm)
    refine ⟨U,W,hg,le_rfl,(ha j hj hj'.le).1.trans (ha j hj hj'.le).2.symm,?_⟩
    intro t
    rw [leastBase_word]
    exact hcut (j+t)
  have step (j : ℕ) (hj : m ≤ j) (hj' : j < c) :
      n + wordDim S j ≤ finrank K (V (j+1)) ∧
      n+1 + finrank K (V j) ≤ finrank K (V (j+1)) ∧ V (j+1) ≤ S^s := by
    obtain ⟨U,W,hb⟩ := chain j hj hj'
    have hs0 := hstep j hj hj' U W (fun t => V (j+t)) (fun t => Z (j+t)) hb
    have hg := hb.word_gain (by omega : 0 < s-s+1) hn hs0
    have hm := le_inf (hb.cover_V 0) (hb.cover_Z 0)
    have hdim := Submodule.finrank_mono hm
    have he := Submodule.finrank_sup_add_finrank_inf_eq (V (j+1)) (Z j)
    refine ⟨?_,hg,hb.le_X (by omega : 1 ≤ s-s+1)⟩
    change n + finrank K (Z j) ≤ finrank K ↥(V (j+1) ⊔ Z j) at hs0
    change wordDim S j ≤ finrank K ↥(V (j+1) ⊓ Z j) at hdim
    omega
  have bound (j : ℕ) (hj : m+1 ≤ j) (hj' : j ≤ c) :
      n*(j-m)+wordDim S m+(j-m-1) ≤ finrank K (V j) := by
    induction j, hj using Nat.le_induction with
    | base =>
      have hbase := (step m le_rfl hmc).1
      rw [show m+1-m = 1 by omega, Nat.mul_one]
      omega
    | succ j hj ih =>
      have hg := (step j (by omega) hj').2.1
      have := ih (by omega)
      rw [Nat.succ_sub (by omega : m ≤ j), Nat.mul_succ]
      omega
  have hin := (step (c-1) (by omega) (by omega)).2.2
  rw [Nat.sub_add_cancel (by omega : 1 ≤ c)] at hin
  exact (bound c hmc le_rfl).trans (Submodule.finrank_mono hin)

end SubspaceLength.Linear

/-!
# Dimension bounds on intervals of arbitrary target length
-/

namespace SubspaceLength.Linear

variable {X : ℕ → ℕ} {g u b M n s v a : ℕ}

/-- The final triangle from the last v increments after s. -/
private theorem iter_tail (hb : ∀ j, X j ≤ n^2)
    (hh : ∀ j, b ≤ j → X (j-1) + min u (M-j) ≤ X j)
    (hs : b ≤ s+1) (hv : M-s = v) (hu : v ≤ u) :
    2*X s+v*(v-1) ≤ 2*n^2 := by
  induction v generalizing s with
  | zero => simpa using Nat.mul_le_mul_left 2 (hb s)
  | succ v ih =>
    have hi := ih (s:=s+1) (by omega) (by omega) (by omega)
    have hj := hh (s+1) hs
    rw [Nat.add_sub_cancel,show min u (M-(s+1)) = v by omega] at hj
    rw [Nat.add_sub_cancel]
    have hm := Nat.mul_le_mul_left v (show v ≤ (v-1)+1 by omega)
    nlinarith only [hi,hj,hm]

/-- To the left of the final triangle add a rectangle of height u. -/
private theorem iter_after (hb : ∀ j, X j ≤ n^2)
    (hh : ∀ j, b ≤ j → X (j-1) + min u (M-j) ≤ X j)
    (hs : b ≤ s+1) (hu : s+u ≤ M) :
    2*X s + 2*(M-s)*u ≤ 2*n^2 + u*(u+1) := by
  have ht := iter_tail hb hh (s:=M-u) (by omega) (v:=u) (by omega) le_rfl
  have hr : X s+(M-u-s)*u ≤ X (M-u) := by
    by_cases h : s+1 ≤ M-u
    · have hw := interval_growth (X:=X) (a:=u) h (fun j hj hj' => by
        have h₁ := hh j (by omega)
        rwa [min_eq_left (by omega : u ≤ M-j)] at h₁)
      rwa [Nat.add_sub_cancel, show M-u-(s+1)+1 = M-u-s by omega] at hw
    · rw [show M-u = s by omega]
      simp
  have hm := Nat.mul_le_mul_left u (show u ≤ u-1+1 by omega)
  rw [show M-s = M-u-s+u by omega]
  nlinarith only [ht,hr,hm]

/-- Initially triangular growth, followed by a rectangle and a final triangle. -/
private theorem iter_area (hX : Narrow X g) (hb : ∀ j, X j ≤ n^2)
    (hh : ∀ j, b ≤ j → X (j-1) + min u (M-j) ≤ X j)
    (hpos : 0 < b) (hbg : b ≤ g) (hbu : b+u ≤ M) :
    b^2 + 2*(M-b)*u ≤ 2*n^2+u^2 := by
  have ha := iter_after hb hh (s:=b-1) (by omega) (by omega)
  have ht := hX.triangle hbg
  rw [show M-(b-1) = M-b+1 by omega] at ha
  nlinarith only [ha, ht, Nat.zero_le b, Nat.zero_le u]

/-- Pick the smallest eligible jump. The last estimates apply at all
possible choices of the repeated column and continuation lengths. -/
theorem iter_profile_cap (ha : 0 < a) (haM : 2*a ≤ M)
    (ha' : n^2 < a*(M-a)) (hX : Narrow X g) (hb : ∀ j, X j ≤ n^2) :
    ∃ u k : ℕ, X k = X (k-1) + u ∧ u ≤ k ∧ k+u < M ∧ g ≤ k ∧ u ≤ g ∧ u < a ∧
      g^2+2*(M-g)*u ≤ 2*n^2+u^2 ∧
      (∀ s : ℕ, k ≤ s → M-s ≤ u →
        2*X s+(M-s)*(M-s-1) ≤ 2*n^2) ∧
      (∀ l t : ℕ, u ≤ l → l < g → l+t ≤ M-u →
        2*(X (l+t)-X l)+l^2+2*u*(M-l) ≤ 2*n^2+2*u*t+u^2) := by
  classical
  let P (u : ℕ) := ∃ k : ℕ, 0 < k ∧ X k = X (k-1)+u ∧ u ≤ k ∧ k+u < M
  have grow (v : ℕ) (hv : v ≤ a) (hmin : ∀ r < v, ¬ P r) :
      v ≤ g ∧ ∀ j, 0 < j → v ≤ j → X (j-1)+min v (M-j) ≤ X j := by
    constructor
    · by_contra! he
      have := hX.mono (Nat.sub_le g 1)
      have := hX.stop
      exact hmin (X g-X (g-1)) (by omega) ⟨g,hX.pos,by omega,by omega,by omega⟩
    · intro j hj hj'
      have := hX.mono (Nat.sub_le j 1)
      by_contra! he
      exact hmin (X j-X (j-1)) (by omega) ⟨j,hj,by omega,by omega,by omega⟩
  have hex : ∃ u, P u ∧ u < a := by
    by_contra! he
    obtain ⟨hag,hw⟩ := grow a le_rfl (fun r hr hp => hr.not_ge (he _ hp))
    have h := iter_area hX hb
      (fun j hj => hw j (by omega) hj) (by omega) hag (by omega)
    nlinarith only [h,ha']
  let u := Nat.find hex
  obtain ⟨⟨k,hk,hjump,huk,hk'⟩,hcap⟩ := show P u ∧ u < a from Nat.find_spec hex
  have hgk : g ≤ k := by
    by_contra! hk''
    have := hX.before k hk hk''
    omega
  obtain ⟨hug,hw⟩ := grow u hcap.le
    (fun r hr hp => Nat.find_min hex hr ⟨hp,hr.trans hcap⟩)
  have hh (j : ℕ) (hj : g ≤ j) : X (j-1)+min u (M-j) ≤ X j :=
    hw j (hX.pos.trans_le hj) (hug.trans hj)
  refine ⟨u,k,hjump,huk,hk',hgk,hug,hcap,
    iter_area hX hb hh hX.pos le_rfl (by omega),?_,?_⟩
  · intro s hs hv
    exact iter_tail hb hh (by omega) rfl hv
  · intro l t hul hlg ht
    have ha := iter_after hb (b:=l+1) (M:=M) (u:=u)
      (fun j hj => hw j (by omega) (by omega)) (s:=l+t) (by omega) (by omega)
    have hl := hX.triangle (show l+1 ≤ g from hlg)
    rw [Nat.add_sub_cancel] at hl
    have he : X (l+t)-X l+X l = X (l+t) :=
      Nat.sub_add_cancel (hX.mono (Nat.le_add_right l t))
    rw [show M-l = M-(l+t)+t by omega]
    nlinarith only [ha,hl,he,hul,Nat.zero_le l]

/-- When the target is at least 2.1n the minimum eligible increment
is strictly below 0.74n. Rounding the auxiliary height upward retains
this strict conclusion for every positive integer n. -/
theorem iter_profile (hn : 0 < n) (hM : 21*n ≤ 10*M) (hX : Narrow X g)
    (hb : ∀ j, X j ≤ n^2) :
    ∃ u k : ℕ, X k = X (k-1) + u ∧ u ≤ k ∧ k+u < M ∧ g ≤ k ∧ u ≤ g ∧ 100*u < 74*n ∧
      g^2+2*(M-g)*u ≤ 2*n^2+u^2 ∧
      (∀ s : ℕ, k ≤ s → M-s ≤ u → 2*X s+(M-s)*(M-s-1) ≤ 2*n^2) ∧
      (∀ l t : ℕ, u ≤ l → l < g → l+t ≤ M-u →
        2*(X (l+t)-X l)+l^2+2*u*(M-l) ≤ 2*n^2+2*u*t+u^2) := by
  let a := (74*n+99)/100
  have ha : 0 < a := by unfold a; omega
  have han : a ≤ n := by unfold a; omega
  have ha' : n^2 < a*(M-a) := by
    have h₁ : (0 : ℤ) ≤ (100*(a:ℤ)-74*n)*(100*((M-a:ℕ):ℤ)-74*n) :=
      mul_nonneg (by unfold a; omega) (by omega)
    have h₂ := Nat.mul_le_mul_left n (by omega : 21*n ≤ 10*(M-a)+10*a)
    nlinarith only [h₁,h₂,Nat.mul_pos hn hn]
  obtain ⟨u,k,hj,hk,he,hg,hu,hc,hs⟩ :=
    iter_profile_cap ha (by omega : 2*a ≤ M) ha' hX hb
  exact ⟨u,k,hj,hk,he,hg,hu,by unfold a at hc; omega,hs⟩

end SubspaceLength.Linear

namespace SubspaceLength.Linear
open scoped Pointwise

variable {K : Type*} [Field K] {n ℓ M g u k i s h c m l e p b : ℕ}
  {S : Submodule K (Mat K n)}

structure IterData (S : Submodule K (Mat K n)) (ℓ M g u k i s h c m l e : ℕ) : Prop where
  pos : 0 < n
  threshold : 21*n ≤ 10*M
  len : HasLength S ℓ
  long : M < ℓ
  narrow : Narrow (wordDim S) g
  jump : wordDim S k = wordDim S (k-1) + u
  cap : 100*u < 74*n
  ug : u ≤ g
  gk : g ≤ k
  early : k+u < M
  ik : i < k
  ks : k ≤ s
  sl : s+1 < ℓ
  late : M ≤ s+h
  row : wordCut S i k = wordCut S (i+1) k
  col : wordCut S i s = wordCut S i (s+1)
  cost : wordCut S i s = h
  mi : m ≤ i
  mh : m < h
  hu : h ≤ u
  width : k+h ≤ i+1+u
  start : wordCut S m s = h
  strict : ∀ j < m, wordCut S j s < wordCut S (j+1) s
  tail : ∀ j, min h (ℓ-j) ≤ wordCut S m j
  c_eq : c = i+(s-k+1)
  cover : M ≤ c+u
  l_eq : l+u+h = M
  e_eq : e+m+1 = h
  area : g^2+2*(M-g)*u ≤ 2*n^2+u^2
  after : 2*wordDim S s+(M-s)*(M-s-1) ≤ 2*n^2
  interval_bound : ∀ t : ℕ, u ≤ l → l < g → l+t ≤ M-u →
    2*(wordDim S (l+t)-wordDim S l)+l^2+2*u*(M-l) ≤
      2*n^2+2*u*t+u^2

/-- Bound for a continuation in terms of the interval dimension and its final increment. -/
def IterCost (S : Submodule K (Mat K n)) (l h p t : ℕ) : Prop :=
  h*p + t*(l+1) ≤ wordDim S (l+p) - wordDim S l +
    t*(wordDim S (l+p) - wordDim S (l+p-1))

/-- Discarding the square (g-u)² gives the elementary cap u(M-u) ≤ n². -/
theorem IterData.cap_area (d : IterData S ℓ M g u k i s h c m l e) :
    u*M ≤ n^2 + u^2 := by
  have hg := d.gk
  have he := d.early
  have ha : (g:ℤ)^2+2*((M:ℤ)-g)*u ≤ 2*(n:ℤ)^2+(u:ℤ)^2 := by
    rw [← Nat.cast_sub (by omega : g ≤ M)]
    exact_mod_cast d.area
  have h : (u:ℤ)*M ≤ (n:ℤ)^2+(u:ℤ)^2 := by
    nlinarith only [ha,sq_nonneg ((g:ℤ)-u)]
  exact_mod_cast h

/-- The condition is equivalent to M ≥ 3n/√2. -/
theorem IterData.three_le_of_sq (d : IterData S ℓ M g u k i s h c m l e)
    (hM : 9*n^2 ≤ 2*M^2) : 3*u ≤ M := by
  have hk := d.early
  have hu := d.ug.trans d.gk
  by_contra! hf
  have hp : 0 < (3*(u:ℤ)-M)*(2*M-3*u) := mul_pos (by omega) (by omega)
  have hh : 9*(n:ℤ)^2 ≤ 2*(M:ℤ)^2 := by exact_mod_cast hM
  have ha : (u:ℤ)*M ≤ (n:ℤ)^2+(u:ℤ)^2 := by exact_mod_cast d.cap_area
  nlinarith only [hp,ha,hh]

end SubspaceLength.Linear

/-!
# A last equality for an arbitrary target length

The column k comes from the minimum small jump before its complement.
The final equal pair of columns at a repeated row supplies an initial
constant rectangle and a lower bound on every later cut. The construction
uses only finite-dimensional word spaces over the original field.
-/

namespace SubspaceLength.Linear
open Module
open scoped Pointwise

variable {K : Type*} [Field K] {n ℓ M g u k i s h c m l e : ℕ}
  {S : Submodule K (Mat K n)}

/-- The column after the last repetition begins a strictly decreasing run. -/
private theorem iter_last_repeat {f : ℕ → ℕ} (ha : Antitone f)
    (hp : ∀ j < ℓ, 0 < f j) (hk : k+f k < ℓ) :
    ∃ s, k ≤ s ∧ s+1 < ℓ ∧ f s = f (s+1) ∧ ∀ j, s < j → ℓ-j ≤ f j := by
  let P (s : ℕ) := k ≤ s ∧ s+1 < ℓ ∧ f s = f (s+1)
  have run (j : ℕ) (hj : k ≤ j) (ht : ∀ r, j ≤ r → ¬ P r) : ℓ-j ≤ f j := by
    by_cases hjl : j < ℓ
    · have aux (r : ℕ) (hr : j ≤ r) (hr' : r < ℓ) : r+f r ≤ j+f j := by
        induction r, hr using Nat.le_induction with
        | base => exact le_rfl
        | succ r hr ih =>
          have := ha (Nat.le_succ r)
          have := ih (by omega)
          have hh : f r ≠ f r.succ := fun he => ht r hr ⟨hj.trans hr,hr',he⟩
          have haux : f (r+1) < f r := lt_of_le_of_ne (ha (Nat.le_succ r)) hh.symm
          omega
      have := aux (ℓ-1) (by omega) (by omega)
      have := hp (ℓ-1) (by omega)
      omega
    · omega
  have hex : ∃ s, P s := by
    by_contra! h
    have := run k le_rfl (fun s _ => h s)
    omega
  obtain ⟨s,hs⟩ := hex
  let t := Nat.findGreatest P ℓ
  have ht : P t := Nat.findGreatest_spec (show s ≤ ℓ by have := hs.2.1; omega) hs
  refine ⟨t,ht.1,ht.2.1,ht.2.2,?_⟩
  intro j hj
  apply run j (ht.1.trans hj.le)
  intro r hr he
  have := he.2.1
  exact Nat.findGreatest_is_greatest (show t < r from hj.trans_le hr) (by omega) he

private theorem iter_cut_pos (hs : HasLength S ℓ) (i : ℕ) (j : ℕ) (hj : j < ℓ) :
    0 < wordCut S i j := by
  have hm : Monotone (fun k : ℕ => S^k) := fun _ _ h => word_mono hs.1 h
  refine lt_of_lt_of_le ?_ (minCutRank_rows S hm j (Nat.zero_le i))
  apply minCutRank_pos ⟨hs.1,ℓ,hs.2.1⟩
  rw [pow_zero, one_mul]
  exact fun h => hs.2.2 j hj (top_unique h)

/-- Extract the two repeated entries, the first attainment m, and the
lower bound needed for the rank of each interval. -/
theorem iter_from_profile (hn : 0 < n) (hM : 21*n ≤ 10*M) (hs : HasLength S ℓ)
    (hl : M < ℓ) (hg : Narrow (wordDim S) g)
    (hj : wordDim S k = wordDim S (k-1) + u) (huk : u ≤ k) (he : k+u < M)
    (hgk : g ≤ k) (hug : u ≤ g) (hcap : 100*u < 74*n)
    (ha : g^2+2*(M-g)*u ≤ 2*n^2+u^2)
    (htail : ∀ s : ℕ, k ≤ s → M-s ≤ u →
      2*wordDim S s+(M-s)*(M-s-1) ≤ 2*n^2)
    (hinterval : ∀ l t : ℕ, u ≤ l → l < g → l+t ≤ M-u →
      2*(wordDim S (l+t)-wordDim S l)+l^2+2*u*(M-l) ≤
        2*n^2+2*u*t+u^2) :
    ∃ i s h c m l e, IterData S ℓ M g u k i s h c m l e := by
  have hm : Monotone (fun k : ℕ => S^k) := fun _ _ h => word_mono hs.1 h
  have hgend : Generates S := ⟨hs.1,ℓ,hs.2.1⟩
  have hkk : wordCut S k k ≤ u := by
    have hd : wordDim S (k-1) + wordCut S k k ≤ wordDim S k :=
      minCutRank_diag hm (fun j => (pow_succ S j).ge) (hg.pos.trans_le hgk)
    omega
  have hkl : k < ℓ := by omega
  obtain ⟨i,hik,hrow,hwidth⟩ := last_flat (d := fun i => wordCut S i k)
    (iter_cut_pos hs 0 k hkl) (minCutRank_rows S hm k) hkk huk
  have hik' : wordCut S i k ≤ u :=
    (minCutRank_rows S hm k hik.le).trans hkk
  have hanti : Antitone (wordCut S i) := minCutRank_cols S hm i
  obtain ⟨s,hks,hsl,hcol,hrun⟩ := iter_last_repeat hanti (iter_cut_pos hs i) (k:=k) (by omega)
  let h := wordCut S i s
  have hsmall : h ≤ wordCut S i k := hanti hks
  have hhu : h ≤ u := hsmall.trans hik'
  have hlate : M ≤ s+h := by
    have := hrun (s+1) (Nat.lt_succ_self _)
    unfold h
    omega
  let c := i+(s-k+1)
  obtain ⟨m,hmh,hmi,hstart,hstrict,_⟩ :=
    repeated_cut_chain_index (h:=h) (c:=c) hgend hik hks hrow hcol rfl rfl
      (hs.2.2 s (by omega))
  have htail' (j : ℕ) : min h (ℓ-j) ≤ wordCut S m j := by
    rcases le_or_gt j s with hj | hj
    · exact (min_le_left _ _).trans (hstart.ge.trans (minCutRank_cols S hm m hj))
    have ht : wordCut S m j = wordCut S i j := minCutRank_eq_rows hs.1 hm hmi hj.le hstart
    rw [ht]
    exact (min_le_right _ _).trans (hrun j hj)
  let l := M-u-h
  let e := h-m-1
  refine ⟨i,s,h,c,m,l,e,hn,hM,hs,hl,hg,hj,hcap,hug,hgk,he,hik,hks,hsl,hlate,
    hrow,hcol,rfl,hmi,hmh,hhu,?_,hstart,hstrict,htail',rfl,?_,?_,?_,ha,
    htail s hks (by omega),hinterval l⟩
  · omega
  · unfold c
    omega
  · unfold l
    omega
  · unfold e
    omega

/-- Every sufficiently long generating space admits the data used by
the three suffix inequalities. No assumption on the field is needed. -/
theorem iter_data (hn : 0 < n) (hM : 21*n ≤ 10*M) (hs : HasLength S ℓ)
    (hl : M < ℓ) :
    ∃ g u k i s h c m l e, IterData S ℓ M g u k i s h c m l e := by
  obtain ⟨g,hg⟩ := word_narrow hn hs.1
  have hb (j : ℕ) : wordDim S j ≤ n^2 := by
    simpa only [wordDim, Mat, finrank_matrix, Fintype.card_fin, finrank_self, mul_one, sq]
      using Submodule.finrank_le (S^j)
  obtain ⟨u,k,hj,huk,he,hgk,hug,hcap,ha,htail,hinterval⟩ :=
    iter_profile hn hM hg hb
  exact ⟨g,u,k,iter_from_profile hn hM hs hl hg hj huk he hgk hug hcap ha htail hinterval⟩

end SubspaceLength.Linear
