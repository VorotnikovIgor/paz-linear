module

public import Mathlib.Data.List.Shortlex
public import Mathlib.RingTheory.PowerBasis
public import MatrixLength.Linear.Words

@[expose] public section

namespace SubspaceLength.Linear.Normal

open Module
open scoped Pointwise

variable {K Ω ι : Type*} [Field K] [Field Ω] {n d j : ℕ}
  {A : ι → Mat K n} {B : ι → Mat Ω d}
  {u w v : List ι}

def eval (A : ι → Mat K n) (w : List ι) : Mat K n := (w.map A).prod

def letters (A : ι → Mat K n) : Submodule K (Mat K n) :=
  Submodule.span K (insert 1 (Set.range A))

theorem eval_append (A : ι → Mat K n) (u w : List ι) :
    eval A (u ++ w) = eval A u * eval A w := by
  rw [eval, List.map_append, List.prod_append]
  rfl

theorem eval_repeat (A : ι → Mat K n) (w : List ι) (d : ℕ) :
    eval A (List.replicate d w).flatten = eval A w ^ d := by
  induction d with
  | zero => simp [eval]
  | succ d ih => rw [List.replicate_succ, List.flatten_cons, eval_append, ih, pow_succ']

theorem repeat_length (w : List ι) (d : ℕ) :
    (List.replicate d w).flatten.length = d * w.length := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [List.replicate_succ, List.flatten_cons, List.length_append, ih, Nat.succ_mul, Nat.add_comm]

/-- Relations of degree at most j with coefficients in the base field
    are identities after evaluation on B over the extension field. -/
def Transfers [Algebra K Ω] (A : ι → Mat K n) (B : ι → Mat Ω d) (j : ℕ) : Prop :=
  ∀ f : List ι →₀ K, (∀ w ∈ f.support, w.length ≤ j) →
    Finsupp.linearCombination K (eval A) f = 0 → Finsupp.linearCombination K (eval B) f = 0

variable [LinearOrder ι]

def Earlier (u w : List ι) : Prop := List.Shortlex (· < ·) u w

def IsNormal (A : ι → Mat K n) (w : List ι) : Prop :=
  eval A w ∉ Submodule.span K (eval A '' {u | Earlier u w})

theorem Earlier.length_le (h : Earlier u w) : u.length ≤ w.length := by
  rcases List.shortlex_def.mp h with h | ⟨h,_⟩
  · exact h.le
  · exact h.le

private theorem lex_suffix (h : List.Lex (· < ·) u w) (he : u.length = w.length) (v : List ι) :
    List.Lex (· < ·) (u ++ v) (w ++ v) := by
  induction h with
  | nil => simp at he
  | rel h => exact .rel h
  | cons _ ih => exact .cons (ih (Nat.succ.inj he))

theorem Earlier.suffix (h : Earlier u w) (v : List ι) : Earlier (u ++ v) (w ++ v) := by
  rcases List.shortlex_def.mp h with h | ⟨he, hl⟩
  · exact List.Shortlex.of_length_lt (by simp only [List.length_append]; omega)
  · exact List.Shortlex.of_lex (by simp only [List.length_append, he]) (lex_suffix hl he v)

/-- A contiguous factor of a normal word is normal. -/
theorem IsNormal.factor (h : IsNormal A (u ++ w ++ v)) : IsNormal A w := by
  intro hw
  apply h
  let F := (LinearMap.mulRight K (eval A v)).comp (LinearMap.mulLeft K (eval A u))
  rw [eval_append, eval_append]
  have hle : Submodule.span K (eval A '' {x | Earlier x w}) ≤
      (Submodule.span K (eval A '' {x | Earlier x (u ++ w ++ v)})).comap F := by
    apply Submodule.span_le.mpr
    rintro _ ⟨x, hx, rfl⟩
    apply Submodule.subset_span
    have hp : Earlier (u ++ x) (u ++ w) := List.Shortlex.append_left hx u
    exact ⟨u ++ x ++ v, hp.suffix v, by rw [eval_append, eval_append]; rfl⟩
  exact hle hw

/-- No nonempty block occurs n times consecutively in a normal word. -/
theorem not_normal_repeat (A : ι → Mat K n) (h : w ≠ []) :
    ¬ IsNormal A (List.replicate n w).flatten := by
  intro hn
  apply hn
  rw [eval_repeat]
  have hd : (minpoly K (eval A w)).natDegree ≤ n := by
    simpa using Polynomial.natDegree_le_of_dvd
      (minpoly.dvd K (eval A w) (eval A w).aeval_self_charpoly) (eval A w).charpoly_monic.ne_zero
  have hv := (IsIntegral.of_finite K (eval A w)).mem_span_pow
    (y := eval A w ^ n) ⟨Polynomial.X ^ n, by simp⟩
  refine Submodule.span_mono ?_ hv
  rintro _ ⟨i, rfl⟩
  refine ⟨(List.replicate i.val w).flatten, ?_, eval_repeat A w i.val⟩
  apply List.Shortlex.of_length_lt
  rw [repeat_length, repeat_length]
  exact Nat.mul_lt_mul_of_pos_right (i.isLt.trans_le hd) (List.length_pos_of_ne_nil h)

/-- The implication on relations involves coefficients in K only.
    It is enough even when the new normality test uses all scalars in Ω. -/
theorem Transfers.normal [Algebra K Ω] (h : Transfers A B j)
    (hw : w.length ≤ j) (hn : IsNormal B w) : IsNormal A w := by
  intro hm
  obtain ⟨f, hf, he⟩ := (Finsupp.mem_span_image_iff_linearCombination K).mp hm
  have hp (x : List ι) (hx : x ∈ f.support) : Earlier x w :=
    (Finsupp.mem_supported K f).mp hf hx
  have hlen (x : List ι) (hx : x ∈ (f - Finsupp.single w 1).support) : x.length ≤ j := by
    rcases Finset.mem_union.mp (Finsupp.support_sub hx) with hx | hx
    · exact (hp x hx).length_le.trans hw
    · rw [Finsupp.support_single _ one_ne_zero, Finset.mem_singleton] at hx
      exact hx.symm ▸ hw
  have ht := h _ hlen (by rw [map_sub, Finsupp.linearCombination_single, one_smul, he, sub_self])
  rw [map_sub, Finsupp.linearCombination_single, one_smul, sub_eq_zero] at ht
  apply hn
  rw [← ht, Finsupp.linearCombination_apply, Finsupp.sum]
  apply Submodule.sum_mem
  intro x hx
  rw [← IsScalarTower.algebraMap_smul Ω]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨x, hp x hx, rfl⟩)

/-- In any nonzero finite relation the largest word with a nonzero
    coefficient would be a combination of its predecessors. -/
theorem independent (A : ι → Mat K n) :
    LinearIndependent K (fun w : {w // IsNormal A w} => eval A w.val) := by
  classical
  apply linearIndependent_iff'.mpr
  intro s c he i hi
  by_contra hci
  let t := s.filter fun w => c w ≠ 0
  let key := fun w : {w // IsNormal A w} => toLex (w.val.length, w.val)
  obtain ⟨w, hw, hmax⟩ := t.exists_max_image key ⟨i, Finset.mem_filter.mpr ⟨hi, hci⟩⟩
  obtain ⟨hws, hwc⟩ := Finset.mem_filter.mp hw
  let V := Submodule.span K (eval A '' {x | Earlier x w.val})
  have hm : ∑ x ∈ s.erase w, c x • eval A x.val ∈ V := by
    apply Submodule.sum_mem
    intro x hx
    obtain ⟨hxw, hxs⟩ := Finset.mem_erase.mp hx
    by_cases hc : c x = 0
    · rw [hc, zero_smul]
      exact V.zero_mem
    have hlt : key x < key w := by
      apply lt_of_le_of_ne (hmax x (Finset.mem_filter.mpr ⟨hxs, hc⟩))
      intro hk
      exact hxw (Subtype.ext (congrArg (fun p => (ofLex p).2) hk))
    have hx' : Earlier x.val w.val := hlt
    exact V.smul_mem _ (Submodule.subset_span ⟨x.val, hx', rfl⟩)
  rw [← Finset.add_sum_erase _ _ hws] at he
  apply w.property
  apply (V.smul_mem_iff hwc).mp
  rw [eq_neg_of_add_eq_zero_left he]
  exact V.neg_mem hm

/-- The set of all normal words is finite by independence, even before
    a word length bound has been proved. -/
noncomputable def words (A : ι → Mat K n) : Finset (List ι) := by
  letI : Finite {w // IsNormal A w} := (independent A).finite
  exact (Set.toFinite {w | IsNormal A w}).toFinset

@[simp] theorem mem_words : w ∈ words A ↔ IsNormal A w := Set.Finite.mem_toFinset _

theorem finrank_normal_span (s : Finset (List ι)) (hs : s ⊆ words A) :
    finrank K ↥(Submodule.span K (eval A '' (s : Set (List ι)))) = s.card := by
  let f := fun w : s => (⟨w.val, mem_words.mp (hs w.property)⟩ : {w // IsNormal A w})
  have hi : Function.Injective f :=
    fun _ _ he => Subtype.ext (congrArg (fun x : {w // IsNormal A w} => x.val) he)
  have hl : LinearIndependent K (fun w : s => eval A w.val) := (independent A).comp f hi
  rw [Set.image_eq_range]
  exact (finrank_span_eq_card hl).trans (Fintype.card_coe _)

end SubspaceLength.Linear.Normal

/-!
A small set of length-g factors has some
prefix length h < g at which each prefix has unique right extension.
This works even if factors at the ends of long words are exceptional,
since we only extend while a complete window is still available.
-/

namespace SubspaceLength.Linear.Period
open Finset

variable {ι : Type*} {g h d : ℕ} {N : Finset (List ι)}

/-- Every contiguous subword of a word in the language is also in it. -/
def Factors (N : Finset (List ι)) : Prop :=
  ∀ u w v : List ι, u ++ w ++ v ∈ N → w ∈ N

theorem Factors.window (hf : Factors N) {w : List ι} (hw : w ∈ N) (i m : ℕ) :
    (w.drop i).take m ∈ N := by
  apply hf (w.take i) _ ((w.drop i).drop m)
  rwa [List.append_assoc, List.take_append_drop, List.take_append_drop]

theorem Factors.drop (hf : Factors N) {w : List ι} (hw : w ∈ N) (i : ℕ) :
    w.drop i ∈ N := by
  apply hf (w.take i) _ []
  rwa [List.append_nil, List.take_append_drop]

/-- A prefix determines at least one more letter, uniformly for the
entire set of windows. No hypothesis is needed when the set is empty. -/
theorem unique_extension (W : Finset (List ι)) (hg : 0 < g) (hc : W.card ≤ g) :
    ∃ h < g, ∀ u ∈ W, ∀ v ∈ W, u.take h = v.take h → u.take (h+1) = v.take (h+1) := by
  classical
  by_cases hw : W.Nonempty
  · let P (i : ℕ) := W.image (List.take i)
    have him (i : ℕ) : (P (i+1)).image (List.take i) = P i := by
      unfold P
      rw [image_image]
      congr 1
      funext w
      exact List.take_take.trans (by rw [min_eq_left (Nat.le_succ i)])
    have hex : ∃ i < g, (P i).card = (P (i+1)).card := by
      by_contra! hne
      have hl (i : ℕ) (hi : i ≤ g) : i < (P i).card := by
        induction i with
        | zero => exact card_pos.mpr (hw.image _)
        | succ i ih =>
          have hi' := ih (by omega)
          have hu : (P i).card ≤ (P (i+1)).card := by
            rw [← him i]
            exact card_image_le
          have := hne i hi
          omega
      have := hl g le_rfl
      have hm : (P g).card ≤ W.card := card_image_le
      omega
    obtain ⟨i,hi,he⟩ := hex
    have hinj := card_image_iff.mp
      (show ((P (i+1)).image (List.take i)).card = (P (i+1)).card by rw [him, he])
    refine ⟨i,hi,?_⟩
    intro u hu v hv huv
    apply hinj (mem_image_of_mem _ hu) (mem_image_of_mem _ hv)
    simpa only [List.take_take, min_eq_left (Nat.le_succ i)] using huv
  · refine ⟨0,hg,?_⟩
    intro u hu
    exact (hw ⟨u, hu⟩).elim

/-- Local continuation inside the language, away from the terminal edge. -/
def Extends (N : Finset (List ι)) (g h : ℕ) : Prop :=
  ∀ u ∈ N, ∀ v ∈ N, g ≤ u.length → g ≤ v.length →
    u.take h = v.take h → u.take (h+1) = v.take (h+1)

theorem Factors.extends (hf : Factors N) (hg : 0 < g)
    (hc : (N.filter (fun w => w.length = g)).card ≤ g) :
    ∃ h < g, Extends N g h := by
  obtain ⟨h,hh,hu⟩ := unique_extension _ hg hc
  have ht (u : List ι) (hm : u ∈ N) (hl : g ≤ u.length) :
      u.take g ∈ N.filter (fun w => w.length = g) :=
    mem_filter.mpr ⟨by simpa using hf.window hm 0 g, by simp [min_eq_left hl]⟩
  refine ⟨h,hh,?_⟩
  intro u h₁ v h₂ h₃ h₄ h₅
  have he := hu _ (ht u h₁ h₃) _ (ht v h₂ h₄)
  simpa only [List.take_take, min_eq_left hh.le, min_eq_left (Nat.succ_le_of_lt hh)] using he
    (by simpa only [List.take_take, min_eq_left hh.le] using h₅)

theorem take_shorter {u v : List ι} {m n : ℕ} (hle : m ≤ n)
    (he : u.take n = v.take n) : u.take m = v.take m := by
  simpa only [List.take_take, min_eq_left hle] using congrArg (List.take m) he

/-- The common prefix propagates until fewer than g letters remain. -/
theorem agree (hf : Factors N) (he : Extends N g h) {u v : List ι}
    (hu : u ∈ N) (hv : v ∈ N) (hp : u.take h = v.take h) (m : ℕ)
    (hmu : m+g ≤ u.length) (hmv : m+g ≤ v.length) :
    u.take m = v.take m := by
  have hall : u.take (m+h) = v.take (m+h) := by
    induction m with
    | zero => simpa only [Nat.zero_add] using hp
    | succ m ih =>
      have hprev := ih (by omega) (by omega)
      have hmid := he _ (hf.drop hu m) _ (hf.drop hv m)
        (by rw [List.length_drop]; omega) (by rw [List.length_drop]; omega)
        (by rw [List.take_drop, List.take_drop, hprev])
      rw [show m+1+h = m+(h+1) by omega, List.take_add (l:=u), List.take_add (l:=v),
        take_shorter (Nat.le_add_right _ _) hprev, hmid]
  exact take_shorter (Nat.le_add_right _ _) hall

/-- A shift of period p supplies a prefix of d consecutive copies of
the length-p block. -/
theorem repeat_prefix {u : List ι} {p : ℕ}
    (hp : u.take (d*p) = (u.drop p).take (d*p)) :
    u.take (d*p) = (List.replicate d (u.take p)).flatten := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [Nat.succ_mul] at hp ⊢
    have hprev := take_shorter (Nat.le_add_right (d*p) p) hp
    rw [Nat.add_comm _ p, List.take_add, ← hprev, ih hprev,
      List.replicate_succ, List.flatten_cons]

/-- Two equal length-g windows begin within the first g+1 positions. -/
theorem doubled_window (hf : Factors N)
    (hc : (N.filter (fun w => w.length = g)).card ≤ g)
    {w : List ι} (hw : w ∈ N) (hl : g+g ≤ w.length) :
    ∃ i j, i < j ∧ j ≤ g ∧ (w.drop i).take g = (w.drop j).take g := by
  let W := N.filter (fun u => u.length = g)
  let f (i : ℕ) := (w.drop i).take g
  have hcard : W.card < (range (g+1)).card := by rw [card_range]; exact Nat.lt_succ_of_le hc
  have hm : Set.MapsTo f (range (g+1)) W := by
    intro i hi
    have := mem_range.mp hi
    exact mem_filter.mpr ⟨hf.window hw i g, by rw [List.length_take, List.length_drop]; omega⟩
  obtain ⟨x,hx,y,hy,hne,he⟩ := exists_ne_map_eq_of_card_lt_of_maps_to hcard hm
  have hx' := mem_range.mp hx
  have hy' := mem_range.mp hy
  rcases lt_or_gt_of_ne hne with h | h
  · exact ⟨x,y,h,by omega,he⟩
  · exact ⟨y,x,h,by omega,he.symm⟩

/-- With no d-fold power of a nonempty word, all lengths are O(d)
for fixed g, including the two terminal pieces. -/
theorem length_bound (hf : Factors N) (hg : 0 < g)
    (hc : (N.filter (fun w => w.length = g)).card ≤ g)
    (hn : ∀ w ∈ N, w ≠ [] → (List.replicate d w).flatten ∉ N)
    {w : List ι} (hw : w ∈ N) : w.length < (d+2)*g := by
  by_contra! hlong
  rw [Nat.add_mul, two_mul] at hlong
  obtain ⟨h,hh,he⟩ := hf.extends hg hc
  obtain ⟨i,j,hij,hj,hwin⟩ := doubled_window hf hc hw (by omega)
  let p := j-i
  have hp : 0 < p := by unfold p; omega
  have hpg : p ≤ g := by unfold p; omega
  have hmul := Nat.mul_le_mul_left d hpg
  have hper := agree hf he (hf.drop hw i) (hf.drop hw j)
    (take_shorter hh.le hwin) (d*p)
    (by rw [List.length_drop]; omega) (by rw [List.length_drop]; omega)
  have hshift : (w.drop i).drop p = w.drop j := by
    rw [List.drop_drop, show i+p = j by unfold p; omega]
  rw [← hshift] at hper
  have hne : (w.drop i).take p ≠ [] := by
    intro heq
    have hlen := congrArg List.length heq
    rw [List.length_take, List.length_drop, List.length_nil] at hlen
    omega
  apply hn _ (hf.window hw i p) hne
  rw [← repeat_prefix hper]
  exact hf.window hw i (d*p)

/-- For fixed g, the length and two short ends determine a word. -/
def code (g : ℕ) (w : List ι) : ℕ × List ι × List ι :=
  (w.length, w.take g, w.drop (w.length-g))

theorem code_injective (hf : Factors N) (hg : 0 < g)
    (hc : (N.filter (fun w => w.length = g)).card ≤ g) :
    Set.InjOn (code (ι := ι) g) N := by
  obtain ⟨h,hh,he⟩ := hf.extends hg hc
  intro u hu v hv huv
  simp only [code, Prod.mk.injEq] at huv
  obtain ⟨hl,hlft,hrgt⟩ := huv
  by_cases hs : u.length ≤ g
  · rwa [List.take_of_length_le hs,
      List.take_of_length_le (by omega : v.length ≤ g)] at hlft
  have hp := agree hf he hu hv (take_shorter hh.le hlft) (u.length-g)
    (by omega) (by omega)
  rw [← hl] at hrgt
  calc
    u = u.take (u.length-g) ++ u.drop (u.length-g) := List.take_append_drop _ _ |>.symm
    _ = v.take (u.length-g) ++ v.drop (u.length-g) := by rw [hp, hrgt]
    _ = v := List.take_append_drop _ _

/-- A finite alphabet admits a finite list of possible short end pieces. -/
theorem short_words (ι : Type*) [Fintype ι] (g : ℕ) :
    ∃ W : Finset (List ι), ∀ w : List ι, w.length ≤ g → w ∈ W := by
  classical
  induction g with
  | zero =>
    refine ⟨{[]},?_⟩
    intro w hw
    cases w <;> simp_all
  | succ g ih =>
    obtain ⟨W,hW⟩ := ih
    refine ⟨insert [] (((univ : Finset ι) ×ˢ W).image (fun p => p.1 :: p.2)),?_⟩
    intro w hw
    cases w with
    | nil => exact mem_insert_self _ _
    | cons x xs =>
      rw [List.length_cons] at hw
      exact mem_insert_of_mem (mem_image.mpr ⟨(x,xs),
        mem_product.mpr ⟨mem_univ _,hW xs (by omega)⟩,rfl⟩)

theorem card_bound (hf : Factors N) (hg : 0 < g)
    (hc : (N.filter (fun w => w.length = g)).card ≤ g)
    (hn : ∀ w ∈ N, w ≠ [] → (List.replicate d w).flatten ∉ N)
    {W : Finset (List ι)} (hW : ∀ w : List ι, w.length ≤ g → w ∈ W) :
    N.card ≤ (d+2)*(g*(W.card*W.card)) := by
  let C := range ((d+2)*g) ×ˢ (W ×ˢ W)
  have hm : Set.MapsTo (code (ι := ι) g) N C := by
    intro w hw
    exact mem_product.mpr ⟨mem_range.mpr (length_bound hf hg hc hn hw),
      mem_product.mpr ⟨hW (w.take g) (by rw [List.length_take]; omega),
        hW (w.drop (w.length-g)) (by rw [List.length_drop]; omega)⟩⟩
  have h := card_le_card_of_injOn _ hm (code_injective hf hg hc)
  simpa only [C, card_product, card_range, Nat.mul_assoc] using h

/-- Uniform bound for the possible size of a simple matrix representation.
In the application N consists of its normal words. -/
theorem bound (ι : Type*) [Fintype ι] (g : ℕ) (hg : 0 < g) :
    ∃ D : ℕ, ∀ (d : ℕ) (N : Finset (List ι)), d^2 ≤ N.card →
      (∀ u w v : List ι, u ++ w ++ v ∈ N → w ∈ N) →
      (N.filter (fun w => w.length = g)).card ≤ g →
      (∀ w ∈ N, w ≠ [] → (List.replicate d w).flatten ∉ N) → d ≤ D := by
  obtain ⟨W,hW⟩ := short_words ι g
  let C := g*(W.card*W.card)
  refine ⟨2*C+1,?_⟩
  intro d N hdim hf hc hn
  have h : d^2 ≤ (d+2)*C := hdim.trans (card_bound hf hg hc hn hW)
  by_contra! hd
  have hu := Nat.mul_le_mul_right C (show d+2 ≤ 2*d by omega)
  have hl := Nat.mul_lt_mul_of_pos_left (show 2*C < d by omega) (show 0 < d by omega)
  nlinarith

end SubspaceLength.Linear.Period

/-! Dimensions of the length filtration and a uniform bound for the
    dimension of a simple representation with the given short relations. -/

namespace SubspaceLength.Linear.Normal

open Module
open scoped Pointwise

variable {K Ω ι : Type*} [Field K] [Field Ω] {n d j : ℕ}
  {A : ι → Mat K n} {B : ι → Mat Ω d} {w : List ι}

theorem one_mem (A : ι → Mat K n) : (1 : Mat K n) ∈ letters A :=
  Submodule.subset_span (Set.mem_insert _ _)

theorem eval_mem (A : ι → Mat K n) (w : List ι) : eval A w ∈ letters A ^ w.length := by
  induction w with
  | nil =>
    rw [List.length_nil, pow_zero]
    exact Submodule.one_le.mp le_rfl
  | cons a w ih =>
    rw [List.length_cons, pow_succ']
    have ha : A a ∈ letters A :=
      Submodule.subset_span (Set.mem_insert_of_mem _ (Set.mem_range_self a))
    exact Submodule.mul_mem_mul ha ih

private theorem as_eval (A : ι → Mat K n) (j : ℕ) {M : Mat K n}
    (h : M ∈ (insert 1 (Set.range A)) ^ j) :
    ∃ w : List ι, w.length ≤ j ∧ eval A w = M := by
  induction j generalizing M with
  | zero =>
    rw [pow_zero, Set.mem_one] at h
    exact ⟨[], Nat.le_refl 0, h.symm⟩
  | succ j ih =>
    rw [pow_succ', Set.mem_mul] at h
    obtain ⟨C, hc, D, hd, rfl⟩ := h
    obtain ⟨w, hw, rfl⟩ := ih hd
    rcases Set.mem_insert_iff.mp hc with rfl | ⟨a, rfl⟩
    · exact ⟨w, Nat.le_succ_of_le hw, (one_mul _).symm⟩
    · exact ⟨a :: w, Nat.succ_le_succ hw, rfl⟩

section Counts

variable [LinearOrder ι] [Finite ι]

/-- Greedy reduction terminates in the shortlex order. -/
theorem eval_mem_normal_span (A : ι → Mat K n) (hw : w.length ≤ j) :
    eval A w ∈ Submodule.span K
      (eval A '' ↑((words A).filter (fun w => w.length ≤ j))) := by
  have wf : WellFounded (Earlier (ι := ι)) :=
    List.Shortlex.wf (Finite.wellFounded_of_trans_of_irrefl _)
  induction w using wf.induction with
  | h w ih =>
    by_cases hn : IsNormal A w
    · exact Submodule.subset_span ⟨w, Finset.mem_filter.mpr ⟨mem_words.mpr hn, hw⟩, rfl⟩
    · have hle : Submodule.span K (eval A '' {v | Earlier v w}) ≤
          Submodule.span K (eval A '' ↑((words A).filter (fun w => w.length ≤ j))) := by
        apply Submodule.span_le.mpr
        rintro _ ⟨v, hv, rfl⟩
        exact ih v hv ((Earlier.length_le hv).trans hw)
      exact hle (not_not.mp hn)

theorem span_normal (A : ι → Mat K n) (j : ℕ) :
    letters A ^ j = Submodule.span K (eval A '' ↑((words A).filter (fun w => w.length ≤ j))) := by
  apply le_antisymm
  · rw [letters, Submodule.span_pow]
    apply Submodule.span_le.mpr
    intro M hM
    obtain ⟨w, hw, rfl⟩ := as_eval A j hM
    exact eval_mem_normal_span A hw
  · apply Submodule.span_le.mpr
    rintro _ ⟨w, hw, rfl⟩
    exact word_mono (one_mem A) (Finset.mem_filter.mp hw).2 (eval_mem A w)

theorem card_le_length (A : ι → Mat K n) (j : ℕ) :
    ((words A).filter (fun w => w.length ≤ j)).card = finrank K ↥(letters A ^ j) := by
  rw [span_normal]
  exact (finrank_normal_span _ (Finset.filter_subset _ (words A))).symm

theorem card_length (A : ι → Mat K n) (hj : 0 < j) :
    ((words A).filter (fun w => w.length = j)).card =
      finrank K ↥(letters A ^ j) - finrank K ↥(letters A ^ (j-1)) := by
  have hu : (words A).filter (fun w => w.length ≤ j) =
      (words A).filter (fun w => w.length ≤ j-1) ∪ (words A).filter (fun w => w.length = j) := by
    ext w
    simp only [Finset.mem_filter, Finset.mem_union]
    grind
  have hd : Disjoint ((words A).filter (fun w => w.length ≤ j-1))
      ((words A).filter (fun w => w.length = j)) := by
    rw [Finset.disjoint_left]
    intro w hw hw'
    have := (Finset.mem_filter.mp hw).2
    have := (Finset.mem_filter.mp hw').2
    omega
  rw [← card_le_length, ← card_le_length, hu, Finset.card_union_of_disjoint hd]
  omega

theorem card_words (hg : Generates (letters A)) : (words A).card = n ^ 2 := by
  obtain ⟨j, hj⟩ := hg.2
  have htop : Submodule.span K (eval A '' ↑(words A)) = ⊤ := by
    apply top_unique
    rw [← hj, span_normal]
    exact Submodule.span_mono (Set.image_mono (Finset.filter_subset _ _))
  rw [← finrank_normal_span (words A) (Finset.Subset.refl _), htop, finrank_top]
  simp only [Mat, finrank_matrix, Fintype.card_fin, finrank_self, mul_one, sq]

end Counts

theorem Transfers.card_length_le [LinearOrder ι] [Algebra K Ω] (h : Transfers A B j) :
    ((words B).filter (fun w => w.length = j)).card ≤
      ((words A).filter (fun w => w.length = j)).card := by
  apply Finset.card_le_card
  intro w hw
  obtain ⟨hn, he⟩ := Finset.mem_filter.mp hw
  exact Finset.mem_filter.mpr ⟨mem_words.mpr (h.normal he.le (mem_words.mp hn)), he⟩

/-- A bound depending on the finite alphabet and the first narrow length only. -/
noncomputable def sizeBound (ι : Type*) [Fintype ι] (j : ℕ) (hj : 0 < j) : ℕ :=
  Classical.choose (Period.bound ι j hj)

/-- The bound is uniform in the extension and the target matrices. -/
theorem Transfers.bound [Fintype ι] [Algebra K Ω] (h : Transfers A B j) (hj : 0 < j)
    (hjump : finrank K ↥(letters A ^ j) ≤ finrank K ↥(letters A ^ (j-1)) + j)
    (hg : Generates (letters B)) : d ≤ sizeBound ι j hj := by
  let _ := LinearOrder.lift' (Fintype.equivFin ι) (Fintype.equivFin ι).injective
  refine Classical.choose_spec (Period.bound ι j hj) d (words B) (card_words hg).ge ?_ ?_ ?_
  · intro u w v hw
    exact mem_words.mpr (IsNormal.factor (mem_words.mp hw))
  · apply h.card_length_le.trans
    rw [card_length A hj]
    omega
  · intro w _ hw hm
    exact not_normal_repeat B hw (mem_words.mp hm)

end SubspaceLength.Linear.Normal

namespace SubspaceLength.Linear.Normal

open Module
open scoped Pointwise

variable {K Ω : Type*} [Field K] [Field Ω] {n d g : ℕ} {S : Submodule K (Mat K n)}

theorem exists_letters (hn : 0 < n) (hs : (1 : Mat K n) ∈ S) :
    ∃ (v : ℕ) (A : Fin v → Mat K n),
      LinearIndependent K A ∧ (1 : Mat K n) ∈ Set.range A ∧ letters A = S := by
  classical
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  let I : S := ⟨1, hs⟩
  have hi : LinearIndepOn K id {I} := by
    apply (linearIndepOn_singleton_iff K).mpr
    intro he
    exact one_ne_zero (α := Mat K n) (congrArg (fun X : S => X.val) he)
  let ι := ↥(hi.extend (Set.subset_univ {I}))
  let b : Basis ι K S := Basis.extend hi
  have : Finite ι := b.linearIndependent.finite
  let _ : Fintype ι := Fintype.ofFinite _
  let c := b.reindex (Fintype.equivFin ι)
  have hc : I ∈ Set.range c := by
    rw [show Set.range c = Set.range b from b.range_reindex _]
    change I ∈ Set.range (Basis.extend hi)
    rw [Basis.range_extend]
    exact hi.subset_extend _ (Set.mem_singleton I)
  let A := S.subtype ∘ c
  have hI : (1 : Mat K n) ∈ Set.range A := by
    obtain ⟨a, ha⟩ := hc
    exact ⟨a, congrArg S.subtype ha⟩
  refine ⟨Fintype.card ι, A, c.linearIndependent.map' S.subtype
    (LinearMap.ker_eq_bot.mpr S.subtype_injective), hI, ?_⟩
  have hm := congrArg (Submodule.map S.subtype) c.span_eq
  rw [Submodule.map_span, ← Set.range_comp, Submodule.map_top, Submodule.range_subtype] at hm
  rw [letters, Set.insert_eq_of_mem hI]
  exact hm

end SubspaceLength.Linear.Normal
