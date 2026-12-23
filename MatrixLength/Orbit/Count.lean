module

public import MatrixLength.Orbit.Rows

@[expose] public section

noncomputable section
namespace SubspaceLength.Linear.OrbitTransfer
open SubspaceLength.Linear.Normal Maximum Module
open scoped Pointwise

theorem flagCount {K M α β : Type*} [Field K] [AddCommGroup M] [Module K M]
    [FiniteDimensional K M] [LinearOrder β]
    {C D : Submodule K M} (s : Finset α) (key : ↥s → β) (hinj : Function.Injective key)
    (L : ↥s → Submodule K M) (hC : ∀ x, C ≤ L x)
    (hL : ∀ x y, key x < key y → L x ≤ L y)
    (hP : ∀ x, ∃ r ∈ D, r ∉ L x ∧ ∀ y, key x < key y → r ∈ L y)
    (hCD : C ≤ D) : s.card ≤ finrank K D - finrank K C := by
  let f : ↥s → ↥(Finset.Ico (finrank K C) (finrank K D)) := fun x =>
    ⟨finrank K ↥(D ⊓ L x), Finset.mem_Ico.mpr
      ⟨Submodule.finrank_mono (le_inf hCD (hC x)), by
         obtain ⟨r,hr,hn,_⟩ := hP x
         exact Submodule.finrank_lt_finrank_of_lt (lt_of_le_not_ge inf_le_left
           (fun he => hn (he hr).2))⟩⟩
  have hs (x y : ↥s) (h : key x < key y) : (f x).val < (f y).val := by
    obtain ⟨r,hr,hn,ht⟩ := hP x
    exact Submodule.finrank_lt_finrank_of_lt
      (lt_of_le_not_ge (inf_le_inf le_rfl (hL x y h)) (fun he => hn (he ⟨hr,ht y h⟩).2))
  have hf : Function.Injective f := by
    intro x y e
    rcases lt_trichotomy (key x) (key y) with h|h|h
    · exact ((hs x y h).ne (congrArg Subtype.val e)).elim
    · exact hinj h
    · exact ((hs y x h).ne (congrArg Subtype.val e.symm)).elim
  simpa only [Nat.card_Ico] using Finset.card_le_card_of_injective hf

variable {K Ω ι : Type*} [Field K] [Field Ω] [LinearOrder ι] {d N l : ℕ}
  {B : ι → Mat Ω d} {x y : Fin N × List ι} {w : List ι}

def prior (B : ι → Mat Ω d) (w : List ι) :=
  Submodule.span Ω (eval B '' {v | Earlier v w})

theorem prior_short [Finite ι] (hl : l < w.length) : letters B ^ l ≤ prior B w := by
  rw [span_normal]
  apply Submodule.span_mono
  apply Set.image_mono
  intro v hv
  exact List.Shortlex.of_length_lt (lt_of_le_of_lt (Finset.mem_filter.mp hv).2 hl)

section Projection

end Projection

end SubspaceLength.Linear.OrbitTransfer

end

namespace SubspaceLength.Linear.OrbitTransfer
open SubspaceLength.Linear.Normal Maximum
open scoped Pointwise

variable {K Ω ι : Type*} [Field K] [Field Ω] [Algebra K Ω]
  {n d N l : ℕ} {A : ι → Mat K n} {B : ι → Mat Ω d}

/-- Coordinatewise bound on the word lengths in a polynomial row. -/
noncomputable def degreeRows (K ι : Type*) [Field K] (N l : ℕ) :
    Submodule K (Fin N → (List ι →₀ K)) :=
  copies (Fin N) (Finsupp.supported K K {w : List ι | w.length ≤ l})

theorem mem_degreeRows {P : Fin N → (List ι →₀ K)} :
    P ∈ degreeRows K ι N l ↔ ∀ i w, w ∈ (P i).support → w.length ≤ l := by
  rw [degreeRows, mem_copies]
  exact forall_congr' fun i => Finsupp.mem_supported K (P i)

/-- An identity on W descends to an identity modulo the evaluated
short rows whenever W contains all rows through degree l. -/
theorem shortTransfer_of_le [LinearOrder ι] [Finite ι]
    (W : Submodule K (Fin N → (List ι →₀ K))) (hle : degreeRows K ι N l ≤ W)
    (ht : ∀ P ∈ W, rowEval K A P = 0 → rowEval K B P = 0)
    {P : Fin N → (List ι →₀ K)} (hp : P ∈ W)
    (hs : rowEval K A P ∈ copies (Fin N) (letters A ^ l)) :
    rowEval K B P ∈ copies (Fin N) (letters B ^ l) := by
  obtain ⟨Q,hQ,hx⟩ := shortRow hs
  have hq := hle (mem_degreeRows.mpr hQ)
  have he := ht (P-Q) (W.sub_mem hp hq) (by rw [map_sub, hx, sub_self])
  rw [map_sub, sub_eq_zero] at he
  rw [he]
  exact shortEval hQ

end SubspaceLength.Linear.OrbitTransfer

/-!
# Formal leading pairs for iterated left extensions

Weight each pair by word length, then by the word, then by its coordinate.
Keeping the degree first ensures that a row representing a pivot one
step before the last still belongs to the penultimate filtered space.
The ambient polynomial space need not be finite dimensional.
-/
noncomputable section
namespace SubspaceLength.Linear.OrbitTransfer
open SubspaceLength.Linear.Normal Maximum Module
open scoped Pointwise

variable {K Ω ι : Type*} [Field K] [Field Ω] [Algebra K Ω] [LinearOrder ι]
    {d N l : ℕ} {B : ι → Mat Ω d}
    {x y : Fin N × List ι} {P : Fin N → (List ι →₀ K)}

def formalKey (x : Fin N × List ι) :=
  toLex (toLex (x.2.length, x.2), x.1)

omit [LinearOrder ι] in
theorem formalKey_inj : Function.Injective (formalKey (N := N) (ι := ι)) :=
  fun _ _ h => congrArg (fun a => ((ofLex a).2,(ofLex (ofLex a).1).2)) h

theorem formalKey_lt (h : formalKey x < formalKey y) :
    Earlier x.2 y.2 ∨ (x.2 = y.2 ∧ x.1 < y.1) := by
  rcases Prod.Lex.lt_iff.mp h with hh|⟨he,hh⟩
  · exact .inl hh
  · exact .inr ⟨congrArg (fun a => (ofLex a).2) he, hh⟩

theorem formalKey_prefix (h : formalKey x < formalKey y) (u : List ι) :
    formalKey (x.1,u ++ x.2) < formalKey (y.1,u ++ y.2) := by
  apply Prod.Lex.lt_iff.mpr
  rcases formalKey_lt h with he|⟨he,hi⟩
  · exact .inl (List.Shortlex.append_left he u)
  · exact .inr ⟨by rw [he]; rfl, hi⟩

def formalBefore (K : Type*) [Field K] (x : Fin N × List ι) :
    Submodule K (Fin N → (List ι →₀ K)) :=
  Submodule.pi Set.univ (fun i =>
    Finsupp.supported K K {w | formalKey (i,w) < formalKey x})

theorem mem_formalBefore :
    P ∈ formalBefore K x ↔ ∀ i w, w ∈ (P i).support → formalKey (i,w) < formalKey x := by
  simp only [formalBefore, Submodule.mem_pi, Set.mem_univ, forall_true_left]
  exact forall_congr' fun i => Finsupp.mem_supported K (P i)

theorem formalBefore_mono (h : formalKey x < formalKey y) :
    formalBefore K x ≤ formalBefore K y :=
  fun _ hp => mem_formalBefore.mpr fun i w hw => lt_trans (mem_formalBefore.mp hp i w hw) h

def formalRow (K : Type*) [Field K] (x : Fin N × List ι) : Fin N → (List ι →₀ K) :=
  Pi.single x.1 (Finsupp.single x.2 1)

omit [LinearOrder ι] in
theorem formalRow_degree (hl : x.2.length ≤ l) :
    formalRow K x ∈ degreeRows K ι N l := by
  apply mem_degreeRows.mpr
  intro i w hw
  rw [formalRow,Pi.single_apply] at hw
  split at hw
  · rw [Finsupp.support_single _ one_ne_zero,Finset.mem_singleton] at hw
    rwa [hw]
  · simp at hw

theorem formalRow_before (h : formalKey x < formalKey y) :
    formalRow K x ∈ formalBefore K y := by
  apply mem_formalBefore.mpr
  intro i w hw
  rw [formalRow,Pi.single_apply] at hw
  split at hw
  · rename_i he
    rw [Finsupp.support_single _ one_ne_zero,Finset.mem_singleton] at hw
    rw [he,hw,Prod.mk.eta]
    exact h
  · simp at hw

def FormalLead (P : Fin N → (List ι →₀ K)) (x : Fin N × List ι) : Prop :=
  P - formalRow K x ∈ formalBefore K x

theorem FormalLead.degree (h : FormalLead P x) (hl : x.2.length ≤ l) :
    P ∈ degreeRows K ι N l := by
  have he : P - formalRow K x ∈ degreeRows K ι N l := by
    apply mem_degreeRows.mpr
    intro i w hw
    rcases formalKey_lt (mem_formalBefore.mp h i w hw) with hlt|⟨he,_⟩
    · exact hlt.length_le.trans hl
    · change w = x.2 at he
      rwa [he]
  simpa only [sub_add_cancel] using Submodule.add_mem _ he (formalRow_degree hl)

theorem FormalLead.extend (h : FormalLead P x) (u : List ι) :
    FormalLead (fun i => (P i).embDomain (appendPrefix u)) (x.1,u ++ x.2) := by
  have he (i : Fin N) :
      (P i).embDomain (appendPrefix u) - formalRow K (x.1,u ++ x.2) i =
      ((P - formalRow K x) i).embDomain (appendPrefix u) := by
    have hf : (formalRow K x i).embDomain (appendPrefix u) =
        formalRow K (x.1,u ++ x.2) i := by
      simp only [formalRow,Pi.single_apply]
      split
      · exact Finsupp.embDomain_single _ _ _
      · exact Finsupp.embDomain_zero _
    rw [← hf, sub_eq_iff_eq_add, ← Finsupp.embDomain_add, Pi.sub_apply, sub_add_cancel]
  apply mem_formalBefore.mpr
  intro i w hw
  change w ∈ ((P i).embDomain (appendPrefix u) - formalRow K (x.1,u ++ x.2) i).support at hw
  rw [he, Finsupp.support_embDomain] at hw
  obtain ⟨v,hv,rfl⟩ := Finset.mem_map.mp hw
  exact formalKey_prefix (mem_formalBefore.mp h i v hv) u

theorem FormalLead.not_short [Finite ι] (h : FormalLead P x)
    (hw : IsNormal B x.2) (hl : l < x.2.length) :
    rowEval K B P ∉ copies (Fin N) (letters B ^ l) := by
  intro hshort
  have h₀ : rowEval K B P x.1 ∈ prior B x.2 :=
    prior_short hl (mem_copies.mp hshort _)
  have h₁ : rowEval K B (P - formalRow K x) x.1 ∈ prior B x.2 := by
    change Finsupp.linearCombination K (eval B) ((P - formalRow K x) x.1) ∈ _
    rw [Finsupp.linearCombination_apply,Finsupp.sum]
    apply Submodule.sum_mem
    intro w hn
    rw [← IsScalarTower.algebraMap_smul Ω]
    apply Submodule.smul_mem
    apply Submodule.subset_span
    refine ⟨w,?_,rfl⟩
    exact (formalKey_lt (mem_formalBefore.mp h x.1 w hn)).resolve_right
      (fun e => (lt_irrefl x.1) e.2)
  have he : rowEval K B (formalRow K x) x.1 = eval B x.2 := by
    change Finsupp.linearCombination K (eval B) (formalRow K x x.1) = _
    rw [formalRow, Pi.single_eq_same,Finsupp.linearCombination_single, one_smul]
  rw [map_sub,Pi.sub_apply,he] at h₁
  apply hw
  change eval B x.2 ∈ prior B x.2
  simpa only [sub_sub_cancel] using Submodule.sub_mem _ h₀ h₁

/-- Count formal pivots via the height of the images of the earlier rows. -/
theorem formalPivots {M α : Type*} [AddCommGroup M] [Module K M]
    [FiniteDimensional K M] {C D : Submodule K M}
    {U : Submodule K (Fin N → (List ι →₀ K))}
    (s : Finset α) (f : (Fin N → (List ι →₀ K)) →ₗ[K] M)
    (a : ↥s → Fin N × List ι) (ha : Function.Injective a) (hCD : C ≤ D)
    (hl : ∀ x, ∃ P ∈ U, f P ∈ D ∧ FormalLead P (a x))
    (hn : ∀ x, ∀ Q ∈ U, f Q ∈ C → ¬ FormalLead Q (a x)) :
    s.card ≤ finrank K D - finrank K C := by
  let L : ↥s → Submodule K M := fun x => C ⊔ (U ⊓ formalBefore K (a x)).map f
  apply flagCount s (formalKey ∘ a) (formalKey_inj.comp ha) L
    (fun _ => le_sup_left) _ _ hCD
  · intro x y hxy
    exact sup_le_sup le_rfl (Submodule.map_mono (inf_le_inf le_rfl (formalBefore_mono hxy)))
  · intro x
    obtain ⟨P,hP,hD,hg⟩ := hl x
    refine ⟨_,hD,?_,?_⟩
    · intro he
      obtain ⟨c,hc,_,⟨Q,⟨hQ,hb⟩,rfl⟩,eq⟩ := Submodule.mem_sup.mp he
      apply hn x (P-Q) (U.sub_mem hP hQ) (by rwa [map_sub,← eq,add_sub_cancel_right])
      rw [FormalLead,sub_right_comm]
      exact Submodule.sub_mem _ hg hb
    · intro y hxy
      apply Submodule.mem_sup_right
      refine ⟨P,⟨hP,?_⟩,rfl⟩
      change P ∈ formalBefore K (a y)
      simpa only [sub_add_cancel] using (formalBefore K (a y)).add_mem
        (formalBefore_mono hxy hg) (formalRow_before hxy)

end SubspaceLength.Linear.OrbitTransfer

end

namespace SubspaceLength.Linear.Normal
open Finset

variable {Ω ι : Type*} [Field Ω] {n d t L : ℕ} {B : ι → Mat Ω n} {u : List ι}

private theorem drop_factors [DecidableEq ι] {N : Finset (List ι)}
    (hf : Period.Factors N) (t : ℕ) : Period.Factors (N.image (List.drop t)) := by
  intro x w y h
  obtain ⟨z,hz,he⟩ := mem_image.mp h
  refine mem_image.mpr ⟨_,hf.window hz x.length (t+w.length),?_⟩
  rw [← List.take_drop,List.drop_drop,Nat.add_comm,← List.drop_drop,he,
    List.append_assoc,List.drop_left,List.take_left]

private theorem drop_card [DecidableEq ι] (N : Finset (List ι))
    {V : Finset (List ι)} (hV : ∀ w : List ι, w.length ≤ t → w ∈ V) :
    N.card ≤ (N.image (List.drop t)).card * V.card := by
  have hs : N ⊆ (N.image (List.drop t) ×ˢ V).image (fun p => p.2 ++ p.1) := by
    intro w hw
    refine mem_image.mpr ⟨(w.drop t,w.take t),?_,List.take_append_drop ..⟩
    exact mem_product.mpr ⟨mem_image.mpr ⟨w,hw,rfl⟩,hV _ (by rw [List.length_take]; omega)⟩
  exact ((card_le_card hs).trans card_image_le).trans_eq (card_product _ _)

theorem suffix_bound_exists (ι : Type*) [Fintype ι] (t d : ℕ) :
    ∃ D : ℕ, ∀ [DecidableEq ι] (n : ℕ) (N : Finset (List ι)), 0 < d → n^2 ≤ N.card →
      Period.Factors N → ((N.image (List.drop t)).filter (fun w => w.length = d)).card ≤ d →
      (∀ w ∈ N, w ≠ [] → (List.replicate n w).flatten ∉ N) → n ≤ D := by
  obtain ⟨W,hW⟩ := Period.short_words ι d
  obtain ⟨V,hV⟩ := Period.short_words ι t
  let C := d*(W.card*W.card)*V.card
  refine ⟨2*C+1,?_⟩
  intro _ n N hd hn hf hc hr
  have hs : N.image (List.drop t) ⊆ N := by
    intro x hx
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hx
    exact hf.drop hz _
  have hb : n^2 ≤ (n+2)*C := by
    refine (hn.trans (drop_card N hV)).trans ?_
    unfold C
    rw [← Nat.mul_assoc (n+2)]
    apply Nat.mul_le_mul_right
    refine Period.card_bound (drop_factors hf _) hd hc ?_ hW
    exact fun w hw hw' hm => hr w (hs hw) hw' (hs hm)
  by_contra! hn'
  have hu := Nat.mul_le_mul_right C (show n+2 ≤ 2*n by omega)
  have hl := Nat.mul_lt_mul_of_pos_left hn' (show 0 < n by omega)
  nlinarith

/-- A choice independent of the extension field, letter order and matrix tuple. -/
noncomputable def suffixSizeBound (ι : Type*) [Fintype ι] (t d : ℕ) : ℕ :=
  Classical.choose (suffix_bound_exists ι t d)

/-- A single bound for all suffix and extension lengths at most L. -/
noncomputable def suffixUniformBound (ι : Type*) [Fintype ι] (L : ℕ) : ℕ :=
  (Iic L).sup (fun t => (Iic L).sup (suffixSizeBound ι t))

variable [LinearOrder ι]

/-- Normal suffixes of length d admitting a normal left extension of length t. -/
noncomputable def suffixes (B : ι → Mat Ω n) (t d : ℕ) : Finset (List ι) :=
  ((words B).image (List.drop t)).filter (fun w => w.length = d)

theorem mem_suffixes (hd : 0 < d) :
    u ∈ suffixes B t d ↔ u.length = d ∧ ∃ v : List ι, v.length = t ∧ IsNormal B (v ++ u) := by
  constructor
  · intro h
    obtain ⟨hu,hl⟩ := mem_filter.mp h
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hu
    refine ⟨hl,z.take t,?_,?_⟩
    · rw [List.length_drop] at hl
      rw [List.length_take]
      omega
    · rw [List.take_append_drop]
      exact mem_words.mp hz
  · rintro ⟨hl,v,hv,h⟩
    exact mem_filter.mpr ⟨mem_image.mpr ⟨_,mem_words.mpr h,by rw [← hv,List.drop_left]⟩,hl⟩

variable [Fintype ι]

theorem suffix_bound (hd : 0 < d) (hc : (suffixes B t d).card ≤ d)
    (hg : Generates (letters B)) : n ≤ suffixSizeBound ι t d := by
  refine Classical.choose_spec (suffix_bound_exists ι t d) n (words B) hd
    (card_words hg).ge ?_ hc ?_
  · intro x w y hw
    exact mem_words.mpr (IsNormal.factor (mem_words.mp hw))
  · intro w _ hw hm
    exact not_normal_repeat B hw (mem_words.mp hm)

theorem suffix_uniform_bound (hd : 0 < d) (ht : t ≤ L) (hdL : d ≤ L)
    (hc : (suffixes B t d).card ≤ d) (hg : Generates (letters B)) :
    n ≤ suffixUniformBound ι L := by
  refine (suffix_bound hd hc hg).trans ?_
  unfold suffixUniformBound
  exact (le_sup (f := suffixSizeBound ι t) (mem_Iic.mpr hdL)).trans
    (le_sup (f := fun r => (Iic L).sup (suffixSizeBound ι r)) (mem_Iic.mpr ht))

end SubspaceLength.Linear.Normal

/-!
# Repeated continuation from a single suffix length

Call a pair blocked if some leading row reached by fewer than t
left extensions has no continuation by one of the letters. Different
blocked pairs give different obstructions in the last layer of the
right product. Every other suffix pair gives t independent extended
pivots, one at each of the next t lengths. The same subspace of
shortened products is used at every step.
-/
noncomputable section
namespace SubspaceLength.Linear.OrbitTransfer
open SubspaceLength.Linear.Normal Maximum Module
open scoped Pointwise

variable {K Ω ι : Type*} [Field K] [Field Ω] [Algebra K Ω] [LinearOrder ι]
    {n d N l t p : ℕ} {A : ι → Mat K n} {B : ι → Mat Ω d}
    {W W' : Submodule K (Fin N → (List ι →₀ K))}
    {D : Submodule K (Fin N → Mat K n)} {G : Fin N → Fin N → Mat K n}
    {x : Fin N × List ι}

private def occurs (W : Submodule K (Fin N → (List ι →₀ K))) (x : Fin N × List ι) : Prop :=
  ∃ P ∈ W, FormalLead P x

private def blocked (W : Submodule K (Fin N → (List ι →₀ K))) (t : ℕ)
    (x : Fin N × List ι) : Prop :=
  ∃ u : List ι, u.length < t ∧ occurs W (x.1,u++x.2) ∧
    ∃ a : ι, ¬ occurs W (x.1,a::(u++x.2))

private theorem occurs_all (hw : degreeRows K ι N l ≤ W) (hx : x.2.length = l)
    (hn : ¬ blocked W t x) (v : List ι) (hv : v.length ≤ t) :
    occurs W (x.1,v++x.2) := by
  induction v with
  | nil =>
    refine ⟨formalRow K x, hw (formalRow_degree hx.le), ?_⟩
    change formalRow K x - formalRow K x ∈ formalBefore K x
    rw [sub_self]
    exact Submodule.zero_mem _
  | cons a v ih =>
    rw [List.length_cons] at hv
    by_contra hh
    exact hn ⟨v,hv,ih (by omega),a,hh⟩

private theorem blocked_count (s : Finset (Fin N × List ι))
    (hs : ∀ x ∈ s, x.2.length = l) (hb : ∀ x ∈ s, blocked W t x)
    (hprev : ∀ P, P ∈ W' ↔ P ∈ W ∧ ∀ i w, w ∈ (P i).support → w.length ≤ l+t-1)
    (hstep : ∀ P ∈ W', rowMul G (rowEval K A P) ∈
      copies (Fin N) (letters A ^ (l+p-1)) → ∀ a : ι,
        (fun i => (P i).embDomain (appendPrefix [a])) ∈ W)
    (hG : ∀ P ∈ W', rowMul G (rowEval K A P) ∈ copies (Fin N) (letters A ^ (l+p))) :
    s.card ≤ N * (wordDim (letters A) (l+p) - wordDim (letters A) (l+p-1)) := by
  choose u hu ho hn using fun x : ↥s => hb x.val x.property
  let a : ↥s → Fin N × List ι := fun x => (x.val.1, u x ++ x.val.2)
  have ha : Function.Injective a := by
    intro x y h
    have h₁ : (a x).1 = (a y).1 := congrArg Prod.fst h
    have h₂ : u x ++ x.val.2 = u y ++ y.val.2 := congrArg Prod.snd h
    exact Subtype.ext (Prod.ext h₁ (List.append_inj_right' h₂
      ((hs _ x.property).trans (hs _ y.property).symm)))
  let D := copies (Fin N) (letters A ^ (l+p))
  let C := copies (Fin N) (letters A ^ (l+p-1))
  have hCD : C ≤ D := fun _ hx => mem_copies.mpr fun i =>
    word_mono (one_mem A) (Nat.sub_le _ 1) (mem_copies.mp hx i)
  suffices s.card ≤ finrank K D - finrank K C by
    simpa only [C,D,dim_copies,Fintype.card_fin,Nat.mul_sub,wordDim] using this
  apply formalPivots (U := W') s ((rowMul G).comp (rowEval K A)) a ha hCD
  · intro x
    obtain ⟨P,hP,hh⟩ := ho x
    have hP' : P ∈ W' := by
      refine (hprev P).mpr ⟨hP,mem_degreeRows.mp (hh.degree ?_)⟩
      change (u x ++ x.val.2).length ≤ l+t-1
      rw [List.length_append,hs _ x.property]
      have := hu x
      omega
    exact ⟨P,hP',hG P hP',hh⟩
  · intro x Q hQ hshort hh
    obtain ⟨b,hb⟩ := hn x
    exact hb ⟨_,hstep _ hQ hshort b,hh.extend [b]⟩

private theorem unblocked_count [Finite ι] (s : Finset (Fin N × List ι))
    (hl : 0 < l) (hs : ∀ x ∈ s, x.2 ∈ suffixes B t l)
    (hg : ∀ x ∈ s, ¬ blocked W t x)
    (hD : copies (Fin N) (letters A ^ l) ≤ D) (h₀ : degreeRows K ι N l ≤ W)
    (h₁ : ∀ P ∈ W, rowEval K A P = 0 → rowEval K B P = 0)
    (h₂ : ∀ P ∈ W, rowEval K A P ∈ D) :
    t*s.card ≤ finrank K D - N*wordDim (letters A) l := by
  let T := Finset.univ (α := Fin t) ×ˢ s
  let X : ↥T → Fin N × List ι := fun y => y.val.2
  have hx (y : ↥T) : X y ∈ s := (Finset.mem_product.mp y.property).2
  have h (y : ↥T) := (mem_suffixes hl).mp (hs _ (hx y))
  choose v hv hn using fun y => (h y).2
  let u : ↥T → List ι := fun y => (v y).drop y.val.1
  have hu (y : ↥T) : (u y).length = t - y.val.1 := by rw [show u y = _ from rfl,List.length_drop,hv]
  let a : ↥T → Fin N × List ι := fun y => ((X y).1, u y ++ (X y).2)
  have ha : Function.Injective a := by
    intro x y he
    have h₁ : (a x).1 = (a y).1 := congrArg Prod.fst he
    have h₂ : u x ++ (X x).2 = u y ++ (X y).2 := congrArg Prod.snd he
    have heq : (X x).2 = (X y).2 :=
      List.append_inj_right' h₂ ((h x).1.trans (h y).1.symm)
    have heq' := congrArg List.length h₂
    rw [List.length_append,List.length_append,heq,hu,hu] at heq'
    exact Subtype.ext (Prod.ext (Fin.ext (by omega)) (Prod.ext h₁ heq))
  have hnorm (x : ↥T) : IsNormal B (a x).2 := by
    apply IsNormal.factor (u := (v x).take x.val.1) (v := [])
    change IsNormal B ((v x).take x.val.1 ++ ((v x).drop x.val.1 ++ (X x).2) ++ [])
    rw [List.append_nil, ← List.append_assoc, List.take_append_drop]
    exact hn x
  have hlen (x : ↥T) : l < (a x).2.length := by
    change l < (u x ++ (X x).2).length
    rw [List.length_append,hu,(h x).1]
    omega
  let C := copies (Fin N) (letters A ^ l)
  suffices T.card ≤ finrank K D - finrank K C by
    simpa only [T,Finset.card_product,Finset.card_univ,Fintype.card_fin,C,dim_copies,wordDim] using this
  apply formalPivots (U := W) T (rowEval K A) a ha hD
  · intro x
    obtain ⟨P,hP,hlead⟩ := occurs_all h₀ (h x).1 (hg _ (hx x)) (u x) (by rw [hu]; omega)
    exact ⟨P,hP,h₂ P hP,hlead⟩
  · intro x Q hQ hshort hh
    exact hh.not_short (hnorm x) (hlen x) (shortTransfer_of_le W h₀ h₁ hQ hshort)

/-- Each blocked pair accounts for at most t lost pivots. The last term counts
all successful extensions modulo the short rows at once. -/
theorem iter_count [Fintype ι] (hl : 0 < l)
    (hD : copies (Fin N) (letters A ^ l) ≤ D)
    (h₀ : ∀ P : Fin N → (List ι →₀ K), (∀ i w, w ∈ (P i).support → w.length ≤ l) → P ∈ W)
    (h₁ : ∀ P ∈ W, rowEval K A P = 0 → rowEval K B P = 0)
    (h₂ : ∀ P ∈ W, rowEval K A P ∈ D)
    (h₃ : ∀ P, P ∈ W' ↔ P ∈ W ∧ ∀ i w, w ∈ (P i).support → w.length ≤ l+t-1)
    (h₄ : ∀ P ∈ W', rowMul G (rowEval K A P) ∈ copies (Fin N) (letters A ^ (l+p-1)) →
      ∀ a : ι, (fun i => (P i).embDomain (appendPrefix [a])) ∈ W)
    (hG : ∀ P ∈ W', rowMul G (rowEval K A P) ∈ copies (Fin N) (letters A ^ (l+p))) :
    N*t*(suffixes B t l).card ≤ t*N*(wordDim (letters A) (l+p) - wordDim (letters A) (l+p-1)) +
      (finrank K D - N*wordDim (letters A) l) := by
  classical
  let T := Finset.univ (α := Fin N) ×ˢ suffixes B t l
  let f := blocked W t
  have hs (x : Fin N × List ι) (hx : x ∈ T) : x.2 ∈ suffixes B t l :=
    (Finset.mem_product.mp hx).2
  have hb := blocked_count (T.filter f)
    (fun x hx => ((mem_suffixes hl).mp (hs x (Finset.mem_filter.mp hx).1)).1)
    (fun _ hx => (Finset.mem_filter.mp hx).2) h₃ h₄ hG
  have hg := unblocked_count (T.filter fun x => ¬ f x) hl
    (fun x hx => hs x (Finset.mem_filter.mp hx).1)
    (fun _ hx => (Finset.mem_filter.mp hx).2) hD
    (fun _ hp => h₀ _ (mem_degreeRows.mp hp)) h₁ h₂
  have hsum := Nat.add_le_add (Nat.mul_le_mul_left t hb) hg
  rw [← Nat.mul_add, Finset.card_filter_add_card_filter_not,← Nat.mul_assoc t N] at hsum
  rw [Nat.mul_comm N t]
  simpa only [T,Finset.card_product,Finset.card_univ,Fintype.card_fin,← Nat.mul_assoc] using hsum

end SubspaceLength.Linear.OrbitTransfer

end
