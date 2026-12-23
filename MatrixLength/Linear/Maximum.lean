module

public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.LinearAlgebra.Matrix.Trace

@[expose] public section

/-! Recover a subspace attaining the dimension defect from a matrix that
has maximum normalized rank over all block sizes. The only construction
is appending a row and a column to a block matrix. -/

namespace SubspaceLength.Linear.Maximum
open Module
variable {K V W : Type*} [Field K] [AddCommGroup V] [Module K V]
  [AddCommGroup W] [Module K W] {J : Type} [Fintype J] [DecidableEq J]
  {L : Submodule K (V →ₗ[K] W)} {G : V →ₗ[K] W}
  {P : (J → V) →ₗ[K] (J → W)}

def coord (P : (J → V) →ₗ[K] (J → W)) (i j : J) : V →ₗ[K] W where
  toFun x := P (Pi.single j x) i
  map_add' x y := by simp [Pi.single_add]
  map_smul' c x := by simp [Pi.single_smul']

def Legal (L : Submodule K (V →ₗ[K] W)) (P : (J → V) →ₗ[K] (J → W)) : Prop :=
  ∀ i j, coord P i j ∈ L

def legalSpace (L : Submodule K (V →ₗ[K] W)) (J : Type) [DecidableEq J] :
    Submodule K ((J → V) →ₗ[K] (J → W)) where
  carrier := {P | Legal L P}
  add_mem' := by
    intro X Y hX hY i j
    exact L.add_mem (hX i j) (hY i j)
  zero_mem' := fun _ _ => L.zero_mem
  smul_mem' := by
    intro c X hx i j
    exact L.smul_mem c (hx i j)

def append (P : (J → V) →ₗ[K] (J → W)) (G B : V →ₗ[K] W) (j : J) :
    (Option J → V) →ₗ[K] (Option J → W) where
  toFun x i := match i with
    | none => G (x none) - B (x (some j))
    | some a => P (x ∘ some) a
  map_add' x y := by
    funext i
    cases i with
    | none => simp [add_sub_add_comm]
    | some a =>
      change P ((x ∘ some) + (y ∘ some)) a = _
      rw [map_add]
      rfl
  map_smul' c x := by
    funext i
    cases i with
    | none => simp [smul_sub]
    | some a =>
      change P (c • (x ∘ some)) a = _
      rw [map_smul]
      rfl

omit [Fintype J] in
theorem Legal.append (hp : Legal L P) (hg : G ∈ L) {B : V →ₗ[K] W} (hb : B ∈ L)
    (j : J) : Legal L (append P G B j) := by
  intro i a
  cases i <;> cases a
  · convert hg using 1
    ext x
    simp [coord, Maximum.append]
  · rename_i a
    by_cases he : j = a
    · subst a
      convert L.neg_mem hb using 1
      ext x
      simp [coord, Maximum.append]
    · convert L.zero_mem using 1
      ext x
      simp [coord, Maximum.append, he]
  · rename_i i
    convert L.zero_mem using 1
    ext x
    have he : (Pi.single (none : Option J) x) ∘ some = (0 : J → V) := by
      ext; simp
    simp [coord, Maximum.append, he]
  · rename_i i a
    convert hp i a using 1
    ext x
    have he : (Pi.single (some a) x) ∘ some = (Pi.single a x : J → V) := by
      ext; simp [Pi.single_apply]
    simp [coord, Maximum.append, he]

variable [FiniteDimensional K V]

def Maximal (L : Submodule K (V →ₗ[K] W)) (G : V →ₗ[K] W) : Prop :=
  G ∈ L ∧ ∀ (J : Type) [Fintype J] [DecidableEq J] (P : (J → V) →ₗ[K] (J → W)),
    Legal L P → Fintype.card J * finrank K (LinearMap.ker G) ≤ finrank K (LinearMap.ker P)

/-- All kernel vectors lift across an appended row. Otherwise the new block
would have strictly higher normalized rank. -/
theorem Maximal.extend (hg : Maximal L G) (hp : Legal L P)
    (he : finrank K (LinearMap.ker P) = Fintype.card J * finrank K (LinearMap.ker G))
    {B : V →ₗ[K] W} (hb : B ∈ L) (j : J) :
    finrank K (LinearMap.ker (append P G B j)) =
      Fintype.card (Option J) * finrank K (LinearMap.ker G) ∧
    ∀ x ∈ LinearMap.ker P, ∃ y ∈ LinearMap.ker (append P G B j), y ∘ some = x := by
  let A := append P G B j
  let f : LinearMap.ker A →ₗ[K] LinearMap.ker P :=
    { toFun := fun x => ⟨x.val ∘ some, LinearMap.mem_ker.mpr
        (funext fun i => congrFun (LinearMap.mem_ker.mp x.property) (some i))⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  let g : LinearMap.ker f →ₗ[K] LinearMap.ker G :=
    { toFun := fun x => ⟨x.val.val none, by
        have hx : x.val.val ∘ some = 0 := congrArg Subtype.val (LinearMap.mem_ker.mp x.property)
        have hy : G (x.val.val none) - B (x.val.val (some j)) = 0 :=
          congrFun (LinearMap.mem_ker.mp x.val.property) none
        have hz : x.val.val (some j) = 0 := congrFun hx j
        rw [hz, map_zero, sub_zero] at hy
        exact hy⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hinj : Function.Injective g := by
    intro x y hxy
    apply Subtype.ext
    apply Subtype.ext
    funext i
    cases i with
    | none => exact congrArg Subtype.val hxy
    | some a =>
      have h := (LinearMap.mem_ker.mp x.property).trans (LinearMap.mem_ker.mp y.property).symm
      exact congrFun (congrArg Subtype.val h) a
  have hk := LinearMap.finrank_le_finrank_of_injective hinj
  have hd := f.finrank_range_add_finrank_ker
  have hr := Submodule.finrank_le (LinearMap.range f)
  have ha : Fintype.card (Option J) * finrank K (LinearMap.ker G) ≤
      finrank K (LinearMap.ker A) := hg.2 _ _ (hp.append hg.1 hb j)
  rw [Fintype.card_option, Nat.add_mul, one_mul] at ha
  have ht : LinearMap.range f = ⊤ := Submodule.eq_top_of_finrank_eq (by omega)
  constructor
  · change finrank K (LinearMap.ker A) = _
    rw [Fintype.card_option, Nat.add_mul, one_mul]
    omega
  · intro x hx
    obtain ⟨y,hy⟩ := LinearMap.range_eq_top.mp ht ⟨x,hx⟩
    exact ⟨y.val, y.property, congrArg Subtype.val hy⟩

end SubspaceLength.Linear.Maximum

/-! The block-kernel proof of the noncommutative rank formula.
The space is spanned by individual coordinates of kernel elements
from block matrices with the same normalized rank as the starting map. -/
namespace SubspaceLength.Linear.Maximum
open Module
variable {K V W : Type*} [Field K] [AddCommGroup V] [Module K V]
  [AddCommGroup W] [Module K W] [FiniteDimensional K V]
  {L : Submodule K (V →ₗ[K] W)} {G : V →ₗ[K] W}

def reachable (L : Submodule K (V →ₗ[K] W)) (G : V →ₗ[K] W) : Set V :=
  {v | ∃ (J : Type) (_ : Fintype J) (_ : DecidableEq J)
    (P : (J → V) →ₗ[K] (J → W)), Legal L P ∧
    finrank K (LinearMap.ker P) = Fintype.card J * finrank K (LinearMap.ker G) ∧
    ∃ x ∈ LinearMap.ker P, ∃ j : J, x j = v}

theorem Maximal.ker_le (hg : Maximal L G) :
    LinearMap.ker G ≤ Submodule.span K (reachable L G) := by
  let P : (Unit → V) →ₗ[K] (Unit → W) :=
    { toFun := fun x i => G (x i)
      map_add' := fun x y => funext fun i => map_add G (x i) (y i)
      map_smul' := fun c x => funext fun i => map_smul G c (x i) }
  have hp : Legal L P := by
    rintro ⟨⟩ ⟨⟩
    have he : coord P () () = G := by ext; simp [coord, P]
    exact he.symm ▸ hg.1
  have he : finrank K (LinearMap.ker P) =
      Fintype.card Unit * finrank K (LinearMap.ker G) := by
    refine le_antisymm ?_ (hg.2 _ _ hp)
    let f : LinearMap.ker P →ₗ[K] LinearMap.ker G :=
      { toFun := fun x => ⟨x.val (), congrFun (LinearMap.mem_ker.mp x.property) ()⟩
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    have hi : Function.Injective f := by
      intro x y hxy
      exact Subtype.ext (funext fun ⟨⟩ => congrArg Subtype.val hxy)
    simpa using LinearMap.finrank_le_finrank_of_injective hi
  intro x hx
  apply Submodule.subset_span
  exact ⟨Unit, inferInstance, inferInstance, P, hp, he, fun _ => x,
    LinearMap.mem_ker.mpr (funext fun _ => LinearMap.mem_ker.mp hx), (), rfl⟩

theorem Maximal.maps_reachable (hg : Maximal L G) {B : V →ₗ[K] W} (hb : B ∈ L)
    {x : V} (hx : x ∈ reachable L G) : ∃ y ∈ reachable L G, G y = B x := by
  obtain ⟨J, _, _, P, hp, he, u, hu, j, rfl⟩ := hx
  obtain ⟨hα, hβ⟩ := hg.extend hp he hb j
  obtain ⟨y, hy, hyr⟩ := hβ u hu
  refine ⟨y none, ⟨Option J, inferInstance, inferInstance, append P G B j,
    hp.append hg.1 hb j, hα, y, hy, none, rfl⟩, ?_⟩
  have hh : G (y none) - B (y (some j)) = 0 := congrFun (LinearMap.mem_ker.mp hy) none
  rw [show y (some j) = u j from congrFun hyr j] at hh
  exact sub_eq_zero.mp hh

theorem Maximal.recover (hg : Maximal L G) :
    ∃ U : Submodule K V, LinearMap.ker G ≤ U ∧
      ∀ B ∈ L, U.map B ≤ U.map G := by
  refine ⟨Submodule.span K (reachable L G), hg.ker_le, ?_⟩
  intro B hb
  rw [Submodule.map_le_iff_le_comap]
  apply Submodule.span_le.mpr
  intro x hx
  obtain ⟨y, hy, he⟩ := hg.maps_reachable hb hx
  exact ⟨y, Submodule.subset_span hy, he⟩

end SubspaceLength.Linear.Maximum

/-! A largest normalized block rank produces an actual cut over K.
The two spaces below consist of spans of input coordinates and of
output coordinates insertable independently in any block. -/

namespace SubspaceLength.Linear.Maximum
open Module
variable {K V W : Type*} [Field K] [AddCommGroup V] [Module K V]
  [AddCommGroup W] [Module K W] {J : Type} [Fintype J] [DecidableEq J]
  {L : Submodule K (V →ₗ[K] W)} {G : (J → V) →ₗ[K] (J → W)}

def inputs (U : Submodule K (J → V)) : Submodule K V :=
  Submodule.span K {v | ∃ x ∈ U, ∃ i, x i = v}

def outputs (Z : Submodule K (J → W)) : Submodule K W where
  carrier := {w | ∀ i : J, Pi.single i w ∈ Z}
  zero_mem' := fun i => by simp
  add_mem' := fun {x y} hx hy i => by rw [Pi.single_add]; exact Z.add_mem (hx i) (hy i)
  smul_mem' := fun c x hx i => by rw [Pi.single_smul']; exact Z.smul_mem c (hx i)

def copies (J : Type) (U : Submodule K V) : Submodule K (J → V) :=
  Submodule.pi Set.univ (fun _ => U)

omit [Fintype J] [DecidableEq J] in
theorem mem_copies {U : Submodule K V} {x : J → V} :
    x ∈ copies J U ↔ ∀ i, x i ∈ U := by
  simp [copies, Submodule.mem_pi]

omit [DecidableEq J] in
theorem dim_copies [FiniteDimensional K V] (U : Submodule K V) :
    finrank K (copies J U) = Fintype.card J * finrank K U := by
  let e : copies J U ≃ₗ[K] (J → U) :=
    { toFun := fun x i => ⟨x.val i, (mem_copies.mp x.property) i⟩
      invFun := fun y => ⟨fun i => (y i).val, mem_copies.mpr (fun i => (y i).property)⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  rw [e.finrank_eq, Module.finrank_pi_fintype]
  simp

omit [Fintype J] [DecidableEq J] in
theorem le_copies (U : Submodule K (J → V)) : U ≤ copies J (inputs U) :=
  fun x hx => mem_copies.mpr fun i => Submodule.subset_span ⟨x, hx, i, rfl⟩

theorem copies_le (Z : Submodule K (J → W)) : copies J (outputs Z) ≤ Z := by
  intro x hx
  have he : (∑ i, Pi.single i (x i) : J → W) = x := Finset.univ_sum_single x
  rw [← he]
  exact Z.sum_mem fun i _ => mem_copies.mp hx i i

def insert (B : V →ₗ[K] W) (i j : J) : (J → V) →ₗ[K] (J → W) where
  toFun x := Pi.single i (B (x j))
  map_add' x y := by simp [Pi.single_add]
  map_smul' c x := by simp [Pi.single_smul']

omit [Fintype J] in
theorem legal_insert {B : V →ₗ[K] W} (hb : B ∈ L) (i j : J) :
    Legal L (insert B i j) := by
  intro a b
  by_cases ha : a = i
  · subst a
    by_cases hbj : j = b
    · subst b
      convert hb using 1
      ext; simp [coord, insert]
    · convert L.zero_mem using 1
      ext; simp [coord, insert, hbj]
  · convert L.zero_mem using 1
    ext; simp [coord, insert, ha]

omit [Fintype J] in
theorem descend {U : Submodule K (J → V)} {Z : Submodule K (J → W)}
    (h : ∀ P ∈ legalSpace L J, U.map P ≤ Z) {B : V →ₗ[K] W} (hb : B ∈ L) :
    (inputs U).map B ≤ outputs Z := by
  rw [Submodule.map_le_iff_le_comap]
  apply Submodule.span_le.mpr
  rintro _ ⟨x,hx,j,rfl⟩ i
  exact h (insert B i j) (legal_insert hb i j) ⟨x,hx,rfl⟩

variable [FiniteDimensional K V] [FiniteDimensional K W]

omit [FiniteDimensional K W] in
theorem dim_map_ker (U : Submodule K V) (f : V →ₗ[K] W) :
    finrank K (U.map f) + finrank K (U ⊓ LinearMap.ker f : Submodule K V) = finrank K U := by
  have h := (f.comp U.subtype).finrank_range_add_finrank_ker
  rw [LinearMap.range_comp, Submodule.range_subtype, LinearMap.ker_comp,
    (Submodule.equivMapOfInjective U.subtype U.subtype_injective
      ((LinearMap.ker f).comap U.subtype)).finrank_eq, Submodule.map_comap_subtype] at h
  exact h

theorem Maximal.cut (hg : Maximal (legalSpace L J) G) :
    ∃ U : Submodule K V, ∃ Z : Submodule K W, (∀ B ∈ L, U.map B ≤ Z) ∧
      Fintype.card J * finrank K Z + finrank K (LinearMap.ker G) ≤
        Fintype.card J * finrank K U := by
  obtain ⟨U, hk, hu⟩ := hg.recover
  refine ⟨inputs U, outputs (U.map G), fun _ hb => descend hu hb, ?_⟩
  have hi := Submodule.finrank_mono (le_copies U)
  have ho := Submodule.finrank_mono (copies_le (U.map G))
  rw [dim_copies] at hi ho
  have he := dim_map_ker U G
  rw [inf_eq_right.mpr hk] at he
  omega

theorem Legal.lower (hg : Legal L G) (U : Submodule K V) (Z : Submodule K W)
    (hz : ∀ B ∈ L, U.map B ≤ Z) :
    Fintype.card J * finrank K U ≤
      Fintype.card J * finrank K Z + finrank K (LinearMap.ker G) := by
  have hh : (copies J U).map G ≤ copies J Z := by
    rintro _ ⟨x,hx,rfl⟩
    apply mem_copies.mpr
    intro i
    have he : (∑ j, Pi.single j (x j) : J → V) = x := Finset.univ_sum_single x
    rw [← he, map_sum, Finset.sum_apply]
    exact Z.sum_mem fun j _ => hz (coord G i j) (hg i j)
      ⟨x j, mem_copies.mp hx j, rfl⟩
  have hd := dim_map_ker (copies J U) G
  rw [← dim_copies, ← dim_copies, ← hd]
  exact Nat.add_le_add (Submodule.finrank_mono hh) (Submodule.finrank_mono inf_le_right)

end SubspaceLength.Linear.Maximum

/-! The maximum rank of a matrix of blocks. Once all such maxima
are divisible by the block count, the normalized maximum is attained
at every sufficiently large size. -/

namespace SubspaceLength.Linear.Maximum

open Module

/-- A superadditive integer rank function with bounded integral slopes
attains its largest slope eventually at every size. -/
theorem eventual_mul (r : ℕ → ℕ) (m : ℕ) (hdiv : ∀ q, q ∣ r q)
    (hbd : ∀ q, r q ≤ q*m) (hadd : ∀ p q, r p + r q ≤ r (p+q)) :
    ∃ h N : ℕ, ∀ p : ℕ, r p ≤ p*h ∧ (N ≤ p → r p = p*h) := by
  classical
  let D := fun k => ∃ a : ℕ, 0 < a ∧ r a = a*k
  let h := Nat.findGreatest D m
  have hd : D h := Nat.findGreatest_spec (P := D) (show r 1 ≤ m by simpa using hbd 1)
    ⟨1,Nat.one_pos,(one_mul _).symm⟩
  obtain ⟨a,ha,he⟩ := hd
  have htop (p k : ℕ) (hp : 0 < p) (hk : r p = p*k) : k ≤ h := by
    have hb := hbd p
    rw [hk] at hb
    exact Nat.le_findGreatest (P := D) (Nat.le_of_mul_le_mul_left hb hp) ⟨p,hp,hk⟩
  have hmany (b : ℕ) : a*b*h ≤ r (a*b) := by
    induction b with
    | zero => simp
    | succ b ih =>
      rw [Nat.mul_succ, Nat.add_mul]
      exact (Nat.add_le_add ih he.ge).trans (hadd _ _)
  refine ⟨h, a*h+1, fun p => ?_⟩
  by_cases hp : p = 0
  · subst p
    have hb := hbd 0
    simp only [zero_mul] at hb ⊢
    omega
  obtain ⟨k,hk⟩ := hdiv p
  have hle := htop p k (Nat.pos_of_ne_zero hp) hk
  refine ⟨hk.le.trans (Nat.mul_le_mul_left p hle), fun hp' => ?_⟩
  by_contra hne
  have hstep : k+1 ≤ h := by
    have hkh : k ≠ h := by rintro rfl; exact hne hk
    omega
  have hslack : r p + p ≤ p*h := by
    rw [hk, ← Nat.mul_succ]
    exact Nat.mul_le_mul_left p hstep
  have hr : a*(p/a)*h ≤ r p := by
    have hm := hadd (p%a) (a*(p/a))
    rw [Nat.mod_add_div] at hm
    exact (hmany _).trans ((Nat.le_add_left _ _).trans hm)
  have hmod := Nat.mul_le_mul_right h (Nat.mod_lt p ha).le
  have hsum := congrArg (fun x => x*h) (Nat.mod_add_div p a)
  change (p % a + a*(p/a))*h = p*h at hsum
  rw [Nat.add_mul] at hsum
  omega

variable {K V W : Type*} [Field K] [AddCommGroup V] [Module K V]
  [AddCommGroup W] [Module K W] [FiniteDimensional K V]
  {L : Submodule K (V →ₗ[K] W)} {q : ℕ} {J : Type} [Fintype J] [DecidableEq J]

omit [DecidableEq J] in
private theorem block_dimension :
    finrank K (J → V) = Fintype.card J * finrank K V := by
  rw [finrank_pi_fintype K (M := fun _ : J => V)]
  simp

/-- Maximum rank at a given block count, including size zero. -/
noncomputable def blockRank (L : Submodule K (V →ₗ[K] W)) (q : ℕ) : ℕ := by
  classical
  exact Nat.findGreatest (fun k => ∃ P : (Fin q → V) →ₗ[K] (Fin q → W),
    Legal L P ∧ finrank K (LinearMap.range P) = k) (q * finrank K V)

omit [FiniteDimensional K V] in
theorem blockRank_le (L : Submodule K (V →ₗ[K] W)) (q : ℕ) :
    blockRank L q ≤ q * finrank K V := by
  classical
  unfold blockRank
  exact Nat.findGreatest_le _

theorem finrank_le_blockRank {P : (Fin q → V) →ₗ[K] (Fin q → W)} (hp : Legal L P) :
    finrank K (LinearMap.range P) ≤ blockRank L q := by
  classical
  unfold blockRank
  apply Nat.le_findGreatest
  · simpa only [block_dimension, Fintype.card_fin] using P.finrank_range_le
  · exact ⟨P,hp,rfl⟩

omit [FiniteDimensional K V] in
theorem blockRank_attained (L : Submodule K (V →ₗ[K] W)) (q : ℕ) :
    ∃ P : (Fin q → V) →ₗ[K] (Fin q → W),
      Legal L P ∧ finrank K (LinearMap.range P) = blockRank L q := by
  classical
  unfold blockRank
  apply Nat.findGreatest_spec (P := fun k => ∃ P : (Fin q → V) →ₗ[K] (Fin q → W),
    Legal L P ∧ finrank K (LinearMap.range P) = k) (Nat.zero_le _)
  refine ⟨0, fun i j => L.zero_mem, ?_⟩
  rw [LinearMap.range_zero, finrank_bot]

private def relabel (K V : Type*) [Field K] [AddCommGroup V] [Module K V]
    {I J : Type} (e : J ≃ I) : (I → V) ≃ₗ[K] (J → V) where
  toFun x := x ∘ e
  invFun x := x ∘ e.symm
  left_inv x := by funext i; simp
  right_inv x := by funext i; simp
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private theorem rank_congr {A B C D : Type*} [AddCommGroup A] [Module K A]
    [AddCommGroup B] [Module K B] [AddCommGroup C] [Module K C]
    [AddCommGroup D] [Module K D] (e : A ≃ₗ[K] B) (f : C ≃ₗ[K] D)
    (P : B →ₗ[K] C) :
    finrank K (LinearMap.range (f.toLinearMap.comp (P.comp e.toLinearMap))) =
      finrank K (LinearMap.range P) := by
  rw [LinearMap.range_comp, LinearMap.range_comp_of_range_eq_top _ e.range,
    LinearEquiv.finrank_map_eq]

theorem finrank_le_blockRank_card {P : (J → V) →ₗ[K] (J → W)} (hp : Legal L P) :
    finrank K (LinearMap.range P) ≤ blockRank L (Fintype.card J) := by
  let e := Fintype.equivFin J
  rw [← rank_congr (relabel K V e) (relabel K W e.symm) P]
  apply finrank_le_blockRank
  intro i j
  convert hp (e.symm i) (e.symm j) using 1
  apply LinearMap.ext
  intro x
  change P ((Pi.single j x) ∘ e) (e.symm i) = P (Pi.single (e.symm j) x) (e.symm i)
  have hs : ((Pi.single j x) ∘ e) = Pi.single (e.symm j) x := by
    funext a
    simp [Pi.single_apply, Equiv.eq_symm_apply]
  rw [hs]

private def diagonal {I J : Type} (P : (I → V) →ₗ[K] (I → W))
    (Q : (J → V) →ₗ[K] (J → W)) : (I ⊕ J → V) →ₗ[K] (I ⊕ J → W) :=
  (LinearEquiv.sumArrowLequivProdArrow I J K W).symm.toLinearMap.comp
    ((P.prodMap Q).comp (LinearEquiv.sumArrowLequivProdArrow I J K V).toLinearMap)

omit [FiniteDimensional K V] [Fintype J] in
private theorem diagonal_legal {I : Type} [DecidableEq I]
    {P : (I → V) →ₗ[K] (I → W)} {Q : (J → V) →ₗ[K] (J → W)}
    (hp : Legal L P) (hq : Legal L Q) : Legal L (diagonal P Q) := by
  intro a b
  cases a <;> cases b
  · rename_i i j
    convert hp i j using 1
    apply LinearMap.ext
    intro x
    change P ((Pi.single (Sum.inl j : I ⊕ J) x) ∘ Sum.inl) i = P (Pi.single j x) i
    have he : ((Pi.single (Sum.inl j : I ⊕ J) x) ∘ Sum.inl) = Pi.single j x := by
      funext a; simp [Pi.single_apply]
    rw [he]
  · rename_i i j
    convert L.zero_mem using 1
    apply LinearMap.ext
    intro x
    change P ((Pi.single (Sum.inr j : I ⊕ J) x) ∘ Sum.inl) i = 0
    have he : ((Pi.single (Sum.inr j : I ⊕ J) x) ∘ Sum.inl) = (0 : I → V) := by
      funext a; simp
    rw [he, map_zero]; rfl
  · rename_i i j
    convert L.zero_mem using 1
    apply LinearMap.ext
    intro x
    change Q ((Pi.single (Sum.inl j : I ⊕ J) x) ∘ Sum.inr) i = 0
    have he : ((Pi.single (Sum.inl j : I ⊕ J) x) ∘ Sum.inr) = (0 : J → V) := by
      funext a; simp
    rw [he, map_zero]; rfl
  · rename_i i j
    convert hq i j using 1
    apply LinearMap.ext
    intro x
    change Q ((Pi.single (Sum.inr j : I ⊕ J) x) ∘ Sum.inr) i = Q (Pi.single j x) i
    have he : ((Pi.single (Sum.inr j : I ⊕ J) x) ∘ Sum.inr) = Pi.single j x := by
      funext a; simp [Pi.single_apply]
    rw [he]

theorem blockRank_add (L : Submodule K (V →ₗ[K] W)) (p q : ℕ) :
    blockRank L p + blockRank L q ≤ blockRank L (p+q) := by
  obtain ⟨P,hp,he⟩ := blockRank_attained L p
  obtain ⟨Q,hq,hf⟩ := blockRank_attained L q
  have hr := finrank_le_blockRank_card (diagonal_legal hp hq)
  rw [diagonal, rank_congr, Fintype.card_sum, Fintype.card_fin, Fintype.card_fin,
    LinearMap.range_prodMap, (Submodule.prodEquiv _ _).finrank_eq, finrank_prod, he, hf] at hr
  exact hr

theorem blockRank_eventual (L : Submodule K (V →ₗ[K] W))
    (hdiv : ∀ q, q ∣ blockRank L q) :
    ∃ h N : ℕ, ∀ q, blockRank L q ≤ q*h ∧ (N ≤ q → blockRank L q = q*h) :=
  eventual_mul (blockRank L) (finrank K V) hdiv (blockRank_le L) (blockRank_add L)

private def splitIndex (K V : Type*) [Field K] [AddCommGroup V] [Module K V]
    (I J : Type) : (I × J → V) ≃ₗ[K] (I → J → V) where
  toFun := Function.curry
  invFun := Function.uncurry
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

omit [FiniteDimensional K V] [Fintype J] in
private theorem flatten_legal {I : Type} [DecidableEq I]
    {P : (I → J → V) →ₗ[K] (I → J → W)} (hp : Legal (legalSpace L J) P) :
    Legal L ((splitIndex K W I J).symm.toLinearMap.comp
      (P.comp (splitIndex K V I J).toLinearMap)) := by
  rintro ⟨a,i⟩ ⟨b,j⟩
  have hm : Legal L (coord P a b) := hp a b
  convert hm i j using 1
  apply LinearMap.ext
  intro x
  change P (Function.curry (Pi.single (b,j) x)) a i = P (Pi.single b (Pi.single j x)) a i
  have he : Function.curry (Pi.single (b,j) x) = Pi.single b (Pi.single j x) := by
    funext c k
    by_cases h : c = b
    · subst c; simp [Function.curry, Pi.single_apply]
    · simp [Function.curry, h]
  rw [he]

/-- On regrouping an arbitrary block matrix with legal entries, its
rank bound is the maximum-slope inequality at the product of the sizes. -/
theorem maximal_of_top_rank {P : (J → V) →ₗ[K] (J → W)} {h : ℕ}
    (hp : Legal L P) (he : finrank K (LinearMap.range P) = Fintype.card J*h)
    (hmax : ∀ q, blockRank L q ≤ q*h) : Maximal (legalSpace L J) P := by
  refine ⟨hp,?_⟩
  intro I _ _ Q hq
  have hr := (finrank_le_blockRank_card (flatten_legal hq)).trans (hmax _)
  rw [rank_congr, Fintype.card_prod, Nat.mul_assoc, ← he] at hr
  have hP := congrArg (fun d => Fintype.card I*d) P.finrank_range_add_finrank_ker
  change Fintype.card I * (_ + _) = Fintype.card I * finrank K (J → V) at hP
  rw [Nat.mul_add] at hP
  have hQ := Q.finrank_range_add_finrank_ker
  rw [block_dimension] at hQ
  omega

end SubspaceLength.Linear.Maximum
