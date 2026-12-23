module

public import MatrixLength.Linear.Cuts
public import MatrixLength.Linear.Simple

@[expose] public section

/-! The left action on the block vectors commutes both with pencils
of right multiplications and with the semilinear cyclic shift. -/

namespace SubspaceLength.Linear
open Module Maximum TensorProduct
noncomputable section

variable {K F V : Type*} [Field K] [Field F] [Algebra K F] [AddCommGroup V]
  [Module F V] [Module K V] [IsScalarTower K F V] {J Λ : Type} {n q : ℕ}

def copiesAction (K F V : Type*) [Field K] [Field F] [Algebra K F] [AddCommGroup V]
    [Module F V] [Module K V] [IsScalarTower K F V] (J : Type) :
    Module.End F V →ₐ[K] Module.End F (J → V) where
  toFun := mapCopies J
  map_zero' := rfl
  map_add' _ _ := rfl
  map_one' := rfl
  map_mul' _ _ := rfl
  commutes' c := by
    apply LinearMap.ext
    intro x
    funext i
    rfl

def leftAction (F : Type*) [Field F] [Algebra K F] (J : Type) :
    Mat K n →ₐ[K] Module.End F (J → F ⊗[K] Mat K n) :=
  (copiesAction K F _ J).comp
    ((Module.End.baseChangeHom K F _).comp (Algebra.lmul K _))

theorem leftAction_apply (a : Mat K n) (x : J → F ⊗[K] Mat K n) (i : J) :
    leftAction F J a x i = (LinearMap.mulLeft K a).baseChange F (x i) := rfl

theorem leftAction_mem {P R : Submodule K (Mat K n)} {a : Mat K n}
    (ha : ∀ m ∈ P, a*m ∈ R) {x : J → F ⊗[K] Mat K n} (hx : x ∈ extCopies F J P) :
    leftAction F J a x ∈ extCopies F J R := by
  have h : P.map (LinearMap.mulLeft K a) ≤ R := by
    rintro _ ⟨m,hm,rfl⟩
    exact ha m hm
  exact mem_copies.mpr fun j => map_extend_le F h ⟨x j,mem_copies.mp hx j,rfl⟩

theorem leftAction_blow [Fintype Λ] [Fintype J] (A : Λ → Mat K n)
    (y : Λ × J × J → F) (a : Mat K n) (x : J → F ⊗[K] Mat K n) :
    leftAction F J a (blow (fun l => LinearMap.mulRight K (A l)) y x) =
      blow (fun l => LinearMap.mulRight K (A l)) y (leftAction F J a x) := by
  funext i
  rw [leftAction_apply, blow_apply, blow_apply, map_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro l _
  rw [leftAction_apply, map_smul]
  have he : (LinearMap.mulLeft K a).comp (LinearMap.mulRight K (A l)) =
      (LinearMap.mulRight K (A l)).comp (LinearMap.mulLeft K a) :=
    LinearMap.ext fun m => (mul_assoc a m (A l)).symm
  rw [← LinearMap.comp_apply, ← LinearMap.baseChange_comp, he,
    LinearMap.baseChange_comp, LinearMap.comp_apply]

namespace Shift

theorem tensorShift_left (a : Mat K n) (x : Fin q → FieldOf K Λ q ⊗[K] Mat K n) :
    tensorShift K Λ q _ (leftAction (FieldOf K Λ q) (Fin q) a x) =
      leftAction (FieldOf K Λ q) (Fin q) a (tensorShift K Λ q _ x) := by
  funext i
  rw [tensorShift_apply, leftAction_apply, leftAction_apply, tensorShift_apply,
    tensor_natural, map_smul]

theorem tensorShift_mem {P : Submodule K (Mat K n)}
    {x : Fin q → FieldOf K Λ q ⊗[K] Mat K n}
    (hx : x ∈ extCopies (FieldOf K Λ q) (Fin q) P) :
    tensorShift K Λ q _ x ∈ extCopies (FieldOf K Λ q) (Fin q) P := by
  apply mem_copies.mpr
  intro i
  rw [tensorShift_apply]
  apply Submodule.smul_mem
  obtain ⟨v,hv⟩ := mem_copies.mp hx (turn i)
  exact ⟨_, (tensor_natural P.subtype v).symm.trans (congrArg (tensorMap K Λ q _) hv)⟩

end Shift
end
end SubspaceLength.Linear

/-! A presentation of a subquotient by representatives in W.
The projection is only required to commute with the shift on W + D. -/

namespace SubspaceLength.Linear
open Module
noncomputable section

variable {F H Λ : Type*} [Field F] [AddCommGroup H] [Module F H]
  {W D : Submodule F H} {T : H →+ H} {q : ℕ} {p : TwistData F q}

abbrev Slice (W D : Submodule F H) := W ⧸ D.comap W.subtype

structure Presents (W D : Submodule F H) (π : H →ₗ[F] Slice W D) : Prop where
  repr : ∀ x : W, π x = Submodule.Quotient.mk x
  zero : ∀ x ∈ D, π x = 0

theorem exists_presents (W D : Submodule F H) : ∃ π, Presents W D π := by
  let j : Slice W D →ₗ[F] H ⧸ D :=
    (D.comap W.subtype).mapQ D W.subtype le_rfl
  have hj : LinearMap.ker j = ⊥ := by
    rw [eq_bot_iff]
    rintro ⟨x⟩ hx
    change D.mkQ (x : H) = 0 at hx
    change Submodule.Quotient.mk x = (0 : Slice W D)
    exact (Submodule.Quotient.mk_eq_zero _).mpr ((Submodule.Quotient.mk_eq_zero D).mp hx)
  obtain ⟨l,hl⟩ := j.exists_leftInverse_of_injective hj
  refine ⟨l.comp D.mkQ,fun x => LinearMap.congr_fun hl (Submodule.Quotient.mk x),?_⟩
  intro x hx
  rw [LinearMap.comp_apply, Submodule.mkQ_apply, (Submodule.Quotient.mk_eq_zero D).mpr hx, map_zero]

theorem dim_slice [FiniteDimensional F H] (W D : Submodule F H) :
    finrank F (Slice W D) + finrank F ↥(W ⊓ D) = finrank F W := by
  have he := (Submodule.equivMapOfInjective W.subtype W.subtype_injective
    (D.comap W.subtype)).finrank_eq
  rw [Submodule.map_comap_subtype] at he
  rw [← he]
  exact Submodule.finrank_quotient_add_finrank _

namespace Presents
variable {π : H →ₗ[F] Slice W D} (h : Presents W D π)
include h

theorem ker_iff {x : H} (hx : x ∈ W) : π x = 0 ↔ x ∈ D := by
  rw [h.repr ⟨x,hx⟩]
  exact Submodule.Quotient.mk_eq_zero _

theorem project_shift (ht : Twisted p T)
    (hw : ∀ x ∈ W, T x ∈ W) (hd : ∀ x ∈ D, T x ∈ D)
    {x : H} (hx : x ∈ W ⊔ D) :
    ht.induced hw hd (π x) = π (T x) := by
  obtain ⟨w,hw',d,hd',rfl⟩ := Submodule.mem_sup.mp hx
  rw [map_add, h.zero d hd', add_zero, map_add T, map_add π, h.zero _ (hd d hd'), add_zero,
    h.repr ⟨w,hw'⟩, h.repr ⟨T w,hw w hw'⟩]
  rfl

theorem action (L : Λ → Module.End F H)
    (hk : ∀ a x, x ∈ W → x ∈ D → L a x ∈ D) :
    ∃ B : Λ → Module.End F (Slice W D), ∀ a x, x ∈ W → B a (π x) = π (L a x) := by
  let f (a : Λ) := π.comp ((L a).comp W.subtype)
  have hf (a : Λ) : D.comap W.subtype ≤ LinearMap.ker (f a) :=
    fun x hx => h.zero _ (hk a x x.property hx)
  refine ⟨fun a => (D.comap W.subtype).liftQ (f a) (hf a),?_⟩
  intro a x hx
  rw [h.repr ⟨x,hx⟩]
  rfl

theorem commute (ht : Twisted p T)
    (hw : ∀ x ∈ W, T x ∈ W) (hd : ∀ x ∈ D, T x ∈ D)
    {L : Λ → Module.End F H} {B : Λ → Module.End F (Slice W D)}
    (hb : ∀ a x, x ∈ W → B a (π x) = π (L a x))
    (hc : ∀ a x, T (L a x) = L a (T x)) (hl : ∀ a x, x ∈ W → L a x ∈ W ⊔ D) :
    ∀ a x, ht.induced hw hd (B a x) = B a (ht.induced hw hd x) := by
  rintro a ⟨x⟩
  change ht.induced hw hd (B a (Submodule.Quotient.mk x)) =
    B a (ht.induced hw hd (Submodule.Quotient.mk x))
  rw [← h.repr x, hb a x x.property, h.project_shift ht hw hd (hl a x x.property),
    h.project_shift ht hw hd (Submodule.mem_sup_left x.property), hc, hb a _ (hw _ x.property)]

end Presents
end
end SubspaceLength.Linear

namespace SubspaceLength.Linear
open Module Maximum TensorProduct
open scoped Pointwise

variable {K F : Type*} [Field K] [Field F] [Algebra K F] {J Λ : Type} [Fintype J]
  [Fintype Λ] {n i k s t : ℕ} {S : Submodule K (Mat K n)} {A : Λ → Mat K n}
  {X U W V Z : ℕ → Submodule K (Mat K n)} {y : Λ × J × J → F}

noncomputable abbrev rightBlow (A : Λ → Mat K n) (y : Λ × J × J → F) :=
  blow (fun l => LinearMap.mulRight K (A l)) y

namespace LeastChain

variable (h : LeastChain S X U W V Z i k s)
include h

theorem slice_data (ha : ∀ l, A l ∈ S) (hi : Function.Injective (rightBlow A y))
    (hr : CutDimension S (X i) (X (s+1)) (rightBlow A y)) :
    let D := (extCopies F J (X (s+1))).map (rightBlow A y)
    let P := extCopies F J (W s)
    finrank F (Slice P D) = minCutRank S X i s * Fintype.card J ∧
    (∀ a x, x ∈ P → x ∈ D → leftAction F J (A a) x ∈ D) ∧
    (∀ a x, x ∈ P → leftAction F J (A a) x ∈ P ⊔ D) := by
  intro D P
  have ho : OptimalCut S (X i) (X (s+1)) (U s) (W s) := h.large_optimal (t := 0) (by omega)
  have he : P ⊓ D = (extCopies F J (U s)).map (rightBlow A y) :=
    (ho.exact_blow h.greatest.one ha hi hr).2
  refine ⟨?_,?_,?_⟩
  · have hd := dim_slice P D
    rw [he, ← (Submodule.equivMapOfInjective _ hi _).finrank_eq, dim_extCopies,
      show finrank F P = _ from dim_extCopies F J (W s)] at hd
    rw [← h.greatest.rank_eq s, Nat.mul_comm, Nat.mul_sub]
    omega
  · intro a x hx hx'
    have hm : x ∈ P ⊓ D := ⟨hx,hx'⟩
    rw [he] at hm
    obtain ⟨u,hu,rfl⟩ := hm
    have hL : leftAction F J (A a) u ∈ extCopies F J (X (s+1)) :=
      leftAction_mem (fun _ hm => (h.greatest.cut (s+1)).inside
        (h.greatest.step_U h.start (Submodule.mul_mem_mul (ha a) hm))) hu
    exact ⟨_, hL, (leftAction_blow A y (A a) u).symm⟩
  · intro a x hx
    have hL : leftAction F J (A a) x ∈ extCopies F J (W (s+1)) :=
      leftAction_mem (fun _ hm => h.greatest.step_W h.start
        (Submodule.mul_mem_mul (ha a) hm)) hx
    rw [((h.greatest.cut (s+1)).toOptimalCut.exact_blow h.greatest.one ha hi hr).1] at hL
    exact sup_le_sup (extCopies_mono F J ho.lower)
      (Submodule.map_mono (extCopies_mono F J (h.greatest.cut (s+1)).inside)) hL

end LeastChain
end SubspaceLength.Linear

namespace SubspaceLength.Linear
open Module

universe u v
variable {K : Type u} [Field K] {F H : Type*} [Field F] [Algebra K F]
  [AddCommGroup H] [Module F H] {Λ : Type} {n g q d : ℕ}

/-- At each letter one may subtract any correction in the prescribed
space R, as long as the next representative belongs to Z. -/
def CorrectedZero (L : Λ → Module.End F H) (C Z R D : Submodule F H)
    (f : List Λ →₀ K) : Prop :=
  ∀ z : List Λ → H, z [] ∈ C → (∀ w, z w ∈ Z) →
    (∀ a w, L a (z w) - z (a :: w) ∈ R) →
    (∑ w ∈ f.support, algebraMap K F (f w) • z w) ∈ D

theorem Presents.corrected_zero {L : Λ → Module.End F H}
    {W D C Z R E : Submodule F H} {π : H →ₗ[F] Slice W D}
    {f : List Λ →₀ K} {B : Λ → Module.End F (Slice W D)}
    (h : Presents W D π) (hz : Z ≤ W) (hr : R ≤ D) (he : Z ⊓ D ≤ E)
    (hb : ∀ a x, x ∈ W → B a (π x) = π (L a x))
    (hf : ∀ x ∈ C, (∑ w ∈ f.support, algebraMap K F (f w) • (w.map B).prod) (π x) = 0) :
    CorrectedZero L C Z R E f := by
  intro z hc hZ hR
  have hw (w : List Λ) : π (z w) = (w.map B).prod (π (z [])) := by
    induction w with
    | nil => rfl
    | cons a w ih =>
      have ha := h.zero _ (hr (hR a w))
      rw [map_sub, sub_eq_zero, ← hb a _ (hz (hZ w)), ih] at ha
      exact ha.symm
  have hs := hf (z []) hc
  rw [LinearMap.sum_apply] at hs
  have hsum : (∑ w ∈ f.support, algebraMap K F (f w) • z w) ∈ Z :=
    Z.sum_mem fun w _ => Z.smul_mem _ (hZ w)
  refine he ⟨hsum,(h.ker_iff (hz hsum)).mp ?_⟩
  rw [map_sum, ← hs]
  apply Finset.sum_congr rfl
  intro w _
  rw [map_smul, LinearMap.smul_apply, hw w]

section

end
end SubspaceLength.Linear

/-! Representatives of arbitrary words, using a complement of the
smaller input in the larger input at a single step of the chain. -/
namespace SubspaceLength.Linear
open Module Maximum TensorProduct
open scoped Pointwise

variable {K F H : Type*} [Field K] [Field F] [Algebra K F]
  [AddCommGroup H] [Module F H] {J Λ : Type}

theorem exists_corrections {L : Λ → Module.End F H} {Z R : Submodule F H}
    (hl : ∀ a x, x ∈ Z → L a x ∈ Z ⊔ R) {x : H} (hx : x ∈ Z) :
    ∃ z : List Λ → H, z [] = x ∧ (∀ w, z w ∈ Z) ∧
      ∀ a w, L a (z w) - z (a :: w) ∈ R := by
  have hh (a : Λ) (u : Z) : ∃ v : Z, L a u - v.val ∈ R := by
    obtain ⟨v,hv,r,hr,hvr⟩ := Submodule.mem_sup.mp (hl a u u.property)
    exact ⟨⟨v,hv⟩,by rw [← hvr, add_sub_cancel_left]; exact hr⟩
  choose step hstep using hh
  let z (w : List Λ) := w.foldr step (⟨x,hx⟩ : Z)
  exact ⟨fun w => (z w).val,rfl,fun w => (z w).property,fun a w => hstep a (z w)⟩

theorem Maximum.copies_sup (J : Type) (P Q : Submodule F H) :
    copies J (P ⊔ Q) = copies J P ⊔ copies J Q := by
  refine le_antisymm ?_ (sup_le ?_ ?_)
  · intro x hx
    choose v hv w hw he using fun i => Submodule.mem_sup.mp (mem_copies.mp hx i)
    exact Submodule.mem_sup.mpr ⟨v,mem_copies.mpr hv,w,mem_copies.mpr hw,funext he⟩
  · exact fun _ hx => mem_copies.mpr fun i => Submodule.mem_sup_left (mem_copies.mp hx i)
  · exact fun _ hx => mem_copies.mpr fun i => Submodule.mem_sup_right (mem_copies.mp hx i)

variable [Fintype J] [Fintype Λ] {n i k s t : ℕ} {S C : Submodule K (Mat K n)}
  {A : Λ → Mat K n} {X U W V Z : ℕ → Submodule K (Mat K n)} {y : Λ × J × J → F}

theorem LeastChain.corrections (h : LeastChain S X U W V Z i k s)
    (ht : t < s-k+1) (hC : V t ⊔ C = V (t+1)) (ha : ∀ l, A l ∈ S)
    (hi : Function.Injective (rightBlow A y))
    (hr : CutDimension S (X i) (X (s+1)) (rightBlow A y))
    {x : J → F ⊗[K] Mat K n} (hx : x ∈ extCopies F J (X 0)) :
    ∃ z : List Λ → J → F ⊗[K] Mat K n, z [] = x ∧ (∀ w, z w ∈ extCopies F J (Z t)) ∧
      ∀ a w, leftAction F J (A a) (z w) - z (a :: w) ∈
        (extCopies F J C).map (rightBlow A y) := by
  have hz : X 0 ≤ Z t := (h.greatest.mono_X (Nat.zero_le i)).trans (h.cover_Z t)
  refine exists_corrections (L := fun a => leftAction F J (A a)) ?_ (extCopies_mono F J hz hx)
  intro a v hv
  have hl : leftAction F J (A a) v ∈ extCopies F J (Z (t+1)) :=
    leftAction_mem (fun _ hm => h.step_Z ht (Submodule.mul_mem_mul (ha a) hm)) hv
  have h₀ := ((h.optimal ht.le).exact_blow h.greatest.one ha hi hr).1
  have h₁ := ((h.optimal (show t+1 ≤ s-k+1 from ht)).exact_blow h.greatest.one ha hi hr).1
  have hsup : extCopies F J (V (t+1)) = extCopies F J (V t) ⊔ extCopies F J C := by
    rw [← hC, extCopies, Submodule.baseChange_sup, copies_sup]
  rw [h₁, hsup, Submodule.map_sup, ← sup_assoc, ← h₀] at hl
  exact hl

end SubspaceLength.Linear

/-! Conditions on a block substitution at a single step. -/

namespace SubspaceLength.Linear
open Module Maximum

variable {K : Type*} [Field K] {n : ℕ} {Λ J : Type}

structure RegularBlock (V V' Z : Submodule K (Mat K n))
    (T : Module.End K (J → Mat K n)) : Prop where
  inj : Function.Injective T
  reflects : ∀ u ∈ copies J V', T u ∈ copies J Z → u ∈ copies J V

def BlockZero (A : Λ → Mat K n) (P Z C V : Submodule K (Mat K n))
    (f : List Λ →₀ K) (T : Module.End K (J → Mat K n)) : Prop :=
  CorrectedZero (fun a => mapCopies J (LinearMap.mulLeft K (A a))) (copies J P)
    (copies J Z) ((copies J C).map T) ((copies J V).map T) f

end SubspaceLength.Linear

namespace SubspaceLength.Linear.LeastChain
open Module Maximum
open scoped Pointwise

variable {K : Type*} [Field K] {n i k s t g : ℕ}
  {S : Submodule K (Mat K n)} {X U W V Z : ℕ → Submodule K (Mat K n)}

theorem slice_eq (h : LeastChain S X U W V Z i k s) (ht : t < s-k+1) :
    finrank K (Slice (Z (t+1)) (Z t)) = finrank K (Slice (V (t+1)) (V t)) := by
  have hv := dim_slice (V (t+1)) (V t)
  have hz := dim_slice (Z (t+1)) (Z t)
  rw [inf_eq_right.mpr (h.mono_V (Nat.le_succ t))] at hv
  rw [inf_eq_right.mpr (h.mono_Z (Nat.le_succ t))] at hz
  have hi := h.equal_increments ht
  omega

end SubspaceLength.Linear.LeastChain
