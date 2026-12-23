module

public import MatrixLength.Linear.Factors
public import MatrixLength.Linear.Normal
public import MatrixLength.Linear.Twists

@[expose] public section

/-! Simultaneous simplicity under a semilinear shift and a ring action
forces the linear span of every nonzero two-sided orbit to contain 1.
The proof constructs local identities directly, without extending the
base field or decomposing the regular module. -/

namespace SubspaceLength.Linear

open Module

variable {F R V : Type*} [Field F] [Ring R] [AddCommGroup V] [Module F V]
  {q : ℕ} {p : TwistData F q} {T : V →+ V}

namespace TwistSpan

variable (ρ : R →+* Module.End F V) (r : R)

private def I : Submodule F (Module.End F V) :=
  Submodule.span F (Set.range (fun ab : R × R => ρ (ab.1 * r * ab.2)))

variable {ρ r} {C D : Module.End F V}

private theorem basic (a b : R) : ρ (a*r*b) ∈ I ρ r :=
  Submodule.subset_span ⟨(a,b), rfl⟩

private theorem left (a : R) (hC : C ∈ I ρ r) : ρ a * C ∈ I ρ r := by
  unfold I at hC
  induction hC using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨⟨u,v⟩,rfl⟩ := hx
    change ρ a * ρ (u*r*v) ∈ _
    rw [← map_mul, ← mul_assoc, ← mul_assoc]
    exact basic _ _
  | zero => rw [mul_zero]; exact Submodule.zero_mem _
  | add _ _ _ _ h₁ h₂ => rw [mul_add]; exact Submodule.add_mem _ h₁ h₂
  | smul _ _ _ h => rw [mul_smul_comm]; exact Submodule.smul_mem _ _ h

private theorem product (hC : C ∈ I ρ r) (hD : D ∈ I ρ r) : C * D ∈ I ρ r := by
  unfold I at hC
  induction hC using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨⟨u,v⟩,rfl⟩ := hx
    exact left _ hD
  | zero => rw [zero_mul]; exact Submodule.zero_mem _
  | add _ _ _ _ h₁ h₂ => rw [add_mul]; exact Submodule.add_mem _ h₁ h₂
  | smul _ _ _ h => rw [smul_mul_assoc]; exact Submodule.smul_mem _ _ h

private theorem preserves {M : Submodule F V} (hM : ActionStable ρ M)
    (hC : C ∈ I ρ r) {x : V} (hx : x ∈ M) : C x ∈ M := by
  unfold I at hC
  induction hC using Submodule.span_induction with
  | mem a ha =>
    obtain ⟨⟨u,v⟩,rfl⟩ := ha
    exact hM _ _ hx
  | zero => exact M.zero_mem
  | add _ _ _ _ h₁ h₂ => exact M.add_mem h₁ h₂
  | smul _ _ _ h => exact M.smul_mem _ h

private theorem shift (h : Twisted p T) (hc : ∀ a x, T (ρ a x) = ρ a (T x))
    (hC : C ∈ I ρ r) : ∃ D ∈ I ρ r, ∀ x, D (T x) = T (C x) := by
  unfold I at hC
  induction hC using Submodule.span_induction with
  | mem a ha =>
    obtain ⟨⟨u,v⟩,rfl⟩ := ha
    exact ⟨_,basic u v,fun x => (hc _ x).symm⟩
  | zero => exact ⟨0,Submodule.zero_mem _,fun x => (map_zero T).symm⟩
  | add C D _ _ h₁ h₂ =>
    obtain ⟨C',hC',he⟩ := h₁
    obtain ⟨D',hD',hf⟩ := h₂
    refine ⟨C'+D',Submodule.add_mem _ hC' hD',fun x => ?_⟩
    rw [LinearMap.add_apply, LinearMap.add_apply, he, hf, map_add]
  | smul c C _ ih =>
    obtain ⟨C',hC',he⟩ := ih
    exact ⟨p.σ c • C',Submodule.smul_mem _ _ hC',fun x => by
      rw [LinearMap.smul_apply, LinearMap.smul_apply, he, h.scalar]⟩

private theorem separates (hc : ∀ a x, T (ρ a x) = ρ a (T x))
    (hirr : ∀ U : Submodule F V, ActionStable ρ U →
      (∀ x ∈ U, T x ∈ U) → U = ⊥ ∨ U = ⊤)
    (hr : ρ r ≠ 0) {x : V} (hx : ∀ b : R, ρ (r*b) x = 0) : x = 0 := by
  let M : Submodule F V := ⨅ b : R, LinearMap.ker (ρ (r*b))
  have mem (y : V) : y ∈ M ↔ ∀ b : R, ρ (r*b) y = 0 := by
    simp only [M, Submodule.mem_iInf, LinearMap.mem_ker]
  have stab : ActionStable ρ M := by
    intro a y hy
    apply (mem _).mpr
    intro b
    rw [← mul_apply_eq_comp, ← map_mul, mul_assoc]
    exact (mem y).mp hy _
  have closed (y : V) (hy : y ∈ M) : T y ∈ M := by
    apply (mem _).mpr
    intro b
    rw [← hc, (mem y).mp hy, map_zero]
  rcases hirr M stab closed with h | h
  · have hy := (mem x).mpr hx
    rwa [h, Submodule.mem_bot] at hy
  · exfalso
    apply hr
    apply LinearMap.ext
    intro y
    have hy := (mem y).mp (by rw [h]; exact Submodule.mem_top) 1
    rwa [mul_one] at hy

/-- A nonzero invariant subspace minimal for inclusion. -/
private theorem minimal [FiniteDimensional F V] (hr : ρ r ≠ 0) :
    ∃ M : Submodule F V, ActionStable ρ M ∧ M ≠ ⊥ ∧
      ∀ W ≤ M, ActionStable ρ W → W = ⊥ ∨ W = M := by
  classical
  let D := fun d : ℕ =>
    ∃ M : Submodule F V, ActionStable ρ M ∧ M ≠ ⊥ ∧ finrank F M = d
  have htop : (⊤ : Submodule F V) ≠ ⊥ := by
    intro he
    apply hr
    apply LinearMap.ext
    intro x
    have hx : ρ r x ∈ (⊤ : Submodule F V) := Submodule.mem_top
    rwa [he, Submodule.mem_bot] at hx
  have hex : ∃ d, D d := ⟨_,⊤,fun _ _ _ => Submodule.mem_top,htop,rfl⟩
  obtain ⟨M,hm,hne,hd⟩ := Nat.find_spec hex
  refine ⟨M,hm,hne,fun W hw hs => or_iff_not_imp_left.mpr fun hn => ?_⟩
  apply Submodule.eq_of_le_of_finrank_le hw
  rw [hd]
  exact Nat.find_min' hex ⟨W,hs,hn,rfl⟩

/-- On a minimal nonzero stable subspace, successively enforce the
identity on a finite set. The remaining corrections have image either
zero or the entire subspace at the next vector. -/
private theorem fixes_finite {M : Submodule F V} (hM : ActionStable ρ M)
    (hmin : ∀ W ≤ M, ActionStable ρ W → W = ⊥ ∨ W = M)
    (hsep : ∀ x : V, (∀ b : R, ρ (r*b) x = 0) → x = 0)
    (s : Finset V) (hs : ∀ x ∈ s, x ∈ M) :
    ∃ C ∈ I ρ r, ∀ x ∈ s, C x = x := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨0,Submodule.zero_mem _,by simp⟩
  | @insert x s _ ih =>
    obtain ⟨D,hD,hfix⟩ := ih (fun y hy => hs y (Finset.mem_insert_of_mem hy))
    let W : Submodule F V :=
      { carrier := {y | ∃ C ∈ I ρ r, (∀ z ∈ s, C z = 0) ∧ C x = y}
        zero_mem' := ⟨0,Submodule.zero_mem _,fun _ _ => rfl,rfl⟩
        add_mem' := by
          rintro _ _ ⟨C,hC,hz,rfl⟩ ⟨C',hC',hz',rfl⟩
          exact ⟨C+C',Submodule.add_mem _ hC hC',fun z h => by
            rw [LinearMap.add_apply, hz z h, hz' z h, zero_add],rfl⟩
        smul_mem' := by
          rintro c _ ⟨C,hC,hz,rfl⟩
          exact ⟨c • C,Submodule.smul_mem _ _ hC,fun z h => by
            rw [LinearMap.smul_apply, hz z h, smul_zero],rfl⟩ }
    have hx := hs x (Finset.mem_insert_self _ _)
    have hw : W ≤ M := by
      rintro _ ⟨C,hC,_,rfl⟩
      exact preserves hM hC hx
    have hstable : ActionStable ρ W := by
      rintro a _ ⟨C,hC,hz,rfl⟩
      exact ⟨ρ a*C,left _ hC,fun z h => by
        rw [mul_apply_eq_comp, hz z h, map_zero],rfl⟩
    rcases hmin W hw hstable with hb | ht
    · have he : D x = x := by
        apply sub_eq_zero.mp
        apply hsep
        intro b
        have hb' : ρ (r*b) ∈ I ρ r := by simpa using (basic (ρ := ρ) (r := r) 1 b)
        have hm : ρ (r*b) (D x-x) ∈ W := by
          refine ⟨ρ (r*b)*D-ρ (r*b),Submodule.sub_mem _ (left _ hD) hb',?_,?_⟩
          · intro z hz
            rw [LinearMap.sub_apply, mul_apply_eq_comp, hfix z hz, sub_self]
          · rw [LinearMap.sub_apply, mul_apply_eq_comp, map_sub]
        rwa [hb, Submodule.mem_bot] at hm
      exact ⟨D,hD,by simpa only [Finset.forall_mem_insert] using And.intro he hfix⟩
    · have hm : x-D x ∈ W := ht ▸ M.sub_mem hx (preserves hM hD hx)
      obtain ⟨C,hC,hz,he⟩ := hm
      refine ⟨D+C,Submodule.add_mem _ hD hC,?_⟩
      simp only [Finset.forall_mem_insert, LinearMap.add_apply]
      exact ⟨by rw [he,add_sub_cancel],fun z h => by rw [hfix z h,hz z h,add_zero]⟩

private def fixed (ρ : R →+* Module.End F V) (C : Module.End F V) :
    Submodule F V :=
  ⨅ a : R, LinearMap.ker (C * ρ a - ρ a)

private theorem fixed_iff {x : V} :
    x ∈ fixed ρ C ↔ ∀ a : R, C (ρ a x) = ρ a x := by
  simp only [fixed, Submodule.mem_iInf, LinearMap.mem_ker, LinearMap.sub_apply,
    mul_apply_eq_comp, sub_eq_zero]

private theorem stable (ρ : R →+* Module.End F V) (C : Module.End F V) :
    ActionStable ρ (fixed ρ C) := by
  intro a x hx
  apply fixed_iff.mpr
  intro b
  rw [← mul_apply_eq_comp (ρ b) (ρ a), ← map_mul]
  exact fixed_iff.mp hx _

private theorem fixed_apply {x : V} (hx : x ∈ fixed ρ C) : C x = x := by
  simpa using fixed_iff.mp hx 1

/-- Combine two local identities. The correction term is needed because
their images need not be disjoint. -/
private theorem combine (hC : C ∈ I ρ r) (hD : D ∈ I ρ r) :
    ∃ E ∈ I ρ r, fixed ρ C ≤ fixed ρ E ∧ fixed ρ D ≤ fixed ρ E := by
  refine ⟨C+D-C*D,Submodule.sub_mem _ (Submodule.add_mem _ hC hD) (product hC hD),?_,?_⟩
  · intro x hx
    apply fixed_iff.mpr
    intro a
    have hy := preserves (stable ρ C) hD (stable ρ C a x hx)
    rw [LinearMap.sub_apply, LinearMap.add_apply, mul_apply_eq_comp, fixed_apply hy,
      add_sub_cancel_right, fixed_iff.mp hx]
  · intro x hx
    apply fixed_iff.mpr
    intro a
    rw [LinearMap.sub_apply, LinearMap.add_apply, mul_apply_eq_comp,
      fixed_iff.mp hx, add_sub_cancel_left]

private theorem greatest [FiniteDimensional F V] (ρ : R →+* Module.End F V) (r : R) :
    ∃ C ∈ I ρ r, ∀ D ∈ I ρ r, fixed ρ D ≤ fixed ρ C := by
  classical
  let H := fun d : ℕ => ∃ C ∈ I ρ r, finrank F (fixed ρ C) = d
  obtain ⟨C,hC,hmax⟩ := Nat.findGreatest_spec (P := H)
    (Submodule.finrank_le (fixed ρ 0)) ⟨0,Submodule.zero_mem _,rfl⟩
  refine ⟨C,hC,fun D hD => ?_⟩
  obtain ⟨E,hE,hce,hde⟩ := combine hC hD
  have he : fixed ρ C = fixed ρ E := by
    apply Submodule.eq_of_le_of_finrank_le hce
    rw [hmax]
    exact Nat.le_findGreatest (P := H) (Submodule.finrank_le _) ⟨E,hE,rfl⟩
  exact hde.trans he.ge

end TwistSpan

open TwistSpan

/-- A nonzero element on a jointly simple twisted representation
generates the identity in the scalar span of its two-sided orbit.
Only semilinearity of the twisting operator is needed. -/
theorem Twisted.simple_span [FiniteDimensional F V] (h : Twisted p T)
    (ρ : R →+* Module.End F V) (hc : ∀ a x, T (ρ a x) = ρ a (T x))
    (hirr : ∀ U : Submodule F V, ActionStable ρ U →
      (∀ x ∈ U, T x ∈ U) → U = ⊥ ∨ U = ⊤)
    {r : R} (hr : ρ r ≠ 0) :
    (1 : Module.End F V) ∈ Submodule.span F
      (Set.range (fun ab : R × R => ρ (ab.1 * r * ab.2))) := by
  obtain ⟨M,hM,hne,hmin⟩ := minimal hr
  obtain ⟨s,hs⟩ := (Submodule.fg_iff_finiteDimensional M).mpr inferInstance
  obtain ⟨D,hD,hfix⟩ := fixes_finite hM hmin (fun _ => separates hc hirr hr) s
    (fun _ hx => hs ▸ Submodule.subset_span hx)
  have hmd : M ≤ fixed ρ D := by
    intro x hx
    apply fixed_iff.mpr
    intro a
    have hm : ρ a x ∈ Submodule.span F (s : Set V) := hs.symm ▸ hM a _ hx
    exact LinearMap.eqOn_span (f := D) (g := (1 : Module.End F V))
      (fun _ hy => hfix _ hy) hm
  obtain ⟨C,hC,hgreat⟩ := greatest ρ r
  have hclosed (x : V) (hx : x ∈ fixed ρ C) : T x ∈ fixed ρ C := by
    obtain ⟨E,hE,he⟩ := shift h hc hC
    apply hgreat E hE
    apply fixed_iff.mpr
    intro a
    rw [← hc, he, fixed_iff.mp hx]
  have ht : fixed ρ C = ⊤ := by
    apply (hirr _ (stable ρ C) hclosed).resolve_left
    intro he
    exact hne (eq_bot_iff.mpr (hmd.trans ((hgreat D hD).trans he.le)))
  have he : C = 1 := LinearMap.ext fun x => fixed_apply
    (show x ∈ fixed ρ C by rw [ht]; exact Submodule.mem_top)
  exact he ▸ hC

end SubspaceLength.Linear

/-! Jointly simple subquotients of a ring action and a commuting
semilinear cyclic shift. -/

namespace SubspaceLength.Linear
open Module

variable {F V R : Type*} [Field F] [Ring R] [AddCommGroup V] [Module F V]
  {q : ℕ} {p : TwistData F q} {T : V →+ V} {ρ : R →+* Module.End F V}
  {U W : Submodule F V}

namespace Twisted

/-- The semilinear map on the subquotient. -/
def induced (h : Twisted p T) (tU : ∀ x ∈ U, T x ∈ U) (tW : ∀ x ∈ W, T x ∈ W) :
    (U ⧸ W.comap U.subtype) →+ (U ⧸ W.comap U.subtype) :=
  let f : U →ₛₗ[p.σ] U :=
    { toFun := fun x => ⟨T x, tU _ x.property⟩
      map_add' := fun x y => Subtype.ext (map_add T (x : V) (y : V))
      map_smul' := fun c x => Subtype.ext (h.scalar c x) }
  ((W.comap U.subtype).mapQ (W.comap U.subtype) f (fun x hx => tW x hx)).toAddMonoidHom

theorem twist_induced (h : Twisted p T) (tU : ∀ x ∈ U, T x ∈ U)
    (tW : ∀ x ∈ W, T x ∈ W) : Twisted p (h.induced tU tW) := by
  let f : U → U := fun x => ⟨T x, tU _ x.property⟩
  constructor
  · rintro c ⟨x⟩
    change Submodule.Quotient.mk (f (c • x)) =
      Submodule.Quotient.mk (p := W.comap U.subtype) (p.σ c • f x)
    exact congrArg Submodule.Quotient.mk (Subtype.ext (h.scalar c x))
  · rintro ⟨x⟩
    have he (j : ℕ) :
        (h.induced tU tW)^[j] (Submodule.Quotient.mk x) =
          Submodule.Quotient.mk (f^[j] x) ∧ ((f^[j] x : U) : V) = T^[j] x := by
      induction j with
      | zero => exact ⟨rfl,rfl⟩
      | succ j ih =>
        rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
          Function.iterate_succ_apply', ih.1]
        exact ⟨rfl, congrArg T ih.2⟩
    refine (he q).1.trans ?_
    exact congrArg Submodule.Quotient.mk (Subtype.ext ((he q).2.trans (h.cycle x)) :
      f^[q] x = p.u • x)

private theorem commute_induced (h : Twisted p T) (hc : ∀ r x, T (ρ r x) = ρ r (T x))
    (hU : ActionStable ρ U) (hW : ActionStable ρ W)
    (tU : ∀ x ∈ U, T x ∈ U) (tW : ∀ x ∈ W, T x ∈ W) :
    ∀ r x, h.induced tU tW (factorAction hU hW r x) =
      factorAction hU hW r (h.induced tU tW x) := by
  rintro r ⟨x⟩
  have he : (⟨T (ρ r x),tU _ (hU r x x.property)⟩ : U) =
      ⟨ρ r (T x), hU r _ (tU x x.property)⟩ := Subtype.ext (hc r x)
  exact congrArg Submodule.Quotient.mk he

private theorem simple_induced (h : Twisted p T)
    (hU : ActionStable ρ U) (hW : ActionStable ρ W)
    (tU : ∀ x ∈ U, T x ∈ U) (tW : ∀ x ∈ W, T x ∈ W)
    (hWU : W ≤ U)
    (hmax : ∀ Y : Submodule F V, ActionStable ρ Y → (∀ x ∈ Y, T x ∈ Y) →
      W ≤ Y → Y < U → Y = W)
    (P : Submodule F (U ⧸ W.comap U.subtype)) (hP : ActionStable (factorAction hU hW) P)
    (tP : ∀ x ∈ P, h.induced tU tW x ∈ P) : P = ⊥ ∨ P = ⊤ := by
  let Q := W.comap U.subtype
  let Y := (P.comap Q.mkQ).map U.subtype
  have mem (x : U) : (x : V) ∈ Y ↔ Submodule.Quotient.mk x ∈ P := by
    constructor
    · rintro ⟨y,hy,he⟩
      have : y = x := Subtype.ext he
      subst y
      exact hy
    · intro hx
      exact ⟨x,hx,rfl⟩
  have hYU : Y ≤ U := by
    rintro _ ⟨x,_,rfl⟩
    exact x.property
  have hWY : W ≤ Y := by
    intro x hx
    let y : U := ⟨x,hWU hx⟩
    apply (mem y).mpr
    rw [(Submodule.Quotient.mk_eq_zero Q).mpr (show y ∈ Q from hx)]
    exact P.zero_mem
  have hY : ActionStable ρ Y := by
    intro a x hx
    let y : U := ⟨x,hYU hx⟩
    apply (mem ⟨ρ a x,hU a x y.property⟩).mpr
    exact hP a _ ((mem y).mp hx)
  have tY : ∀ x ∈ Y, T x ∈ Y := by
    intro x hx
    let y : U := ⟨x,hYU hx⟩
    apply (mem ⟨T x,tU x y.property⟩).mpr
    exact tP _ ((mem y).mp hx)
  rcases eq_or_lt_of_le hYU with he | hl
  · right
    apply top_unique
    rintro ⟨x⟩ _
    apply (mem x).mp
    rw [he]
    exact x.property
  · left
    apply eq_bot_iff.mpr
    rintro ⟨x⟩ hx
    have hm := (mem x).mpr hx
    rw [hmax Y hY tY hWY hl] at hm
    exact (Submodule.Quotient.mk_eq_zero Q).mpr hm

variable [FiniteDimensional F V]

/-- A maximal proper joint submodule gives a sandwich-full quotient. -/
theorem factor_sandwich (h : Twisted p T) (hc : ∀ r x, T (ρ r x) = ρ r (T x))
    (hU : ActionStable ρ U) (hW : ActionStable ρ W)
    (tU : ∀ x ∈ U, T x ∈ U) (tW : ∀ x ∈ W, T x ∈ W)
    (hWU : W ≤ U)
    (hmax : ∀ Y : Submodule F V, ActionStable ρ Y → (∀ x ∈ Y, T x ∈ Y) →
      W ≤ Y → Y < U → Y = W) :
    SandwichFull (factorAction hU hW) :=
  fun _ hr => (h.twist_induced tU tW).simple_span _
    (h.commute_induced hc hU hW tU tW) (h.simple_induced hU hW tU tW hWU hmax) hr

/-- Every nonzero joint submodule has a maximal proper joint
submodule. The difference of dimensions is a positive multiple of q. -/
theorem maximal_joint (h : Twisted p T) (ρ : R →+* Module.End F V)
    (tU : ∀ x ∈ U, T x ∈ U) (hne : U ≠ ⊥) :
    ∃ W : Submodule F V, ActionStable ρ W ∧ (∀ x ∈ W, T x ∈ W) ∧ W < U ∧
      q ∣ finrank F (U ⧸ W.comap U.subtype) ∧
      (∀ Y : Submodule F V, ActionStable ρ Y → (∀ x ∈ Y, T x ∈ Y) →
        W ≤ Y → Y < U → Y = W) := by
  classical
  let D := fun d : ℕ =>
    ∃ Y : Submodule F V, ActionStable ρ Y ∧ (∀ x ∈ Y, T x ∈ Y) ∧ Y < U ∧ finrank F Y = d
  have hbot : ActionStable ρ ⊥ := by
    intro a x hx
    rw [Submodule.mem_bot] at hx ⊢
    rw [hx,map_zero]
  have tbot : ∀ x ∈ (⊥ : Submodule F V), T x ∈ (⊥ : Submodule F V) := by
    intro x hx
    rw [Submodule.mem_bot] at hx ⊢
    rw [hx,map_zero]
  obtain ⟨W,hw,tw,hlt,he⟩ := Nat.findGreatest_spec (P := D)
    (Submodule.finrank_le (⊥ : Submodule F V)) ⟨⊥,hbot,tbot,bot_lt_iff_ne_bot.mpr hne,rfl⟩
  refine ⟨W,hw,tw,hlt,(h.twist_induced tU tw).dvd,fun Y hy ty hwy hyu => ?_⟩
  symm
  apply Submodule.eq_of_le_of_finrank_le hwy
  rw [he]
  exact Nat.le_findGreatest (P := D) (Submodule.finrank_le Y) ⟨Y,hy,ty,hyu,rfl⟩

end Twisted
end SubspaceLength.Linear

namespace SubspaceLength.Linear

open Module
open scoped Pointwise

variable {K Ω R V ι : Type*} [Field K] [Field Ω] [Ring R]
  [AddCommGroup V] [Module Ω V] {n g : ℕ}
  {A : ι → Mat K n} {a : ι → R} {ρ : R →+* Module.End Ω V}
  {U W : Submodule Ω V}

private def Compatible (U W : Submodule Ω V) (T : Module.End Ω V)
    (F : Module.End Ω (U ⧸ W.comap U.subtype)) : Prop :=
  ∀ x : U, ∃ y : U, T x = (y : V) ∧
    F (Submodule.Quotient.mk x) = Submodule.Quotient.mk y

namespace Compatible

variable {T T' : Module.End Ω V} {F F' : Module.End Ω (U ⧸ W.comap U.subtype)}

private theorem action (hU : ActionStable ρ U) (hW : ActionStable ρ W) (r : R) :
    Compatible U W (ρ r) (factorAction hU hW r) :=
  fun x => ⟨⟨ρ r x, hU r x x.property⟩, rfl, rfl⟩

private theorem unique (h : Compatible U W T F) (h' : Compatible U W T F') : F = F' := by
  apply LinearMap.ext
  rintro ⟨x⟩
  obtain ⟨y, hy, he⟩ := h x
  obtain ⟨z, hz, he'⟩ := h' x
  have : y = z := Subtype.ext (hy.symm.trans hz)
  exact he.trans ((congrArg Submodule.Quotient.mk this).trans he'.symm)

private theorem one (U W : Submodule Ω V) : Compatible U W 1 1 :=
  fun x => ⟨x, rfl, rfl⟩

private theorem smul (h : Compatible U W T F) (c : Ω) : Compatible U W (c • T) (c • F) := by
  intro x
  obtain ⟨y, hy, he⟩ := h x
  refine ⟨c • y, ?_, ?_⟩
  · exact congrArg (fun v : V => c • v) hy
  · exact congrArg (fun v : U ⧸ W.comap U.subtype => c • v) he

private theorem add (h : Compatible U W T F) (h' : Compatible U W T' F') :
    Compatible U W (T + T') (F + F') := by
  intro x
  obtain ⟨y, hy, he⟩ := h x
  obtain ⟨z, hz, he'⟩ := h' x
  exact ⟨y + z, congrArg₂ (· + ·) hy hz, congrArg₂ (· + ·) he he'⟩

private theorem mul (h : Compatible U W T F) (h' : Compatible U W T' F') :
    Compatible U W (T * T') (F * F') := by
  intro x
  obtain ⟨y, hy, he⟩ := h' x
  obtain ⟨z, hz, he'⟩ := h y
  exact ⟨z, (congrArg T hy).trans hz, (congrArg F he).trans he'⟩

end Compatible

/-- Generation of the image in the ambient action passes to every subquotient. -/
theorem factorAction_mem_adjoin (hU : ActionStable ρ U) (hW : ActionStable ρ W)
    (hgen : ∀ r : R, ρ r ∈ Algebra.adjoin Ω (Set.range (ρ ∘ a))) (r : R) :
    factorAction hU hW r ∈ Algebra.adjoin Ω (Set.range (factorAction hU hW ∘ a)) := by
  let D := Algebra.adjoin Ω (Set.range (factorAction hU hW ∘ a))
  have hex : ∃ F ∈ D, Compatible U W (ρ r) F := by
    refine Algebra.adjoin_induction (p := fun T _ => ∃ F ∈ D, Compatible U W T F)
      ?_ ?_ ?_ ?_ (hgen r)
    · rintro _ ⟨i, rfl⟩
      exact ⟨_, Algebra.subset_adjoin (Set.mem_range_self i), Compatible.action hU hW (a i)⟩
    · intro c
      refine ⟨_, D.algebraMap_mem c, ?_⟩
      rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one]
      exact (Compatible.one U W).smul c
    · rintro T T' _ _ ⟨F, hf, hc⟩ ⟨F', hf', hc'⟩
      exact ⟨_, D.add_mem hf hf', hc.add hc'⟩
    · rintro T T' _ _ ⟨F, hf, hc⟩ ⟨F', hf', hc'⟩
      exact ⟨_, D.mul_mem hf hf', hc.mul hc'⟩
  obtain ⟨F, hf, hc⟩ := hex
  exact hc.unique (Compatible.action hU hW r) ▸ hf

variable [FiniteDimensional Ω V]

/-- Matrix coordinates for the induced ring action. -/
noncomputable def factorMatrix (hU : ActionStable ρ U) (hW : ActionStable ρ W) :
    R →+* Mat Ω (finrank Ω (U ⧸ W.comap U.subtype)) :=
  (LinearMap.toMatrixAlgEquiv (Module.finBasis Ω (U ⧸ W.comap U.subtype))).toRingEquiv.toRingHom.comp
    (factorAction hU hW)

variable [IsAlgClosed Ω]

theorem factorMatrix_span (hU : ActionStable ρ U) (hW : ActionStable ρ W) (hWU : W ≤ U)
    (hmax : ∀ Y : Submodule Ω V, ActionStable ρ Y → W ≤ Y → Y < U → Y = W) :
    Submodule.span Ω (Set.range (factorMatrix hU hW)) = ⊤ := by
  let e := LinearMap.toMatrixAlgEquiv (Module.finBasis Ω (U ⧸ W.comap U.subtype))
  have hm := congrArg (Submodule.map e.toLinearMap) (factorAction_span hU hW hWU hmax)
  rw [Submodule.map_span, ← Set.range_comp, Submodule.map_top,
    LinearMap.range_eq_top.mpr (show Function.Surjective e.toLinearMap from e.surjective)] at hm
  exact hm

theorem factorMatrix_generates
    (hgen : ∀ r : R, ρ r ∈ Algebra.adjoin Ω (Set.range (ρ ∘ a)))
    (hU : ActionStable ρ U) (hW : ActionStable ρ W) (hWU : W ≤ U)
    (hmax : ∀ Y : Submodule Ω V, ActionStable ρ Y → W ≤ Y → Y < U → Y = W) :
    Generates (Normal.letters (factorMatrix hU hW ∘ a)) := by
  let e := LinearMap.toMatrixAlgEquiv (Module.finBasis Ω (U ⧸ W.comap U.subtype))
  let D := Algebra.adjoin Ω (Set.range (factorMatrix hU hW ∘ a))
  have hle : Algebra.adjoin Ω (Set.range (factorAction hU hW ∘ a)) ≤ D.comap e.toAlgHom := by
    apply Algebra.adjoin_le_iff.mpr
    rintro _ ⟨i, rfl⟩
    exact Algebra.subset_adjoin (s := Set.range (factorMatrix hU hW ∘ a)) (Set.mem_range_self i)
  have hp : Submodule.span Ω (Set.range (factorMatrix hU hW)) ≤ D.toSubmodule := by
    apply Submodule.span_le.mpr
    rintro _ ⟨r, rfl⟩
    exact hle (factorAction_mem_adjoin hU hW hgen r)
  rw [factorMatrix_span hU hW hWU hmax] at hp
  apply (generates_span_insert_one_iff_adjoin_eq_top _).mpr
  exact top_unique fun _ _ => hp Submodule.mem_top

end SubspaceLength.Linear
