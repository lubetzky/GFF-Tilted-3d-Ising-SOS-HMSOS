-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.WitnessEndpointBareVacuumContraction
public import TiltedIsing.Impl.Transfer.WitnessEndpointBarePhysicalDatum
import all TiltedIsing.Impl.Transfer.WitnessEndpointBareUnitContraction
import TiltedIsing.Impl.RG.JetKernelFiniteVolumeBBFInputTransport
import Mathlib.Tactic

/-! # Unit-coordinate transport of the signed endpoint vacuum term -/

public section

namespace TiltedIsing.Impl.Transfer

open RG Grassmann Lozenge
open scoped Classical

local notation "Q[" Γ "]" => (ℤ × ℤ) ⧸ Γ

set_option backward.isDefEq.respectTransparency false in
/-- In the vacuum sector the complete incoming field factors and inverse
Gram factors are the whole rescaling of the signed physical contraction.
The zero-length outgoing word contributes one (the proof of Lemma 5.47 [`lem:one-insertion-rg`]). -/
theorem witnessEndpoint_bareVacuumContraction_unit
    {X : Type*} {r : ℕ} (a : SourceRGVacuumColorDatum (r + 1))
    (g : JetLeg × X → JetLeg × X → ℂ)
    (K : (i : Fin (r + 1)) → (Fin (a.family.words i).length → JetLeg) →
      (Fin (a.family.words i).length → X) → ℂ)
    (M : Fin (r + 1) → ℂ) (hM : ∀ i, M i ≠ 0) (s : ℝ) (hs : 0 < s)
    (c : ℂ) (hc : c ≠ 0) :
    let role := jetKernelOneStepInputRole a.selection
      (fun i j => jetKernelOneStepColorRepresentative (a.color i j))
    let q := firstTreeRoleCount role .fastBlack
    let t (l : JetLeg) := (s : ℂ) ^ l.2.order
    let α : Fin (firstTreeRoleCount role .external) → JetLeg :=
      fun j => (Fin.cast a.vacuum j).elim0
    let x : Fin (firstTreeRoleCount role .external) → X :=
      fun j => (Fin.cast a.vacuum j).elim0
    jetKernelOneStepContraction a.family g K α x =
      ((∏ i, M i) * c⁻¹ ^ q)⁻¹ *
        jetKernelOneStepContraction a.family
          (fun l m => c⁻¹ * ((t l.1)⁻¹ * (t m.1)⁻¹ * g l m))
          (fun i β y => M i * ((∏ j, t (β j)) * K i β y)) α x := by
  intro role q t α x
  let : IsEmpty (Fin (firstTreeRoleCount role .external)) :=
    ⟨fun j => (Fin.cast a.vacuum j).elim0⟩
  have hempty : (∏ j, t (α j)) = 1 := Finset.prod_of_isEmpty _
  have h := bareContraction_unit_transport a.family (fun i => (a.length i).symm ▸ a.even i)
    g K M s hs c α x
  change jetKernelOneStepContraction a.family _ _ α x =
    ((∏ i, M i) * c⁻¹ ^ q * ∏ j, t (α j)) *
      jetKernelOneStepContraction a.family g K α x at h
  rw [h, hempty, mul_one, inv_mul_cancel_left₀]
  exact mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun i _ => hM i) (pow_ne_zero _ (inv_ne_zero hc))

set_option backward.isDefEq.respectTransparency false in
/-- The signed physical scalar with the original colour sector is the
field-free contraction of the corresponding masked ordered rows.
The row at the insertion may be absolute (the proof of Lemma 5.47 [`lem:one-insertion-rg`]). -/
theorem witnessEndpoint_bareVacuumChoice_eq_maskedContraction
    {X : Type*} [Fintype X] {r m d : ℕ} (a : SourceRGVacuumColorDatum (r + 1))
    (C : Matrix (Fin m) (Fin m) ℂ) (idx : JetLeg × X → Fin m)
    (v : JetLeg × X → GeneratorSpace d)
    (R : (i : Fin (r + 1)) → (Fin (a.degree i + 2) → JetLeg × X) → ℂ) :
    let D := (i : Fin (r + 1)) → Fin (a.degree i + 2) → JetLeg × X
    let slot := jetKernelOneStepInputEnum (fun i => a.degree i + 2)
    let coord (z : D) j := z (slot.symm j).1 (slot.symm j).2
    let role := jetKernelOneStepInputRole a.selection
      (fun i j => jetKernelOneStepColorRepresentative (a.color i j))
    let K (i : Fin (r + 1)) (α : Fin (a.family.words i).length → JetLeg)
        (x : Fin (a.family.words i).length → X) :=
      if a.mask i α then R i (fun j => (α (Fin.cast (a.length i).symm j),
        x (Fin.cast (a.length i).symm j))) else 0
    (∑ z : D, if (fun i j => decide ((z i j).1.1.val % 2 = 0)) = a.color then
      (∏ i, R i (z i)) *
        grassmannScalarPart d (finiteVolumeBBFChoicePolynomial C
          (jetKernelOneStepInputFamily (fun i => a.degree i + 2))
          role a.balanced (idx ∘ coord z) (idx ∘ coord z) (v ∘ coord z))
      else 0) =
      jetKernelOneStepContraction a.family (fun l w => C (idx l) (idx w)) K
        (fun j => (Fin.cast a.vacuum j).elim0) (fun j => (Fin.cast a.vacuum j).elim0) := by
  intro D slot coord role K
  rw [← witnessEndpoint_bareVacuumChoice_eq_contraction a C idx v K]
  have hrow (z : D) (i : Fin (r + 1)) :
      K i (fun j => (z i (Fin.cast (a.length i) j)).1)
        (fun j => (z i (Fin.cast (a.length i) j)).2) =
      if (fun j => decide ((z i j).1.1.val % 2 = 0)) = a.color i then R i (z i) else 0 := by
    have hmask :
        a.mask i (fun j => (z i (Fin.cast (a.length i) j)).1) ↔
          (fun j => decide ((z i j).1.1.val % 2 = 0)) = a.color i := by
      rw [← jetKernelOneStepWordColorMask_iff]
      constructor
      · intro h j
        simpa only [Fin.cast_cast, Fin.cast_eq_self] using h (Fin.cast (a.length i).symm j)
      · intro h j
        exact h (Fin.cast (a.length i) j)
    simp only [K, hmask, Fin.cast_cast, Fin.cast_eq_self]
  apply Finset.sum_congr rfl
  intro z _
  simp only [hrow]
  by_cases h : (fun i j => decide ((z i j).1.1.val % 2 = 0)) = a.color
  · rw [ite_eq_left h]
    congr 1
    exact Finset.prod_congr rfl fun i _ => (ite_eq_left (congrFun h i)).symm
  · rw [ite_eq_right h]
    obtain ⟨i, hi⟩ : ∃ i, (fun j => decide ((z i j).1.1.val % 2 = 0)) ≠ a.color i := by
      by_contra! hn
      exact h (funext hn)
    have hz : (∏ i, if (fun j => decide ((z i j).1.1.val % 2 = 0)) = a.color i
        then R i (z i) else 0) = 0 :=
      Finset.prod_eq_zero (f := fun i =>
        if (fun j => decide ((z i j).1.1.val % 2 = 0)) = a.color i then R i (z i) else 0)
        (Finset.mem_univ i) (ite_eq_right hi)
    rw [hz, zero_mul]

/-- The unit-coordinate input in the vacuum sector of the actual bare
mixed block. The marked row is absolute and the other rows retain their
ordered-word factorials. The discrepancy occupies the same slot as in
the signed bare-shell difference (the proof of Lemma 5.47 [`lem:one-insertion-rg`]). -/
@[expose] noncomputable def witnessEndpointBareVacuumUnitInput
    {T : RGTorusShape} {k r : ℕ} (y : Fin 3 → ℂ) (rB rW : ℝ)
    (out : Fin (2 * k) → QuotientHexVertex (rgPeriodLattice T.basis)) (Y : Algebra k)
    (a : SourceRGVacuumColorDatum (r + 1)) (root err : Fin (r + 1))
    (τ : Fin 2 → AddChar (ℤ × ℤ) ℂ) (κ ρ s : ℝ)
    (X U : FiniteVolumeJetChart (torusFirstStepModePeriodLattice T))
    (i : Fin (r + 1)) (α : Fin (a.family.words i).length → JetLeg)
    (x : Fin (a.family.words i).length → Q[torusFirstStepModePeriodLattice T]) : ℂ :=
  let Γ := torusFirstStepModePeriodLattice T
  let e := Fin.cast (a.length i).symm
  if i = root then
    if a.mask i α then
      ((ρ ^ (a.degree i + 2) * (Real.sqrt s) ^ (a.degree i + 2) : ℝ) : ℂ) *
        ∑ j : WitnessBareSiteWords k, if witnessBareSiteWord out j =
          List.ofFn (fun t => (α (e t), x (e t))) then
            witnessBareSiteCoefficient y rB rW out Y j else 0
    else 0
  else
    let V := if i = err then X - U else if i.val < err.val then X else U
    ((a.degree i + 2).factorial : ℂ)⁻¹ *
      finiteVolumeBBFRescaledInput Γ τ κ s V (a.degree i) (a.color i) (α ∘ e) (x ∘ e)

set_option backward.isDefEq.respectTransparency false in
/-- The vacuum scalar of the signed physical mixed bare shell is the
unit contraction multiplied by the inverse of the incoming rescaling.
The same black/white grid pairing as in the nonconstant block is used
(the proof of Lemma 5.47 [`lem:one-insertion-rg`]). -/
theorem witnessEndpoint_bareMixedVacuum_eq_unitContraction
    {T : RGTorusShape} {k d r : ℕ} (y : Fin 3 → ℂ) (rB rW : ℝ)
    (out : Fin (2 * k) → QuotientHexVertex (rgPeriodLattice T.basis)) (Y : Algebra k)
    (a : SourceRGVacuumColorDatum (r + 1)) (root err : Fin (r + 1))
    (τ : Fin 2 → AddChar (ℤ × ℤ) ℂ) (g : Fin 2 → ℝ × ℝ → ℂ)
    (κ ρ s cGram : ℝ) (hρ : 0 < ρ) (hs : 0 < s) (hcGram : 0 < cGram)
    (X U : FiniteVolumeJetChart (torusFirstStepModePeriodLattice T))
    (v : JetLeg × Q[torusFirstStepModePeriodLattice T] → GeneratorSpace d) :
    let Γ := torusFirstStepModePeriodLattice T
    let site := Fintype.equivFin (FiniteVolumeBBFGridLeg Γ)
    let idx := site ∘ finiteVolumeBBFSiteLeg Γ
    let C := Matrix.of fun i j => finiteVolumeBBFGridPairing Γ τ g (site.symm i) (site.symm j)
    let D := (i : Fin (r + 1)) → Fin (a.degree i + 2) → JetLeg × Q[Γ]
    let slot := jetKernelOneStepInputEnum (fun i => a.degree i + 2)
    let coord (z : D) j := z (slot.symm j).1 (slot.symm j).2
    let role := jetKernelOneStepInputRole a.selection
      (fun i j => jetKernelOneStepColorRepresentative (a.color i j))
    let q := firstTreeRoleCount role .fastBlack
    let u (i : Fin (r + 1)) := if i = err then X - U else if i.val < err.val then X else U
    let R (i : Fin (r + 1)) (z : Fin (a.degree i + 2) → JetLeg × Q[Γ]) :=
      if i = root then
        ∑ j : WitnessBareSiteWords k, if witnessBareSiteWord out j = List.ofFn z then
          witnessBareSiteCoefficient y rB rW out Y j else 0
      else ((a.degree i + 2).factorial : ℂ)⁻¹ * finiteVolumeBBFPhysicalInput Γ τ κ ρ s
        (u i) (a.degree i) (a.color i) (fun j => (z j).1) (fun j => (z j).2)
    let M (i : Fin (r + 1)) : ℂ :=
      ((ρ ^ (a.degree i + 2) * (Real.sqrt s) ^ (a.degree i + 2) : ℝ) : ℂ)
    let J := witnessEndpointBareUnitPairing Γ τ g s cGram
    let K := witnessEndpointBareVacuumUnitInput y rB rW out Y a root err τ κ ρ s X U
    (∑ z : D, if (fun i j => decide ((z i j).1.1.val % 2 = 0)) = a.color then
      (∏ i, R i (z i)) *
        grassmannScalarPart d (finiteVolumeBBFChoicePolynomial C
          (jetKernelOneStepInputFamily (fun i => a.degree i + 2))
          role a.balanced (idx ∘ coord z) (idx ∘ coord z) (v ∘ coord z))
      else 0) =
      ((∏ i, M i) * (((cGram * s : ℝ) : ℂ)⁻¹) ^ q)⁻¹ *
        jetKernelOneStepContraction a.family J K
          (fun j => (Fin.cast a.vacuum j).elim0) (fun j => (Fin.cast a.vacuum j).elim0) := by
  intro Γ site idx C D slot coord role q u R M J K
  let c : ℂ := ((cGram * s : ℝ) : ℂ)
  let t (l : JetLeg) := (s : ℂ) ^ l.2.order
  let P (i : Fin (r + 1)) (α : Fin (a.family.words i).length → JetLeg)
      (x : Fin (a.family.words i).length → Q[Γ]) :=
    if a.mask i α then R i (fun j => (α (Fin.cast (a.length i).symm j),
      x (Fin.cast (a.length i).symm j))) else 0
  have hM (i : Fin (r + 1)) : M i ≠ 0 := Complex.ofReal_ne_zero.mpr (by dsimp [M]; positivity)
  have hc : c ≠ 0 := Complex.ofReal_ne_zero.mpr (mul_ne_zero hcGram.ne' hs.ne')
  rw [witnessEndpoint_bareVacuumChoice_eq_maskedContraction a C idx v R]
  change jetKernelOneStepContraction a.family _ P _ _ = _
  rw [witnessEndpoint_bareVacuumContraction_unit a _ P M hM s hs c hc]
  have hJ (l m : JetLeg × Q[Γ]) :
      c⁻¹ * ((t l.1)⁻¹ * (t m.1)⁻¹ * C (idx l) (idx m)) = J l m := by
    simpa only [C, idx, Function.comp_apply, Matrix.of_apply, Equiv.symm_apply_apply, J,
      witnessEndpointBareUnitPairing] using witnessEndpoint_bareGridPairing_unit Γ τ g s cGram hs hcGram l m
  have hK (i : Fin (r + 1)) (α : Fin (a.family.words i).length → JetLeg)
      (x : Fin (a.family.words i).length → Q[Γ]) :
      M i * ((∏ j, t (α j)) * P i α x) = K i α x := by
    let e := finCongr (a.length i).symm
    let z : Fin (a.degree i + 2) → JetLeg × Q[Γ] := fun j => (α (e j), x (e j))
    have hprod : (∏ j, t (α j)) = ∏ j, (s : ℂ) ^ (z j).1.2.order :=
      (Equiv.prod_comp e (fun j => t (α j))).symm
    by_cases hi : i = root
    · simp only [R, P, K, witnessEndpointBareVacuumUnitInput, ite_eq_left hi]
      split_ifs
      · rw [hprod]
        exact congrArg (M i * ·) (witnessEndpoint_bareRoot_jetScale y rB rW out Y z s)
      · rw [mul_zero, mul_zero]
    · have hmask : a.mask i α ↔ jetKernelOneStepWordColorMask (a.color i) (α ∘ e) := by
        constructor
        · intro h j
          simpa only [e, finCongr_apply, Function.comp_apply, Fin.cast_cast, Fin.cast_eq_self] using h (e j)
        · intro h j
          have hj := h (Fin.cast (a.length i) j)
          change ((α (Fin.cast (a.length i).symm (Fin.cast (a.length i) j))).1.val % 2 = 0 ↔
            a.color i (Fin.cast (a.length i) j) = true) at hj
          simpa only [Fin.cast_cast, Fin.cast_eq_self] using hj
      simp only [R, P, K, witnessEndpointBareVacuumUnitInput, ite_eq_right hi]
      let f : ℂ := ((a.degree i + 2).factorial : ℂ)⁻¹
      let V := finiteVolumeBBFPhysicalInput Γ τ κ ρ s (u i) (a.degree i) (a.color i)
        (α ∘ e) (x ∘ e)
      change M i * ((∏ j, t (α j)) * (if a.mask i α then f * V else 0)) =
        f * finiteVolumeBBFRescaledInput Γ τ κ s (u i) (a.degree i) (a.color i) (α ∘ e) (x ∘ e)
      rw [finiteVolumeBBFRescaledInput_eq_scaled_physical Γ τ κ ρ s hρ hs _ _ (a.even i)]
      change _ = f * (M i * (s : ℂ) ^ jetWordOrder (α ∘ e) * V)
      by_cases hm : a.mask i α
      · rw [ite_eq_left hm, hprod, Finset.prod_pow_eq_pow_sum]
        change M i * ((s : ℂ) ^ jetWordOrder (α ∘ e) * (f * V)) = _
        ring
      · have hz : V = 0 := by
          simp only [V, finiteVolumeBBFPhysicalInput, ite_eq_right (fun h => hm (hmask.mpr h))]
        rw [ite_eq_right hm, hz, mul_zero, mul_zero, mul_zero, mul_zero]
  rw [show (fun l m => c⁻¹ * ((t l.1)⁻¹ * (t m.1)⁻¹ * C (idx l) (idx m))) = J
    from funext fun l => funext (hJ l)]
  rw [show (fun i α x => M i * ((∏ j, t (α j)) * P i α x)) = K
    from funext fun i => funext fun α => funext (hK i α)]

end TiltedIsing.Impl.Transfer
