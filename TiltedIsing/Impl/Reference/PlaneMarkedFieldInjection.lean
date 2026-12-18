-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.PlaneMarkedFirstCommonStep
import TiltedIsing.Impl.Reference.PlaneWickInputConversion
import TiltedIsing.Impl.Reference.PlaneDivisorDifferenceMass
import TiltedIsing.Impl.Reference.NativeColumnCarry
import TiltedIsing.Impl.Reference.PositionPlaneSourceStep
import TiltedIsing.Impl.Reference.NativeSeedTransfer

/-! # Marked shell variation from the incoming field divisor -/

public section

open MeasureTheory
open scoped ENNReal

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Packet3 TiltedIsing.Impl.RG.Weak51

/-- At the native covariance, changing the incoming field divisor of a
marked shell is charged at the incoming root degree. Two degree reserves
pay for factoring out the native field conversion and for the difference
of inverse powers. -/
theorem selectedPositionPlaneMarkedShell_divisorInjection_le
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b) :
    ∃ θ Γ cap : ℝ, 0 < θ ∧ 1 ≤ Γ ∧ 0 < cap ∧
    ∀ (i : W.weights × DressedSourceParameter s.val b) (g : ℂ) (j : ℕ),
      let D := packet7C3SelectedChart P i
      let R := ((2 : ℝ)^j)⁻¹
      let y := nativeDivisor D g j
      ‖nativeStepRatio D g j‖ ≤ 1/201 →
      ∀ (x : ℂ), x ≠ 0 → ‖x⁻¹‖ ≤ 201/200 →
      ∀ κ A : ℝ, 0 < κ → κ ≤ cap → 0 < A →
      let ρ := (24/25 : ℝ)^2*A
      16*Real.sqrt Γ ≤ ρ →
      ∀ {I : Fin 2 → Type} {C : Fin 2 → Type} (L : NativePositionWordLabels I)
        (contacts : NativePositionWordLabels C) (U : NativePositionWords L)
        (a : ∀ m, C m → ℂ),
      (∀ m l k, (L.directions m l k).length ≤ 2) →
      (∀ m l, (∫⁻ p, referencePlanar_steinerWeight κ (R • p) ∂(U m l).variation) < ⊤) →
      let E := nativeJetPlaneFamilyMass (L.degree 0) κ ρ R R (L.directions 0) (U 0)
      ENNReal.ofReal θ * E ≤ 1/2 →
      let T := ENNReal.ofReal (nativePositionPlaneTrimConstant κ)
      let B := nativePositionShellWordLabels L contacts
      let row v := nativePositionShellCoefficients L contacts (nativePositionShellGeometryP D g j)
        nativePositionTrimGeometryP v (nativeDivisor D g (j+1)) U (nativePositionContactAtoms contacts a)
      nativeJetPlaneFamilyMass (B.degree 1) κ ρ (R/2) (R/2) (B.directions 1) (row x 1 - row y 1) ≤
      (((3/5 : ℝ≥0∞) + ENNReal.ofReal (512*Γ/(24/25*ρ)^2 * nativePositionPlaneTrimConstant κ) +
          64*T*ENNReal.ofReal θ*E) + 32*T) *
        (ENNReal.ofReal (51*‖x-y‖) * nativeJetPlaneFamilyMass (L.degree 1) κ A R R
          (L.directions 1) (U 1)) := by
  classical
  obtain ⟨θ, Γ, cap₁, hθ, hΓ, hcap₁, hStep⟩ :=
    selectedPositionPlaneMarkedShell_differenceMass_le_of_weighted P
  obtain ⟨cap₂, hcap₂, hConvert⟩ := selectedPositionPlaneRetainedSubset_inputConversion_of_weighted P
  refine ⟨θ, Γ, min cap₁ cap₂, hθ, hΓ, lt_min hcap₁ hcap₂, ?_⟩
  intro i g j D R y hz x hx hx' κ A hκ hcap hA ρ hGram I C L contacts U a hDirs hU E hE T B row
  have hR : 0 < R := by dsimp [R]; positivity
  have hρ : 0 < ρ := by dsimp [ρ]; positivity
  have hy' : ‖y⁻¹‖ ≤ 201/200 := nativeDivisor_inv_norm_le_of_smallStepRatio D g j hz
  have hy : y ≠ 0 := nativeDivisor_ne_zero_of_stepRatio_le D g j (hz.trans (by norm_num))
  let field (m : Fin 2) : ℂ := if m = 0 then 1 else x⁻¹*y
  let V : NativePositionWords L := fun m l => field m^(L.degree m l/2) • U m l
  have hV₀ : V 0 = U 0 := by
    funext l
    simp [V, field]
  have hV (m : Fin 2) (l : I m) :
      (∫⁻ p, referencePlanar_steinerWeight κ (R • p) ∂(V m l).variation) < ⊤ := by
    dsimp only [V]
    rw [VectorMeasure.variation_smul, lintegral_smul_measure, ENNReal.smul_def, smul_eq_mul]
    exact ENNReal.mul_lt_top enorm_lt_top (hU m l)
  let rows := nativePositionShellRowsP L contacts D g j
  have hFactor (m : Fin 2) :
      field m * (if m = 0 then (1 : ℂ) else y⁻¹) = (if m = 0 then 1 else x⁻¹) := by
    by_cases hm : m = 0
    · simp [field, hm]
    · simp only [field, if_neg hm, mul_assoc, mul_inv_cancel₀ hy, mul_one]
  have hRows : rows V a 1 = row x 1 := by
    funext l
    cases l with
    | contact l => rfl
    | carry l br =>
      simp only [rows, row, nativePositionShellRowsP, nativePositionShellCoefficients, V,
        show (1 : Fin 2) ≠ 0 by decide, ite_false, inv_one, one_pow, one_smul]
      have h₁ : field 1 * (nativeDivisor D g j)⁻¹ = x⁻¹ := hFactor 1
      rw [smul_smul, ← mul_pow, mul_comm (nativeDivisor D g j)⁻¹, h₁]
    | wick r p K hK br =>
      let scale (k : Fin (r+1)) := field (nativePositionTupleSector 1 k)
      let d (k : Fin (r+1)) := if nativePositionTupleSector 1 k = 0 then (1 : ℂ) else y⁻¹
      let d' (k : Fin (r+1)) := if nativePositionTupleSector 1 k = 0 then (1 : ℂ) else x⁻¹
      have hd : (fun k => scale k * d k) = d' := funext fun k => hFactor _
      have h := hConvert i g j (hz.trans (by norm_num)) κ hκ.le (hcap.trans (min_le_right ..))
        K 0 (fun k => L.directions _ (p k)) (fun k l => hDirs _ _ l)
        (fun k => ⟨.inl ⟨0, L.positive _ (p k)⟩⟩) nativePositionTupleSource
        (fun k => U _ (p k)) scale d 1 (fun k => hU _ (p k))
      rw [hd] at h
      simp only [rows, row, nativePositionShellRowsP, nativePositionShellCoefficients,
        V, scale, d, d', y, D, nativePositionShellWordLabels,
        NativePositionRetainedSubset.trimmedCoefficient, nativePositionPlaneOutputDivisor_eq,
        show (1 : Fin 2) ≠ 0 by decide, ite_false, inv_one, one_pow, one_smul]
      exact congrArg (fun μ => (K.trim (fun k => L.directions _ (p k)) (nativePositionSourceDegree_le 1)).measure
          nativePositionTrimGeometryP μ br) h
  have hStep' := hStep i g j (hz.trans (by norm_num)) hy' κ hκ (hcap.trans (min_le_left ..)) ρ hρ hGram
    L contacts V U a hDirs hV hU
  have hSmall : ENNReal.ofReal θ * (∑' l, max
      (nativePositionPlaneLabelMass κ ρ R (L.directions 0 l) (V 0 l))
      (nativePositionPlaneLabelMass κ ρ R (L.directions 0 l) (U 0 l))) ≤ 1/2 := by
    simp only [hV₀, max_self]
    exact hE
  specialize hStep' hSmall
  simp only [hV₀, max_self, Pi.sub_apply, sub_self, nativeJetPlaneFamilyMass, Pi.zero_apply,
    VectorMeasure.variation_zero, lintegral_zero_measure, mul_zero, tsum_zero, add_zero] at hStep'
  let Δ := nativeJetPlaneFamilyMass (L.degree 1) κ ρ R R (L.directions 1) (V 1 - U 1)
  have hRel : nativePositionPlaneRelevantMass L κ ρ R 1 (V - U) ≤ Δ := by
    change _ ≤ nativeJetPlaneFamilyMass (L.degree 1) κ ρ R R (L.directions 1) ((V - U) 1)
    rw [nativeJetPlaneFamilyMass_eq_irrelevant_add_relevant]
    exact le_add_self
  let A' := (24/25 : ℝ)*A
  let U' : NativePositionWords L := fun m l => y^(L.degree m l/2) • U m l
  have hDiff (l : I 1) : V 1 l - U 1 l =
      (x⁻¹^(L.degree 1 l/2) - y⁻¹^(L.degree 1 l/2)) • U' 1 l := by
    simp only [V, field, show (1 : Fin 2) ≠ 0 by decide, ite_false, U']
    rw [smul_smul, sub_mul, ← mul_pow, ← mul_pow, inv_mul_cancel₀ hy, one_pow, sub_smul, one_smul]
  have hY : A' * Real.sqrt ‖y‖ ≤ A := by
    have hyNorm : ‖y‖ ≤ 1+1/201 := (norm_add_le (1 : ℂ) (nativeStepRatio D g j)).trans
      (by rw [norm_one]; exact add_le_add le_rfl hz)
    have hs : Real.sqrt ‖y‖ ≤ 25/24 := by
      rw [Real.sqrt_le_left (by norm_num : (0 : ℝ) ≤ 25/24)]
      exact hyNorm.trans (by norm_num)
    exact (mul_le_mul_of_nonneg_left hs (by dsimp [A']; positivity)).trans_eq (by dsimp [A']; ring)
  have hReserve : nativeJetPlaneFamilyMass (L.degree 1) κ A' R R (L.directions 1) (U' 1) ≤
      nativeJetPlaneFamilyMass (L.degree 1) κ A R R (L.directions 1) (U 1) :=
    nativePositionPlane_smul_familyMass_le L 1 κ A' A R (by dsimp [A']; positivity) hR y hY U
  have hΔ : Δ ≤ ENNReal.ofReal (51*‖x-y‖) *
      nativeJetPlaneFamilyMass (L.degree 1) κ A R R (L.directions 1) (U 1) := by
    have hd := nativePositionPlane_divisorDifference_familyMass_le (L.degree 1) (L.even 1) (L.directions 1)
      κ A' R (by dsimp [A']; positivity) hR x y hx hy hx' hy' (U' 1)
    have hw : (24/25 : ℝ)*A' = ρ := by dsimp [A', ρ]; ring
    rw [hw, ← funext hDiff] at hd
    exact hd.trans (mul_le_mul' le_rfl hReserve)
  rw [← hRows]
  change nativeJetPlaneFamilyMass _ κ ρ _ _ _ (rows V a 1 - rows U a 1) ≤ _
  have hMain : nativeJetPlaneFamilyMass (B.degree 1) κ ρ (R/2) (R/2) (B.directions 1)
      (rows V a 1 - rows U a 1) ≤
      ((3/5 : ℝ≥0∞) + ENNReal.ofReal (512*Γ/(24/25*ρ)^2 * nativePositionPlaneTrimConstant κ) +
        64*T*ENNReal.ofReal θ*E)*Δ + 32*T*nativePositionPlaneRelevantMass L κ ρ R 1 (V-U) := hStep'
  exact hMain.trans ((add_le_add le_rfl (mul_le_mul' le_rfl hRel)).trans
    (by rw [← add_mul]; exact mul_le_mul' le_rfl hΔ))

end TiltedIsing.Impl.Reference.Packet7R1
