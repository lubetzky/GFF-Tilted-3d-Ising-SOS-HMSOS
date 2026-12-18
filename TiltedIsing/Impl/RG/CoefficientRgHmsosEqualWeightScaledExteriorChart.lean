-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CoefficientRgHmsosEqualWeightWitnessedChart
public import TiltedIsing.Impl.RG.CoefficientRgPhysicalMovingFastScaledRows
import TiltedIsing.Impl.RG.FirstStepFamilyExternalUniform
import Mathlib.Tactic

/-! # The physical exterior spatial reserve before the cutoff -/

public section

namespace TiltedIsing.Impl.RG

open Dimers
open scoped BigOperators

/-- Choose the spatial reserve of the signed first integration before the
exterior degree weight and the outer cutoff. The fast and exterior
exponents on the chosen physical chart both pay the same multiple of
(sqrt{s_0}). The geometric and pressure reserves are paid at that
same exponent (Lemma 5.27 [`lem:moving-first-integration`]; the proof of Lemma 5.27 [`lem:moving-first-integration`]). -/
theorem hmsosEqualWeight_scaledExteriorChart_of_witness
    (W : DressedSourceWitness (kasteleynDressedDispersionSourceData honeycombUnitWeights)) :
    ∃ a : ℝ, 0 < a ∧
      ∀ {c S : ℝ}, 1 ≤ c → 0 < S →
        ∃ (A : HmsosEqualWeightMovingSourceClass c)
          (D : DressedSourceParameter A.s.val A.b → AdaptedInfraredCutoffData)
          (r : {u : ℝ // 0 < u}),
        A.witness = W ∧ A.b = A.s.val ∧ A.s.val ≤ S ∧
        2 * (a * Real.sqrt A.s.val) ≤ A.constants.rowExponent ∧
        2 * (a * Real.sqrt A.s.val) ≤ A.constants.externalExponent ∧
        12 * (a * Real.sqrt A.s.val) ≤ freeDimerPressure A.data.weights / 4 ∧
        2 * (a * Real.sqrt A.s.val) ≤ 1 ∧
        ∀ y, let P := sourceFastSetup A.fastFamily y
          (D y).shell.dStar = A.s ∧
          movingFirstStepFermiPoints A.fastFamily y = (D y).shell.p ∧
          (∀ k, (D y).shell.D k = physicalDressedDispersion P k) ∧
          (∀ q, linearDispersion (D y).shell 0 q = physicalDispersionLinearPlus P q) ∧
          (∀ q, (D y).A q = physicalDispersionCoordinateMap P q) ∧
          (∀ q, (D y).shell.chi q = P.chi q) ∧
          ∀ w w', w ≠ w' →
            2 * r.val < momentumTorusDistance ((D y).shell.p w) ((D y).shell.p w') := by
  let w := honeycombUnitWeights
  let B := kasteleynDressedDispersionSourceWith w W
  let d₀ := firstStepFamilyMovingSupportConstant B
  have hd₀ : 0 < d₀ := firstStepFamilyMovingSupportConstant_pos B
  have hP : 0 < freeDimerPressure w := (fatPatternPositivePressure w).2
  obtain ⟨aF, haF, hrow⟩ := coefficientRgKasteleynMovingFast_scaledRows w W
  obtain ⟨M, bE, hM, hbE, hext⟩ := firstStepFamilyPeriodicExternal_norms_uniform_at_exponent
    firstParametersProfile.gevrey firstParametersProfile.support
  let aE := bE * Real.sqrt d₀ / 4
  have haE : 0 < aE := by dsimp [aE]; positivity
  let a := min (aF / 2) (min (aE / 2) (min (freeDimerPressure w / 48) (1 / 2)))
  refine ⟨a, lt_min (half_pos haF) (lt_min (half_pos haE)
    (lt_min (by positivity) (by norm_num))), ?_⟩
  intro c S hc hS
  let E := (2 * Real.exp 1 * c) * (3 * Real.exp bE * M)
  let m := firstStepFamilyMarginScale (freeDimerPressure w) E
  have hm : 0 < m := firstStepFamilyMarginScale_pos hP
  obtain ⟨A, D, r, hW, hb, hs, hgeom⟩ :=
    hmsosEqualWeightMovingOuterChart_of_witness_and_cutoffCeiling W hc
      (lt_min hS (div_pos hm hd₀))
  have hd : A.constants.scale = d₀ * A.s.val := by rw [A.support_scale, hW]
  have hds : A.constants.scale ≤ m := by
    rw [hd]
    exact (mul_le_mul_of_nonneg_left (hs.trans (min_le_right _ _)) hd₀.le).trans_eq
      (mul_div_cancel₀ _ hd₀.ne')
  have hboundary : A.constants.scale < firstIntegrationBoundaryScale w / 2 := by
    linarith [A.boundary_margin, firstIntegrationBoundaryScale_pos w]
  obtain ⟨hae, haeb, hext⟩ := hext w A.constants.scale A.constants.scale_pos
    A.constants.scale_le_half hboundary
  obtain ⟨G, k, hG, hnn, hsum, hmass, hdom⟩ := hrow A.s A.s_le_one A.b A.b_pos
    (hW ▸ A.s_fast) (hW ▸ A.b_fast)
  let C : FirstStepFamilyConstants :=
    { A.constants with
      externalExponent := bE * Real.sqrt A.constants.scale / 4
      externalExponent_pos := hae
      externalMass := M
      externalMass_pos := hM
      rowExponent := aF * Real.sqrt A.s.val
      rowExponent_pos := mul_pos haF (Real.sqrt_pos.mpr A.s.property)
      rowMass := G
      rowMass_pos := hG }
  have hcost : firstStepFamilyExternalCostConstant C (2 * Real.exp 1 * c) ≤ E :=
    firstStepFamilyExternalCostConstant_le C (by positivity) haeb le_rfl
  have hyb (y : DressedSourceParameter A.s.val A.b) (x : ℤ × ℤ) :
      A.data.externalKernel y x =
        firstIntegrationExternalKernel w firstParametersProfile.toFun (2 * C.scale) 0 x := by
    rw [(hext 0).1, A.data.external_fourier]
    simp only [Fin.val_zero, pow_zero, one_mul]
    rw [show A.data.externalMultiplier y = _ from funext (A.external_profile y)]
  have hyw (y : DressedSourceParameter A.s.val A.b) (x : ℤ × ℤ) :
      A.data.externalInterior y x =
        firstIntegrationExternalKernel w firstParametersProfile.toFun (2 * C.scale) 1 x := by
    rw [(hext 1).1, A.data.external_interior_fourier, A.data.symbol_eq, A.weight]
    simp only [Fin.val_one, pow_one]
    rw [show A.data.externalMultiplier y = _ from funext (A.external_profile y)]
  let I : FirstStepFamilyData (DressedSourceParameter A.s.val A.b) C :=
    { weights := A.data.weights
      covariance := A.data.covariance
      symbol_eq := A.data.symbol_eq
      externalMultiplier := A.data.externalMultiplier
      external_plateau := A.data.external_plateau
      externalKernel := A.data.externalKernel
      external_fourier := A.data.external_fourier
      externalInterior := A.data.externalInterior
      external_interior_fourier := A.data.external_interior_fourier
      external_neighbor := A.data.external_neighbor
      external_summable := fun y => by simp_rw [hyb y]; exact (hext 0).2.1
      external_mass := fun y => by
        rw [funext (hyb y)]
        simpa only [Fin.val_zero, pow_zero, mul_one] using (hext 0).2.2
      external_interior_summable := fun y => by simp_rw [hyw y]; exact (hext 1).2.1
      external_interior_mass := fun y => by
        rw [funext (hyw y)]
        simpa only [Fin.val_one, pow_one] using (hext 1).2.2
      envelope := k
      envelope_nonneg := hnn
      envelope_summable := hsum
      envelope_mass := hmass
      ordinary_le := fun y x => by
        rw [A.fast_rows y x]
        cases hW
        exact (hdom y).1 x
      restricted_le := fun y J z hz x => by
        simp_rw [A.fast_rows y]
        cases hW
        exact (hdom y).2 J z hz x }
  let A' : HmsosEqualWeightMovingSourceClass c :=
    { A with
      constants := C
      data := I
      weight := A.weight
      support_scale := A.support_scale
      fast_rows := A.fast_rows
      external_profile := A.external_profile
      exterior_margin := (firstStepFamilyMarginScale_spec hP C.scale_pos.le hds hcost).2
      boundary_margin := A.boundary_margin }
  have hsqrt : Real.sqrt A.s.val ≤ 1 := (Real.sqrt_le_one).mpr A.s_le_one
  have ha₀ : 2 * a ≤ aF := by
    have h : a ≤ aF / 2 := min_le_left _ _
    linarith
  have ha₁ : 2 * a ≤ aE := by
    have h : a ≤ aE / 2 := (min_le_right _ _).trans (min_le_left _ _)
    linarith
  have ha₂ : 12 * a ≤ freeDimerPressure w / 4 := by
    have h : a ≤ freeDimerPressure w / 48 :=
      (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
    linarith
  have ha₃ : 2 * a ≤ 1 := by
    have h : a ≤ 1 / 2 := (min_le_right _ _).trans
      ((min_le_right _ _).trans (min_le_right _ _))
    linarith
  refine ⟨A', D, r, hW, hb, hs.trans (min_le_left _ _), ?_, ?_, ?_, ?_, hgeom⟩
  · rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right ha₀ (Real.sqrt_nonneg _)
  · change 2 * (a * Real.sqrt A.s.val) ≤ bE * Real.sqrt A.constants.scale / 4
    rw [hd, Real.sqrt_mul hd₀.le, ← mul_assoc]
    convert mul_le_mul_of_nonneg_right ha₁ (Real.sqrt_nonneg A.s.val) using 1
    dsimp [aE]
    ring
  · change 12 * (a * Real.sqrt A.s.val) ≤ freeDimerPressure A.data.weights / 4
    rw [A.weight, ← mul_assoc]
    exact (mul_le_mul_of_nonneg_right ha₂ (Real.sqrt_nonneg _)).trans
      (mul_le_of_le_one_right (by positivity) hsqrt)
  · rw [← mul_assoc]
    exact (mul_le_mul_of_nonneg_right ha₃ (Real.sqrt_nonneg _)).trans
      (mul_le_of_le_one_right (by norm_num) hsqrt)

end TiltedIsing.Impl.RG
