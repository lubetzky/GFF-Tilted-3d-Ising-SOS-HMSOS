-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CoefficientRgSampledMatchedFlow
public import TiltedIsing.Impl.RG.FirstStepFamilyKasteleynUniformBounds
public import TiltedIsing.Impl.RG.TorusFirstStepTwistedKernels
import TiltedIsing.Impl.RG.CoefficientRgSampledExteriorFourier
import TiltedIsing.Impl.RG.FirstParametersCutoff
import TiltedIsing.Impl.RG.TorusEntropyPatchesNode
import Mathlib.Tactic

/-! # Recording the tied exterior scale on a compact weight set -/

public section

namespace TiltedIsing.Impl.RG

open Lozenge

private theorem firstStepFamilyPeriodicExternal_one_le_norm_at_root
    (w : LiquidHoneycombWeights) (d : ℝ) :
    1 ≤ ‖firstStepFamilyPeriodicExternal w firstParametersProfile.toFun d (liquidRootPlus w)‖ := by
  let p := liquidRootPlus w
  obtain ⟨h₁, h₂⟩ := liquidRootAngles_mem_Ioo w
  have hp₁ : p.1 ∈ Set.Ioo (-Real.pi) Real.pi := by
    change -Real.pi < liquidRootAngle₁ w ∧ liquidRootAngle₁ w < Real.pi
    exact ⟨by linarith [h₁.1, Real.pi_pos], h₁.2⟩
  have hp₂ : p.2 ∈ Set.Ioo (-Real.pi) Real.pi := by
    change -Real.pi < -liquidRootAngle₂ w ∧ -liquidRootAngle₂ w < Real.pi
    exact ⟨by linarith [h₂.2], by linarith [h₂.1, Real.pi_pos]⟩
  have hcenter := physicalTorusChartDifference_add_interior_shell 0 p hp₁.1 hp₁.2 hp₂.1 hp₂.2
  rw [zero_add] at hcenter
  rw [firstStepFamilyPeriodicExternal, hcenter, firstIntegrationExternalCutoffSymbol]
  have hp : p - liquidRootPlus w = 0 := sub_self _
  simp only [firstIntegrationRescaledSymbol, pow_zero, one_mul, hp, smul_zero]
  rw [firstParametersProfile.plateau 0 (by simp)]
  change 1 ≤ ‖1 + (infraredExternalCutoffProfile
    (d⁻¹ • (p - liquidRootMinus w)) : ℂ)‖
  have hn : 0 ≤ infraredExternalCutoffProfile (d⁻¹ • (p - liquidRootMinus w)) :=
    Real.smoothTransition.nonneg _
  rw [← Complex.ofReal_one, ← Complex.ofReal_add, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (by positivity)]
  linarith

/-- The canonical exterior profile has mass at least one. Its value at
the bare Fermi point has modulus at least one, and its absolutely
convergent Fourier series is bounded by the weighted row mass. -/
theorem FirstStepFamilyData.one_le_externalMass_of_profile
    {ι : Type*} {C : FirstStepFamilyConstants} (K : FirstStepFamilyData ι C) (y : ι)
    (hExt : ∀ k, K.externalMultiplier y k = firstStepFamilyPeriodicExternal K.weights
      firstParametersProfile.toFun (2 * C.scale) k) :
    1 ≤ C.externalMass := by
  let p := liquidRootPlus K.weights
  let phase (x : HexCoord) := Complex.exp (-Complex.I * (momentumPairing p (x.1, x.2) : ℂ))
  have hphase (x : HexCoord) : ‖phase x‖ = 1 := by simp [phase, Complex.norm_exp]
  have hFourier : (∑' x : HexCoord, K.externalKernel y x * phase x) = K.externalMultiplier y p := by
    simpa only [phase, FirstStepFamilyData.externalKernelOfOrder, eq_self, ite_true,
      Fin.val_zero, pow_zero, one_mul]
      using K.tiedExterior_latticeFourier y firstParametersProfile hExt 0 p
  have hsum := K.external_summable y
  have hdom (x : HexCoord) :
      ‖K.externalKernel y x * phase x‖ ≤
        firstIntegrationSpatialWeight C.externalExponent x * ‖K.externalKernel y x‖ := by
    rw [norm_mul, hphase, mul_one]
    have hW : 1 ≤ firstIntegrationSpatialWeight C.externalExponent x := by
      unfold firstIntegrationSpatialWeight
      exact Real.one_le_exp (by positivity [C.externalExponent_pos])
    exact le_mul_of_one_le_left (norm_nonneg _) hW
  calc
    1 ≤ ‖K.externalMultiplier y p‖ := by
      rw [hExt]
      exact firstStepFamilyPeriodicExternal_one_le_norm_at_root K.weights (2 * C.scale)
    _ ≤ ∑' x, ‖K.externalKernel y x * phase x‖ := by
      rw [← hFourier]
      exact norm_tsum_le_tsum_norm (hsum.of_nonneg_of_le (fun _ => norm_nonneg _) hdom)
    _ ≤ C.externalMass :=
      (Summable.tsum_le_tsum hdom
        (hsum.of_nonneg_of_le (fun _ => norm_nonneg _) hdom) hsum).trans (K.external_mass y)

/-- At any prescribed positive radius cap, a common lower bound on the
activity suffices to put *every* pressure-admitted exterior scale below
that cap. The member supplies the pressure margin at its own scale. -/
theorem firstStepFamilyScale_le_of_pressure_and_activity
    {C : FirstStepFamilyConstants} {c cap : ℝ} (hc : 0 < c) (hcap : 0 < cap)
    (hmass : 1 ≤ C.externalMass) {p : ℝ} (hp : p ≤ Real.log 2)
    (hpressure : firstStepFamilyExternalCostConstant C (2 * Real.exp 1 * c) *
      Real.sqrt C.scale ≤ p / 32)
    (hactivity : Real.log 2 / (192 * Real.exp 1 * Real.sqrt cap) ≤ c) :
    C.scale ≤ cap := by
  have hprod : 0 < 192 * Real.exp 1 * Real.sqrt cap := by positivity
  have hcCap := (div_le_iff₀ hprod).mp hactivity
  have hExp : 1 ≤ Real.exp C.externalExponent := Real.one_le_exp C.externalExponent_pos.le
  have hcost : 3 ≤ 3 * Real.exp C.externalExponent * C.externalMass := by
    calc
      (3 : ℝ) = 3 * 1 * 1 := by ring
      _ ≤ _ := by gcongr
  have h₀ : 192 * Real.exp 1 * c * Real.sqrt C.scale ≤ Real.log 2 := by
    have h := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hcost (show 0 ≤ 2 * Real.exp 1 * c by positivity))
      (Real.sqrt_nonneg C.scale)
    unfold firstStepFamilyExternalCostConstant at hpressure
    linarith only [h, hpressure, hp]
  have hs : Real.sqrt C.scale ≤ Real.sqrt cap := by
    apply (mul_le_mul_iff_right₀ (show 0 < 192 * Real.exp 1 * c by positivity)).mp
    calc
      192 * Real.exp 1 * c * Real.sqrt C.scale ≤ Real.log 2 := h₀
      _ ≤ 192 * Real.exp 1 * c * Real.sqrt cap := by linarith only [hcCap]
  exact Real.sqrt_le_sqrt_iff hcap.le |>.mp hs

/-- A compact set of liquid weights admits an activity threshold chosen
before the member. Above it the pressure tie puts every eligible
exterior scale in the range of the recorded physical cutoff
(Step 1 of the proof of Proposition 5.12 [`st:first-external`]; the proof of Lemma 5.27 [`lem:moving-first-integration`]). -/
theorem firstStepFamilyCutoff_uniform_of_pressure_and_activity
    (W : CoefficientRgCompactLiquidWeightSet) :
    ∃ cMin > 0, ∀ {ι : Type*} {C : FirstStepFamilyConstants} (K : FirstStepFamilyData ι C)
      (y : ι), K.weights ∈ W.weights →
      (∀ k, K.externalMultiplier y k =
        firstStepFamilyPeriodicExternal K.weights firstParametersProfile.toFun (2 * C.scale) k) →
      ∀ c : ℝ, cMin ≤ c →
      firstStepFamilyExternalCostConstant C (2 * Real.exp 1 * c) * Real.sqrt C.scale ≤
        freeDimerPressure K.weights / 32 →
      ∃ cut : TorusFirstStepCutoff,
        cut.cutoff.weights = K.weights ∧ cut.profile = firstParametersProfile ∧
          cut.cutoff.d.val = C.scale ∧ 6 * C.scale <
            ‖liquidRootPlus K.weights - liquidRootMinus K.weights‖ := by
  obtain ⟨b, hb, hboundary⟩ := firstIntegrationBoundaryScale_uniform_lowerBound W
  let angle (v : Fin 3 → ℝ) := kasteleynCoordinateAngle₁ v
  have hpos : ∀ v ∈ coefficientRgLiquidWeightCoordinates '' W.weights, 0 < angle v := by
    rintro _ ⟨w, -, rfl⟩
    simpa only [angle, kasteleynCoordinateAngle₁_coordinates] using
      (liquidRootAngles_mem_Ioo w).1.1
  obtain ⟨t, ht, hangle⟩ := exists_pos_lower_bound_of_isCompact W.coordinates_compact
    (kasteleynCoordinateAngle₁_continuousOn W) hpos
  let cap := min (b / 4) (t / 8)
  have hcap : 0 < cap := lt_min (by positivity) (by positivity)
  refine ⟨max 1 (Real.log 2 / (192 * Real.exp 1 * Real.sqrt cap)),
    zero_lt_one.trans_le (le_max_left _ _), ?_⟩
  intro ι C K y hw hExt c hc hpressure
  have hcpos : 0 < c := zero_lt_one.trans_le ((le_max_left _ _).trans hc)
  have hscale := firstStepFamilyScale_le_of_pressure_and_activity hcpos hcap
    (K.one_le_externalMass_of_profile y hExt) (freeDimerPressure_le_log_two K.weights)
    hpressure ((le_max_right _ _).trans hc)
  have hangle' : t ≤ liquidRootAngle₁ K.weights := by
    simpa only [angle, kasteleynCoordinateAngle₁_coordinates] using
      hangle _ ⟨K.weights, hw, rfl⟩
  have hscaleAngle : C.scale ≤ t / 8 := hscale.trans (min_le_right _ _)
  have hsmall : C.scale ≤ liquidRootAngle₁ K.weights / 4 := by
    linarith only [hscaleAngle, hangle', ht]
  have hbound : 2 * C.scale < firstIntegrationBoundaryScale K.weights := by
    have hs := hscale.trans (min_le_left _ _)
    linarith only [hs, hb, hboundary _ hw]
  let D := firstParametersCutoff K.weights C.scale C.scale_pos hsmall
  exact ⟨⟨D, firstParametersProfile, firstParametersCutoff_usesProfile _ _ _ _,
    by change C.scale < firstIntegrationBoundaryScale K.weights
       linarith only [C.scale_pos, hbound], hbound, C.scale_le_half⟩, rfl, rfl, rfl,
    by linarith only [hscaleAngle, hangle', ht, liquidRoot_distance_ge K.weights]⟩

end TiltedIsing.Impl.RG
