-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.LastModeF54SampledPhysicalFrameC3
public import TiltedIsing.Impl.RG.CoefficientRgFixedZeroC3MatchedAssembly
import TiltedIsing.Impl.RG.CoefficientRgFixedZeroC3ChartJets
import TiltedIsing.Impl.RG.CoefficientRgUniformSmallOuterCausalShell
import TiltedIsing.Impl.Transfer.LastModeF54SampledShellBudget
import Mathlib.Tactic

/-! # Physical shell budgets and sampled frame applicability for C.3 -/

public section

namespace TiltedIsing.Impl.Transfer

open Dimers Lozenge RG RG.Packet3
open TiltedIsing.Impl.Reference.GMT17NativeShell (unitProfile)
open scoped ENNReal

/-- Uniform causal shell estimates on the full-scale C.3 chart. -/
theorem coefficientRgSampledPhysicalShells_of_supportBoundC3 (B : ℝ) (hB : 0 < B) :
    ∃ I M η S κ c₁ cΓ : ℝ, 0 < I ∧ 0 < M ∧ 0 < η ∧ 0 < S ∧
      0 < κ ∧ 0 < c₁ ∧ 0 < cΓ ∧
      ∀ (w : LiquidHoneycombWeights) (F : DressedDispersionSourceFastFamily),
        F.source.chart = (kasteleynDressedDispersionSourceDataC3 w).chart →
        firstStepFamilyMovingSupportConstant F.source ≤ B → F.s₀.val ≤ S →
        ∀ (y : DressedSourceParameter F.s₀.val F.bStar) (D : AdaptedInfraredCutoffData),
          S2PhysicalChart F y D →
          ‖D.A.symm.toContinuousLinearMap‖ ≤ I ∧ ‖D.A.toContinuousLinearMap‖ ≤ M ∧
          ∀ (z Z : ℕ → ℝ), z 0 = 0 → Z 0 = 1 →
            (∀ j, Z (j + 1) = Z j * (1 + z (j + 1))) →
            ∀ j, (∀ k ≤ j, |z k| ≤ η) →
              let dh := criticalHalfCutoff D
              let χ₀ := adaptedInfraredCutoff D 0
              SourceRGShellBounds D j κ c₁ cΓ
                (criticalCausalShells dh (criticalMatchingShell dh χ₀ false) z Z false j) := by
  obtain ⟨I, M, T, _, _, E, Q, hI, hM, hT, _, _, hE, hQ, hPhysical⟩ :=
    movingC3Correction_physicalJets_of_supportBound B hB
  let Index := {x : (w : LiquidHoneycombWeights) ×
      (F : DressedDispersionSourceFastFamily) ×
      DressedSourceParameter F.s₀.val F.bStar × AdaptedInfraredCutoffData //
    x.2.1.source.chart = (kasteleynDressedDispersionSourceDataC3 x.1).chart ∧
    firstStepFamilyMovingSupportConstant x.2.1.source ≤ B ∧ x.2.1.s₀.val ≤ T ∧
    S2PhysicalChart x.2.1 x.2.2.1 x.2.2.2}
  let D (x : Index) := x.val.2.2.2
  have hProfileAt (x : Index) : x.val.2.1.source.chart.chi = unitProfile := by
    rw [x.property.1]
    rfl
  have hProfile (x : Index) : (D x).shell.chi = unitProfile := by
    have hPhysicalChart := x.property.2.2.2
    exact (funext hPhysicalChart.2.2.2.2.2).trans (hProfileAt x)
  have hChart (x : Index) := hPhysical x.val.1 x.val.2.1
    (by rw [x.property.1]; rfl) (hProfileAt x) x.property.2.1 x.property.2.2.1
    x.val.2.2.1 (D x) x.property.2.2.2
  obtain ⟨η, S, κ, c₁, cΓ, γ, hη, hS, hκ, hc₁, hcΓ, _, hShell⟩ :=
    coefficientRgSmallOuterCausalShells_uniform_of_scaledHigherDerivatives D
      unitProfile TiltedIsing.Impl.Reference.GMT17Native.unitProfile_gevrey hProfile
      hM hI hE hQ (fun x => (hChart x).2.1) (fun x => (hChart x).1)
        (fun x => (hChart x).2.2.1)
  refine ⟨I, M, η, min T S, κ, c₁, cΓ, hI, hM, hη, lt_min hT hS, hκ, hc₁, hcΓ, ?_⟩
  intro w F hw hF hs y O hO
  let x : Index := ⟨⟨w, F, y, O⟩, hw, hF, hs.trans (min_le_left _ _), hO⟩
  have hScale : (D x).shell.dStar.val ≤ S := by
    change O.shell.dStar.val ≤ S
    rw [hO.1]
    exact hs.trans (min_le_right _ _)
  exact ⟨(hChart x).1, (hChart x).2.1, fun z Z hz hZ hrec j hRatio =>
    (hShell x hScale z Z hz hZ hrec j hRatio).1⟩

set_option backward.isDefEq.respectTransparency false in
/-- Choose the flow and vacuum calculi before the C.3 outer scale. -/
theorem hmsosI103SampledShellBudget_of_supportBoundC3
    (B H κMax activity : ℝ) (hB : 0 < B) (hH : 0 < H) (hκMax : 0 < κMax)
    (hActivity : 0 < activity) :
    letI := lastMode_commonF54SamplingKernel
    ∃ I lo cPlanar η S : ℝ, ∃ C Cvac : JetFlowConstants,
      1 ≤ I ∧ 0 < lo ∧ 0 < cPlanar ∧ 0 < η ∧ 0 < S ∧ C.κ ≤ κMax ∧
      C.cΓ = lastMode_physicalShellGramCost H I lo C.c₁ cPlanar ∧
      Cvac.κ = C.κ ∧ (5 / 4 : ℝ) * C.ρ ≤ Cvac.ρ ∧
      JetFlowCalculusBounds C ∧ JetFlowCalculusBounds Cvac ∧
      4 * Cvac.ρ * Real.sqrt S ≤ activity ∧
      ∀ (w : LiquidHoneycombWeights) (F : DressedDispersionSourceFastFamily),
        F.source.chart = (kasteleynDressedDispersionSourceDataC3 w).chart →
        firstStepFamilyMovingSupportConstant F.source ≤ B → F.s₀.val ≤ S →
        4 * Cvac.ρ * Real.sqrt F.s₀.val ≤ activity ∧
        ∀ (y : DressedSourceParameter F.s₀.val F.bStar) (D : AdaptedInfraredCutoffData),
          S2PhysicalChart F y D →
          Real.sqrt 2 * ‖D.A.toContinuousLinearMap‖ * ((2 * Real.pi) * H) ≤ lo ∧
          ‖jetAdaptedMomentumInverse D‖ ≤ I ∧
          ∀ history : SourceCriticalHistory,
            let R := criticalCausalNormalization (criticalCanonicalNormalizationJet D history.lambda)
            let g := criticalCausalShells (criticalHalfCutoff D)
              (criticalMatchingShell (criticalHalfCutoff D) (adaptedInfraredCutoff D 0) false)
              R.z R.Z false
            let ζ j := 1 + (R.z (j + 1) : ℂ)
            (∀ j, |R.z (j + 1)| ≤ η) →
              LastModeSampledF54ShellBudget D g ζ H lo C ∧
              (∀ j, SourceRGShellBounds D j C.κ C.c₁ cPlanar (g j)) ∧
              ∀ j, ‖ζ j - 1‖ ≤ Cvac.ε₀ ∧
                SourceRGShellBounds D j Cvac.κ Cvac.c₁ Cvac.cΓ (g j) := by
  obtain ⟨I₀, M, η₀, S₀, κ, c₁, cΓ, hI₀, hM, hη₀, hS₀, hκ, hc₁, hcΓ, bounds⟩ :=
    coefficientRgSampledPhysicalShells_of_supportBoundC3 B hB
  let e := Complex.equivRealProdCLM
  let I := 1 + ‖e.symm.toContinuousLinearMap‖ * I₀ * ‖e.toContinuousLinearMap‖
  have hI : 1 ≤ I := le_add_of_nonneg_right (by positivity)
  let lo := Real.sqrt 2 * M * ((2 * Real.pi) * H)
  have hlo : 0 < lo := by dsimp [lo]; positivity
  obtain ⟨η₁, C, Cvac, hη₁, hCalc, hGram, hκMax', hκVac, _, hρ, hCalcVac, budget⟩ :=
    lastMode_sampledF54ShellBudget_of_planarBounds H lo I κ c₁ cΓ κMax
      hH hlo hI hκ hc₁ hcΓ hκMax
  let A := activity / (4 * Cvac.ρ)
  have hA : 0 < A := div_pos hActivity
    (mul_pos (by norm_num) (zero_lt_one.trans_le Cvac.rho_ge_one))
  let S := min S₀ (A ^ 2)
  have hS : 0 < S := lt_min hS₀ (by positivity)
  have hReserve : 4 * Cvac.ρ * Real.sqrt S ≤ activity := by
    have hsqrt := Real.sqrt_le_sqrt (min_le_right S₀ (A ^ 2))
    rw [Real.sqrt_sq hA.le] at hsqrt
    exact (mul_le_mul_of_nonneg_left hsqrt (by positivity [Cvac.rho_ge_one])).trans_eq
      (mul_div_cancel₀ _ (by positivity [Cvac.rho_ge_one]))
  let η := min η₀ η₁
  refine ⟨I, lo, cΓ, η, S, C, Cvac, hI, hlo, hcΓ, lt_min hη₀ hη₁, hS,
    hκMax', hGram, hκVac, hρ, hCalc, hCalcVac, hReserve, ?_⟩
  intro w F hw hSupport hs
  refine ⟨(mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hs)
    (by positivity [Cvac.rho_ge_one])).trans hReserve, ?_⟩
  intro y D hChart
  obtain ⟨hInv₀, hForward, hShell⟩ := bounds w F hw hSupport (hs.trans (min_le_left _ _)) y D hChart
  have hInv : ‖jetAdaptedMomentumInverse D‖ ≤ I := by
    unfold jetAdaptedMomentumInverse
    refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
    change ‖e.symm.toContinuousLinearMap‖ *
      ‖D.A.symm.toContinuousLinearMap.comp e.toContinuousLinearMap‖ ≤ I
    refine (mul_le_mul_of_nonneg_left (ContinuousLinearMap.opNorm_comp_le _ _) (norm_nonneg _)).trans ?_
    refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hInv₀ (norm_nonneg _))
      (norm_nonneg _)).trans ?_
    simp only [I, mul_assoc]
    linarith
  have hMap : Real.sqrt 2 * ‖D.A.toContinuousLinearMap‖ * ((2 * Real.pi) * H) ≤ lo :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hForward (Real.sqrt_nonneg _)) (by positivity)
  refine ⟨hMap, hInv, ?_⟩
  intro history R g ζ hz
  have hRatio (j : ℕ) : |R.z j| ≤ η₀ := by
    cases j with
    | zero => rw [R.z_zero, abs_zero]; exact hη₀.le
    | succ j => exact (hz j).trans (min_le_left _ _)
  have hPlanar (j : ℕ) : SourceRGShellBounds D j κ c₁ cΓ (g j) :=
    hShell R.z R.Z R.z_zero R.Z_zero (fun k => (R.step k).2) j (fun k _ => hRatio k)
  have hNorm (j : ℕ) : ‖ζ j - 1‖ ≤ η₁ := by
    dsimp only [ζ]
    rw [add_sub_cancel_left, Complex.norm_real, Real.norm_eq_abs]
    exact (hz j).trans (min_le_right _ _)
  exact budget D g ζ hInv (lastMode_outerShell_chartRadius_lt_pi D 0) hNorm hPlanar

/-- Apply a fixed C.3 frame budget to the same physical sampled member. -/
theorem LastModeSampledFrameCalculus.supports_of_physicalShellsC3
    {H : ℝ} (B : LastModeSampledFrameCalculus H) {W : Set NormalizedLiquidWeight}
    (F : W → DressedDispersionSourceExactZeroFamily) (s : {x : ℝ // 0 < x})
    (hscale : ∀ w, (F w).s₀.val = s.val)
    (hchart : ∀ w, (F w).source.chart = (kasteleynDressedDispersionSourceDataC3 w.val.toLiquidHoneycombWeights).chart)
    (shells : ∀ (w : W) (y : DressedSourceParameter (F w).s₀.val (F w).bStar)
        (D : AdaptedInfraredCutoffData),
      S2PhysicalChart (F w).toFast y D →
      Real.sqrt 2 * ‖D.A.toContinuousLinearMap‖ * ((2 * Real.pi) * H) ≤ B.lo ∧
      ‖jetAdaptedMomentumInverse D‖ ≤ B.inverseBound ∧
      ∀ history : SourceCriticalHistory,
        let R := criticalCausalNormalization (criticalCanonicalNormalizationJet D history.lambda)
        let g := criticalCausalShells (criticalHalfCutoff D)
          (criticalMatchingShell (criticalHalfCutoff D) (adaptedInfraredCutoff D 0) false)
          R.z R.Z false
        let ζ j := 1 + (R.z (j + 1) : ℂ)
        (∀ j, |R.z (j + 1)| ≤ B.ratioCap) →
        LastModeSampledF54ShellBudget D g ζ H B.lo B.flow ∧
        (∀ j, SourceRGShellBounds D j B.flow.κ B.flow.c₁ B.planarGram (g j)) ∧
        ∀ j, ‖ζ j - 1‖ ≤ B.vacuum.ε₀ ∧
          SourceRGShellBounds D j B.vacuum.κ B.vacuum.c₁ B.vacuum.cΓ (g j)) :
    B.SupportsC3 F s := by
  intro w M hs hχ
  let P := (F w).physicalSetup M.param
  have hA (q : ℝ × ℝ) : M.chart.A q = physicalDispersionCoordinateMap P q := by
    rw [M.coordinate_eq]
    change dressedSourceAdaptedCoordinateMap (F w).toSmall M.param q =
      physicalDispersionCoordinateMap P q
    simp [P, dressedSourceAdaptedCoordinateMap, physicalDispersionLinearPlusCLM_apply,
      DressedDispersionSourceExactZeroFamily.physicalSetup, physicalDispersionCoordinateMap]
  have hp : M.chart.shell.p = movingFirstStepFermiPoints (F w).toFast M.param := by
    funext ν
    fin_cases ν
    · exact M.centers_eq.1
    · exact M.centers_eq.2
  have hχP : P.chi = unitProfile := by
    change (F w).source.chart.chi = _
    rw [hchart w]
    rfl
  have hc : S2PhysicalChart (F w).toFast M.param M.chart := by
    refine ⟨Subtype.ext (hs.trans (hscale w).symm), hp, congrFun M.symbol_eq, ?_, hA,
      congrFun (hχ.trans hχP.symm)⟩
    intro q
    rw [M.chart.linear_plus_coordinates, hA q]
    change ((physicalDispersionLinearPlus P q).re : ℂ) +
      Complex.I * ((physicalDispersionLinearPlus P q).im : ℂ) = physicalDispersionLinearPlus P q
    simpa only [mul_comm Complex.I] using Complex.re_add_im (physicalDispersionLinearPlus P q)
  obtain ⟨hForward, hInv, hShell⟩ := shells w M.param M.chart hc
  exact ⟨hForward, fun hz => ⟨hInv, hShell M.history hz⟩⟩

end TiltedIsing.Impl.Transfer
