-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CoefficientRgSampledUniformSmallOuterShells
public import TiltedIsing.Impl.Transfer.LastModeF54SampledShellBudget
import TiltedIsing.Impl.RG.CriticalFlowCanonicalNormalization
import TiltedIsing.Impl.Transfer.LastModeMovingQuotientShellBounds
import Mathlib.Tactic

/-! # A sampled vacuum degree reserve chosen before the outer scale -/

public section

namespace TiltedIsing.Impl.Transfer

open RG Dimers

set_option backward.isDefEq.respectTransparency false in
/-- A uniform first-step support multiplier and a shape bound give 
calculi whose vacuum degree is chosen before the small outer scale. The
same choice pays the initial trim degree reserve and applies to the causal
shells at every physical stop (Lemma 5.27 [`lem:moving-first-integration`]; the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]). -/
theorem hmsosI103SampledShellBudget_of_supportBound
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
        F.source.chart = kasteleynFamilyChart w →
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
    coefficientRgSampledPhysicalShells_of_supportBound B hB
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

end TiltedIsing.Impl.Transfer
