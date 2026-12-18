-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumCorrectionRootBudget
import all TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumCorrectionRootBudget
import all TiltedIsing.Impl.RG.CommonSignedTreeTorusUVCorrectionKernelBudget
import all TiltedIsing.Impl.RG.CoefficientRgSourceInitialOutgoingMajorant
import Mathlib.Tactic

/-! # Absolute outer activity in the incoming engineering units -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open scoped ENNReal NNReal

/-- The ordinary and marked outer reserves pay the raw relative sector
at the incoming scale. This supplies the individual history envelope used
in the signed exhaustion. -/
theorem allWord_outerSector_summable_of_outerCaps
    [LinearOrder FieldOccurrence]
    (O : AdaptedInfraredCutoffData) (V : JetKernel O.shell.p)
    (w : Finset FieldOccurrence → FirstBulkSourceMultiIndex → ℂ)
    (a c : {x : ℝ // 0 < x}) (σ : ℝ≥0) (hσ : 0 < σ)
    (B : ℝ≥0∞) (hB : B < ⊤) (hMarked : firstBulkSourceMarkedNorm w a c σ ≤ B)
    {κ ρ : ℝ} (hκ : 0 ≤ κ) (hρ : 0 < ρ)
    (hs₁ : infraredScale O.shell 0 ≤ 1)
    (hScale : κ * Real.sqrt (infraredScale O.shell 0) ≤ a.val)
    (hV : V.FiniteAt κ ρ (infraredScale O.shell 0))
    (hd : 2 * ρ * Real.sqrt (infraredScale O.shell 0) / min 1 c.val < 1)
    {m : ℕ} (typ : Fin m → Fin 3) :
    let s := infraredScale O.shell 0
    let U : SourceWord → Raw := fun e => match e with
      | [] => V.value
      | b :: bs => firstStepOrderedSourceEndpoint w O.shell.p (b,bs)
    Summable (correctionSectorRow U typ κ ρ s) := by
  intro s U
  have hs : 0 < s := div_pos O.shell.dStar.property (by positivity)
  let scale (n : ℕ) := (s^2)⁻¹ * ρ^(n+2) * (Real.sqrt s)^(n+2)
  let row (n : ℕ) := correctionRelativeSourceMass U (0 : Fin (n+2)) typ κ s
  let S (n : ℕ) (z : CorrectionPositiveWord n m) := correctionSectorRow U typ κ ρ s ⟨n,z⟩
  have hscale (n : ℕ) : 0 ≤ scale n := by unfold scale; positivity
  have he (n : ℕ) (z : CorrectionPositiveWord n m) : S n z = scale n * row n z := by
    unfold S correctionSectorRow scale row
    rw [initialOutgoingEngineering_eq (n+2) hs]
  have hS (n : ℕ) (z : CorrectionPositiveWord n m) : 0 ≤ S n z :=
    correctionSector_nonneg U typ κ hρ.le hs.le ⟨n,z⟩
  change Summable (fun z : Σ n, CorrectionPositiveWord n m => S z.1 z.2)
  by_cases hm : m = 0
  · subst m
    let F (n : ℕ) := (V.degreeNorm κ s n).toReal
    have hF : Summable (fun n => scale n * F n) := by
      unfold JetKernel.FiniteAt JetKernel.normAt at hV
      refine (ENNReal.summable_toReal hV.ne).congr (fun n => ?_)
      rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)]
      unfold scale F
      rw [initialOutgoingEngineering_eq (n+2) hs]
      push_cast
      rfl
    exact summable_weightedSigma_of_degreeBound S row scale F hscale hS
      (fun n z => (he n z).le) hF
      (vacuumPlanar_correctionCarry_ordinaryDegree_le O V w a c σ hσ B hB hMarked
        hκ hρ hs₁ hScale hV typ)
  · have hm' : 0 < m := Nat.pos_of_ne_zero hm
    let F (n : ℕ) := sourceRGInitialMarkedChildBudget c σ B (n+2) m / ((n+2).factorial : ℝ)
    let b := 2 * ρ * Real.sqrt s / min 1 c.val
    have hb : 0 ≤ b := div_nonneg (by positivity) (le_min zero_le_one c.property.le)
    have hF : Summable (fun n => scale n * F n) := by
      have hGeom : Summable (fun n : ℕ => b^(n+2)) :=
        (summable_nat_add_iff 2).mpr (summable_geometric_of_lt_one hb hd)
      refine (hGeom.mul_left (4 * B.toReal * (s^2)⁻¹ * ((σ : ℝ)⁻¹)^m)).congr (fun n => ?_)
      unfold scale F
      rw [initialMarkedChildBudget_div_factorial c σ hσ B]
      simp only [b,div_eq_mul_inv,mul_pow]
      ring
    exact summable_weightedSigma_of_degreeBound S row scale F hscale hS
      (fun n z => (he n z).le) hF
      (physicalUVCorrection_carryDegree_le_of_markedNorm O V w a c σ hσ B hB hMarked
        hκ hρ hs₁ hScale hV hm' typ)

end TiltedIsing.Impl.RG.Packet3

