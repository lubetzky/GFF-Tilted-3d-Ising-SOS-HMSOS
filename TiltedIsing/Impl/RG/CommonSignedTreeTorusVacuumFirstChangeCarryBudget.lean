-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusUVCorrectionKernelBudget
import all TiltedIsing.Impl.RG.CommonSignedTreeTorusUVCorrectionKernelBudget
import all TiltedIsing.Impl.RG.CoefficientRgSourceInitialOutgoingMajorant
import Mathlib.Tactic

/-! # Common numerical mass for the carried marked sector -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Classical Lozenge
open scoped ENNReal NNReal

/-- The carried marked child has a chart-uniform sector budget at
each positive source order. The inverse scale and the degree series
are paid from a common scale floor and a strict degree-ratio cap. -/
theorem physicalUVCorrection_carrySector_mass_le_of_commonCaps
    {sMin dMax : ℝ} (hsMin : 0 < sMin) (hdMax₀ : 0 ≤ dMax) (hdMax : dMax < 1)
    (Bmax : ℝ≥0∞) (hBmax : Bmax < ⊤)
    (c : {x : ℝ // 0 < x}) (σ : ℝ≥0) (hσ : 0 < σ) :
    ∀ [LinearOrder FieldOccurrence] (O : AdaptedInfraredCutoffData) (V : JetKernel O.shell.p)
    (w : Finset FieldOccurrence → FirstBulkSourceMultiIndex → ℂ)
    (a : {x : ℝ // 0 < x}) {κ ρ : ℝ},
    0 ≤ κ → 0 < ρ →
    let s := infraredScale O.shell 0
    sMin ≤ s → s ≤ 1 → κ * Real.sqrt s ≤ a.val →
    V.FiniteAt κ ρ s → firstBulkSourceMarkedNorm w a c σ ≤ Bmax →
    2 * ρ * Real.sqrt s / min 1 c.val ≤ dMax →
    ∀ {m : ℕ}, 0 < m → ∀ typ : Fin m → Fin 3,
      let U : SourceWord → Raw := fun e => match e with
        | [] => V.value
        | b :: bs => firstStepOrderedSourceEndpoint w O.shell.p (b,bs)
      let row := correctionSectorRow U typ κ ρ (s/2)
      Summable row ∧ (∑' z, row z) ≤
        (16 * Bmax.toReal * (sMin^2)⁻¹ * ((σ : ℝ)⁻¹)^m) * (dMax^2 / (1-dMax)) := by
  intro inst O V w a κ ρ hκ hρ s hsMin' hs₁ hScale hV hW hDegree m hm typ U row
  have hs : 0 < s := hsMin.trans_le hsMin'
  have hn : Summable row :=
    physicalUVCorrection_carrySector_summable_of_markedNorm O V w a c σ hσ Bmax hBmax hW
      hκ hρ hs₁ hScale hV (hDegree.trans_lt hdMax) hm typ
  let d := 2*ρ*Real.sqrt s / min 1 c.val
  have hd : 0 ≤ d := div_nonneg (by positivity) (le_min zero_le_one c.property.le)
  let K := 16 * Bmax.toReal * (sMin^2)⁻¹ * ((σ : ℝ)⁻¹)^m
  let f (n : ℕ) := K * dMax^(n+2)
  have hf : Summable f := ((summable_nat_add_iff 2).mpr
    (summable_geometric_of_lt_one hdMax₀ hdMax)).mul_left K
  have h₀ (z : Σ n, CorrectionPositiveWord n m) : 0 ≤ row z :=
    correctionSector_nonneg U typ κ hρ.le (by positivity) z
  have hSigma := (summable_sigma_of_nonneg h₀).mp hn
  have hBound (n : ℕ) : (∑' z, row ⟨n,z⟩) ≤ f n := by
    let aₙ := 4 * ((s^2)⁻¹ * ρ^(n+2) * (Real.sqrt s)^(n+2))
    let rel := correctionRelativeSourceMass U (0 : Fin (n+2)) typ κ s
    have hRel := physicalUVCorrection_carryDegree_le_of_markedNorm O V w a c σ hσ Bmax hBmax hW
      hκ hρ hs₁ hScale hV hm typ n
    have ht : (∑' z, row ⟨n,z⟩) ≤
        aₙ * (sourceRGInitialMarkedChildBudget c σ Bmax (n+2) m / ((n+2).factorial : ℝ)) := by
      refine ((hSigma.1 n).tsum_le_tsum
        (correctionSector_half_le U typ hκ hρ.le hs) (hRel.1.mul_left aₙ)).trans ?_
      rw [tsum_mul_left]
      exact mul_le_mul_of_nonneg_left hRel.2 (by positivity)
    have he : aₙ * (sourceRGInitialMarkedChildBudget c σ Bmax (n+2) m / ((n+2).factorial : ℝ)) =
        (16 * Bmax.toReal * (s^2)⁻¹ * ((σ : ℝ)⁻¹)^m) * d^(n+2) := by
      rw [initialMarkedChildBudget_div_factorial c σ hσ Bmax]
      simp only [aₙ, d, div_eq_mul_inv, mul_pow]
      ring
    rw [he] at ht
    refine ht.trans (mul_le_mul ?_ ?_ (pow_nonneg hd _) (by dsimp only [K]; positivity))
    · have hi : (s^2)⁻¹ ≤ (sMin^2)⁻¹ := by
        simpa only [one_div] using one_div_le_one_div_of_le (pow_pos hsMin 2)
          (pow_le_pow_left₀ hsMin.le hsMin' 2)
      unfold K
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hi (by positivity))
        (by positivity)
    · exact pow_le_pow_left₀ hd hDegree _
  refine ⟨hn, ?_⟩
  rw [hn.tsum_sigma]
  refine (hSigma.2.tsum_le_tsum hBound hf).trans_eq ?_
  dsimp only [f]
  rw [tsum_mul_left]
  simp only [pow_add, tsum_mul_right, tsum_geometric_of_lt_one hdMax₀ hdMax]
  ring

end TiltedIsing.Impl.RG.Packet3

