-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.WardDifferentiatedWinding
import all TiltedIsing.Impl.Reference.ContinuumShellMass
import Mathlib.Tactic

public section

open MeasureTheory
open scoped ENNReal

namespace TiltedIsing.Impl.RG.Weak51.WardMerger

open TiltedIsing.Impl.Reference Packet7R1 GMT20Parameters

/-- The signed differentiated defect on the centered cell keeps both
the spatial decay needed for Haar integration and a volume-scale
winding factor. This is the integrated price of a marked tree edge. -/
theorem selectedWardDifferentiatedLine_weighted_winding
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b) :
    ∃ C A a κ₀ : ℝ, 0 < C ∧ 0 < A ∧ 0 < a ∧ 0 < κ₀ ∧
      ∀ (i : W.weights × DressedSourceParameter s.val b) (g : ℂ) (j : ℕ),
        let D := packet7C3SelectedChart P i
        let Q := packet7C3Parameters D
        let c := packet7InitialRadius D
        let R := ((2 : ℝ)^j)⁻¹
        ‖nativeStepRatio D g j‖ ≤ 1/2 →
        ∀ (L : ℝ), 1 ≤ R*L → ∀ (u v : ℕ), u+v ≤ 4 →
        ∀ (w : ℤˣ) (κ t : ℝ), 0 ≤ κ → κ ≤ κ₀ → 0 ≤ t → t ≤ R →
        let G := shellMultiPartial (shellInverseFourierInterpolation
          (Q.shellMultiplier c j (nativeStepRatio D g j) w)) (u,v)
        let T := absorbedTorusShellCoordinate Q c L j (nativeStepRatio D g j) w u v
        (∀ x : ℝ × ℝ, ‖x‖ ≤ L/2 →
          ‖T x - G x‖ ≤ A * R^(1+(u+v)) * Real.exp (-a * Real.sqrt (R*‖x‖)) *
            Real.exp (-a * Real.sqrt (R*L))) ∧
        (∫⁻ x in Metric.closedBall (0 : ℝ × ℝ) (L/2),
          ENNReal.ofReal (referenceUV_steinerEdgeWeight κ (t • x) 0) * ‖T x - G x‖ₑ) ≤
          ENNReal.ofReal (C * R^(1+(u+v)) / R^2 * Real.exp (-a * Real.sqrt (R*L))) := by
  obtain ⟨B, d, hB, hd, hShort⟩ := selectedWardDifferentiatedLine_winding_le P
  obtain ⟨M, δ, hM, hδ, hDom⟩ := selectedOrdinary_torusCoordinate_domination P
  let a := min (d/2) (3*δ/16)
  let A := max B (2*M)
  have ha : 0 < a := lt_min (by positivity) (by positivity)
  have hA : 0 < A := hB.trans_le (le_max_left _ _)
  obtain ⟨I, hI, hMass⟩ := weightedShellMass_of_decay (d := a) ha
  refine ⟨A*I, A, a, a/4, mul_pos hA hI, hA, ha, by positivity, ?_⟩
  intro i g j D Q c R hz L hrL u v huv w κ t hκ hcap ht htR G T
  have hR : 0 < R := inv_pos.mpr (pow_pos zero_lt_two _)
  have hL : 0 < L := pos_of_mul_pos_right (zero_lt_one.trans_le hrL) hR.le
  let H := A * R^(1+(u+v))
  let η := Real.exp (-a * Real.sqrt (R*L))
  let F (x : ℝ × ℝ) := ENNReal.ofReal (H * Real.exp (-a * Real.sqrt (R*‖x‖)))
  let W (x : ℝ × ℝ) := ENNReal.ofReal (referenceUV_steinerEdgeWeight κ (t • x) 0)
  have hH : 0 < H := by dsimp only [H]; positivity
  have hInd := hMass hR hH.le hκ hcap ht htR F (fun _ => le_rfl)
  have hPoint (x : ℝ × ℝ) (hx : ‖x‖ ≤ L/2) :
      ‖T x - G x‖ ≤ H * Real.exp (-a * Real.sqrt (R*‖x‖)) * η := by
    let X := Real.sqrt (R*‖x‖)
    let Y := Real.sqrt (R*L)
    have hX : 0 ≤ X := Real.sqrt_nonneg _
    have hY : 0 ≤ Y := Real.sqrt_nonneg _
    have hXY : X ≤ Y := Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left (by linarith) hR.le)
    have haδ : a ≤ 3*δ/16 := min_le_right _ _
    have had : a ≤ d/2 := min_le_left _ _
    have hDecay : ‖T x - G x‖ ≤ H * Real.exp (-(3*δ/4)*X) := by
      have h1 : |x.1| ≤ L/2 := (Real.norm_eq_abs x.1) ▸ (norm_fst_le x).trans hx
      have h2 : |x.2| ≤ L/2 := (Real.norm_eq_abs x.2) ▸ (norm_snd_le x).trans hx
      have h := hDom i j (nativeStepRatio D g j) hz w u v huv
      let envelope := M * R^(1+(u+v)) * Real.exp (-(3*δ/4)*X)
      have hPlane : ‖G x‖ ≤ envelope := by
        have he : Real.exp (-δ*X) ≤ Real.exp (-(3*δ/4)*X) :=
          Real.exp_le_exp.mpr (by nlinarith [mul_nonneg hδ.le hX])
        exact (h.1 x).trans (mul_le_mul_of_nonneg_left he (by positivity))
      have hTorus : ‖T x‖ ≤ envelope := h.2 hrL x h1 h2
      calc
        _ ≤ envelope + envelope := (norm_sub_le _ _).trans (add_le_add hTorus hPlane)
        _ = (2*M) * R^(1+(u+v)) * Real.exp (-(3*δ/4)*X) := by dsimp only [envelope]; ring
        _ ≤ _ := mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (le_max_right B (2*M)) (by positivity)) (by positivity)
    rw [mul_assoc, ← Real.exp_add]
    by_cases hshort : ‖x‖ ≤ L/4
    · refine (hShort i g j hz L hrL u v huv w x hshort).trans ?_
      exact mul_le_mul (mul_le_mul_of_nonneg_right (le_max_left B (2*M)) (by positivity))
        (Real.exp_le_exp.mpr (by
          change -d*Y ≤ -a*X + -a*Y
          linarith [mul_le_mul_of_nonneg_left hXY ha.le, mul_le_mul_of_nonneg_right had hY]))
        (Real.exp_pos _).le hH.le
    · have hYX : Y ≤ 2*X := by
        have hf := mul_le_mul_of_nonneg_left (le_of_lt (lt_of_not_ge hshort)) hR.le
        calc
          Y ≤ Real.sqrt (4*(R*‖x‖)) := Real.sqrt_le_sqrt (by linarith)
          _ = 2*X := by rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4)]; norm_num [X]
      exact hDecay.trans (mul_le_mul_of_nonneg_left
        (Real.exp_le_exp.mpr (by
          change -(3*δ/4)*X ≤ -a*X + -a*Y
          linarith [mul_le_mul_of_nonneg_left hYX ha.le, mul_le_mul_of_nonneg_right haδ hX,
            mul_nonneg ha.le hX]))
        hH.le)
  refine ⟨hPoint, ?_⟩
  calc
    _ ≤ ∫⁻ x in Metric.closedBall (0 : ℝ × ℝ) (L/2), W x * F x * ENNReal.ofReal η := by
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem (μ := (volume : Measure (ℝ × ℝ))) measurableSet_closedBall] with x hx
      have hx' : ‖x‖ ≤ L/2 := by simpa only [Metric.mem_closedBall, dist_zero_right] using hx
      rw [mul_assoc, ← ENNReal.ofReal_mul (by positivity), ← ofReal_norm]
      exact mul_le_mul' le_rfl (ENNReal.ofReal_le_ofReal (hPoint x hx'))
    _ ≤ ∫⁻ x, W x * F x * ENNReal.ofReal η := lintegral_mono' Measure.restrict_le_self le_rfl
    _ = (∫⁻ x, W x * F x) * ENNReal.ofReal η := lintegral_mul_const' _ _ ENNReal.ofReal_ne_top
    _ ≤ _ := (mul_le_mul' hInd le_rfl).trans_eq (by
      rw [← ENNReal.ofReal_mul (by positivity)]
      dsimp only [H, η]
      ring_nf)

end TiltedIsing.Impl.RG.Weak51.WardMerger
