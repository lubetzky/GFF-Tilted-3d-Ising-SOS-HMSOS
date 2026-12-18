-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.DensityCalibrationFromDiscMass
import TiltedIsing.Impl.RG.BulkFirstStepRates

/-! # Uniform positive-phase calibration on the selected run -/

public section

namespace TiltedIsing.Impl.RG

open Dimers Filter Lozenge Packet3 Weak51
open scoped ENNReal NNReal

/-- The positive bare phase approximates the selected shell-zero density
to order `d`. The outer norm and its smallness follow from the compensated
endpoint and the parameter bound on the same selected run. -/
theorem P188.Selection.density_zero_close_along_of_prescribedExponent
    {F : Family} (hF : Admissible F) (hP : HoneycombTorusParitySignInput)
    (hL : FreeLiquidLawExistenceInput)
    {W : CoefficientRgCompactLiquidWeightSet} {support : P188.Pos}
    (S : P188.Selection F W support) {c P₀ ρ η Y c₁ cΓ : ℝ} (κ : P188.Pos)
    (hc : 1 ≤ c) (hρ : 0 < ρ) (hP₀ : 0 < P₀) (hη : 0 < η) (hY : 0 ≤ Y)
    (hc₁ : 0 < c₁) (hcΓ : 0 < cΓ)
    (hFree : ∀ i : W.weights, P₀ ≤ freeDimerPressure i.val)
    (hOuter : VacuumPlanarMemberOuterCap S.P.C c P₀)
    (hSpatial : S.a.val ≤ min (min (min S.P.C.externalExponent S.P.C.rowExponent) 1 / 2)
      (P₀ / 48) / 2)
    (hSpace : 2 * κ.val * Real.sqrt S.s.val + η ≤ S.a.val)
    (hScale : S.s.val ≤ 1) (hDegree : 2 * ρ * Real.sqrt S.s.val ≤ c)
    (hOrdDegree : ρ ≤ S.ε.val⁻¹)
    (hRate : S.q.val ≤ min F.D.c₀ ((3 * P₀ / 32) * F.D.c₀))
    (hBranch : Real.sqrt (1 / 2 : ℝ) + 4 * (Real.sqrt cΓ / ρ) ≤ 1)
    (hSelf : Real.sqrt (1 / 2 : ℝ) + Real.sqrt cΓ / ρ ≤ 4 / 5)
    {a cMark K : P188.Pos} {R σ : ℝ≥0} (hR : 0 < R) (hσ : 0 < σ)
    (hRun : P188.Along S fun d T =>
      ‖T.parameter.val‖ ≤ Y * d ∧ P188.Corrected T a cMark K R ∧
        firstBulkSourceMarkedNorm T.bulk T.spatialWeight T.fieldWeight σ < ⊤)
    (hPair : P188.Along S fun _ T =>
      Nonempty (JetKernelTreeShellControl (sourceRGShellPairing T.outer
        (movingNativeCorrectionSymbol T.outer)) κ.val (infraredScale T.outer.shell 0) c₁ cΓ)) :
    ∃ C > 0, P188.Along S fun {β x y hb hx w} d (T : Packet8NativeTrajectoryAt hb hx w d) =>
      ∀ r : Fin 3, ∀ ω : Fin 2,
        ‖T.density 0 r ω - (coefficientRgLiquidEdgeWeight w r : ℂ) *
          Complex.exp (Complex.I * (Height.heightTestAngle
            (packet8ModeMomentum (WithLp.toLp 2 ![(T.native.shell.p ω).1, (T.native.shell.p ω).2]))
            (honeycombNeighborCoord (0, 0) r) : ℂ))‖ ≤ C * d := by
  have hLine : κ.val * Real.sqrt S.s.val ≤ S.a.val / 2 := by linarith [hη]
  obtain ⟨B, I, hB, hI, hMass⟩ :=
    S.initialDiscMasses_along_of_prescribedExponent hF hP hL hc κ.property.le hρ.le hP₀
      hFree hOuter hSpatial hLine hDegree hRate
  let A := 16 * (1 + 4 / η^2 + 24 / η^4) * (S.s.val^2)⁻¹ + (6 * ρ^2 + ρ^4) * Y
  let C := (2 * S.s.val / ρ^2) * B +
    (4 / ρ^2) * jetKernelOneStepSelfConstant * (Real.sqrt cΓ / ρ)^2 * S.s.val * B +
    S.s.val / ρ^2 * (2 * (c₁ / cΓ)) * A * I
  have hColdLimit : Tendsto (fun β => ((c₁ / cΓ) * A) *
      coefficientRgMovingScale S.B.val S.q.val β) atTop (nhds 0) := by
    simpa only [mul_zero, coefficientRgMovingScale] using
      (firstBulkRate_tendsto_zero S.B.val S.q.val S.q.property).const_mul ((c₁ / cΓ) * A)
  have hCold := hColdLimit.eventually_le_const (by norm_num : (0 : ℝ) < 1 / 2)
  refine ⟨max 1 C, zero_lt_one.trans_le (le_max_left ..), ?_⟩
  unfold P188.Along at hRun hMass hPair ⊢
  filter_upwards [hRun, hMass, hPair, hCold] with β hRun hMass hPair hCold
  intro h ξ i sites r ω
  let T := P188.run S β h ξ i sites
  let d := coefficientRgMovingScale S.B.val S.q.val β
  obtain ⟨hParameter, hCorrected, hMarked⟩ := hRun h ξ i sites
  have hd : 0 ≤ d := by unfold d coefficientRgMovingScale; positivity [S.B.property]
  have hNorm := T.outerInput_norm_le_of_markedZero κ hη hρ.le hOrdDegree hd hScale hSpace hParameter
  change T.outerInput.normAt κ.val ρ (infraredScale T.outer.shell 0) ≤ ENNReal.ofReal (A * d) at hNorm
  have hFinite : T.outerInput.FiniteAt κ.val ρ (infraredScale T.outer.shell 0) :=
    hNorm.trans_lt ENNReal.ofReal_lt_top
  have hOrd : (T.outerInput.normAt κ.val ρ (infraredScale T.outer.shell 0)).toReal ≤ A * d :=
    (ENNReal.toReal_mono ENNReal.ofReal_ne_top hNorm).trans_eq (ENNReal.toReal_ofReal
      (mul_nonneg (by dsimp [A]; positivity) hd))
  have hSmall : (c₁ / cΓ) *
      (T.outerInput.normAt κ.val ρ (infraredScale T.outer.shell 0)).toReal ≤ 1 / 2 := by
    refine (mul_le_mul_of_nonneg_left hOrd (div_nonneg hc₁.le hcΓ.le)).trans ?_
    rw [← mul_assoc]
    exact hCold
  obtain ⟨hDefect, hFull⟩ := hMass h ξ i sites r
  have hCal := T.density_zero_close_of_discMasses hR hCorrected hσ hMarked r ω κ.property.le hρ
    hBranch hSelf (hPair h ξ i sites) hFinite hSmall hOrd hDefect hFull
  rw [show infraredScale T.outer.shell 0 = S.s.val from T.outerScale_zero_eq] at hCal
  exact hCal.trans (mul_le_mul_of_nonneg_right (le_max_right 1 C) hd)

end TiltedIsing.Impl.RG
