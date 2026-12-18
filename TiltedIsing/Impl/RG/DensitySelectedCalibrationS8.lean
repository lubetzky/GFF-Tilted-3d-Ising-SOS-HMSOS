-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.DensitySelectedCalibrationOn
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorUVSectionS8ExplicitComparisonCaps

/-! # The density calibration on the stopped S-8 selection -/

public section

namespace TiltedIsing.Impl.RG

open Dimers Filter Lozenge Packet3 Weak51
open scoped ENNReal NNReal

/-- Uniform shell-zero approximation by the positive bare phase on the
fixed selected trajectory. The error constant precedes temperature and
the two flavor and edge choices. -/
@[expose] def P188.Selection.InitialDensityCalibration
    {F : Family} {W : CoefficientRgCompactLiquidWeightSet} {support : P188.Pos}
    (P : P188.Selection F W support) : Prop :=
    ∃ C > 0, P188.Along P fun {β x y hb hx w} d (T : Packet8NativeTrajectoryAt hb hx w d) =>
      ∀ r : Fin 3, ∀ ω : Fin 2,
        ‖T.density 0 r ω - (coefficientRgLiquidEdgeWeight w r : ℂ) *
          Complex.exp (Complex.I * (Height.heightTestAngle
            (packet8ModeMomentum (WithLp.toLp 2 ![(T.native.shell.p ω).1, (T.native.shell.p ω).2]))
            (honeycombNeighborCoord (0, 0) r) : ℂ))‖ ≤ C * d

/-- The receiver guards fix the outer line, Gram and spatial reserves on
the stopped member used by the density calibration. -/
theorem P188.Selection.density_zero_close_along_of_s8ReceiverGuards
    {F : Family} (hF : Admissible F) (hP : HoneycombTorusParitySignInput)
    (hL : FreeLiquidLawExistenceInput)
    {W : CoefficientRgCompactLiquidWeightSet} (S : S8Selection F W)
    (P : P188.Selection F W S.support) (hs : P.s = S.s) (hb : P.b = S.b)
    (hPacket : HEq P.P S.P) (hε : P.ε = S.ε) (ha : P.a = S.A)
    {p : P188.Pos} (hG : S8SelectedReceiverGuards S p)
    {lo ext ρW : ℝ} {hlo : 0 < lo} {hExt : 0 < ext} {hρW : 0 < ρW}
    {hFree : ∀ i : W.weights, p.val ≤ freeDimerPressure i.val}
    (hComparison : S8SelectedExplicitComparisonCaps S hL hP p hlo hExt hρW hFree)
    (hDegree : 2 * S.ρ * Real.sqrt S.s.val ≤ S.markDegree.val)
    (hRate : P.q.val ≤ min F.D.c₀ ((3 * p.val / 32) * F.D.c₀))
    {a c K : P188.Pos} {R σ : ℝ≥0} (hR : 0 < R) (hσ : 0 < σ)
    (hRun : P188.Along P fun d T =>
      ‖T.parameter.val‖ ≤ S.Y * d ∧ P188.Corrected T a c K R ∧
        firstBulkSourceMarkedNorm T.bulk T.spatialWeight T.fieldWeight σ < ⊤) :
    P.InitialDensityCalibration := by
  obtain ⟨Ci, Cg, _, hCi, hCg, hGram, hShell⟩ := hG.correctionShell
  have hρ : 0 < S.ρ := (by norm_num : (0 : ℝ) < 2).trans_le S.rho
  have hc : 1 ≤ S.markDegree.val := by
    change 1 ≤ 16 / S.ε.val
    exact (le_div_iff₀ S.ε.property.1).mpr (by linarith [S.ε.property.2])
  let η := S.A.val - 2 * S.κ.val * Real.sqrt S.s.val
  have hη : 0 < η := sub_pos.mpr hG.spatialMargin
  have hSpace : 2 * S.κ.val * Real.sqrt S.s.val + η ≤ S.A.val := by dsimp [η]; linarith
  have hRatio : Real.sqrt Cg / S.ρ ≤ 1/16 :=
    (div_le_iff₀ hρ).mpr (by linarith only [hGram])
  have hHalf : Real.sqrt (1 / 2 : ℝ) ≤ 23 / 32 :=
    (Real.sqrt_le_iff).2 (by norm_num)
  have hBranch : Real.sqrt (1 / 2 : ℝ) + 4 * (Real.sqrt Cg / S.ρ) ≤ 1 := by
    linarith only [hHalf, hRatio]
  have hSelf : Real.sqrt (1 / 2 : ℝ) + Real.sqrt Cg / S.ρ ≤ 4 / 5 := by
    linarith only [hHalf, hRatio]
  cases P with
  | mk ε s b packet space B q start cold pick =>
    dsimp only at hs hb hPacket hε ha
    subst s b ε space
    have hPacketEq := eq_of_heq hPacket
    subst packet
    let P : P188.Selection F W S.support := ⟨S.ε, S.s, S.b, S.P, S.A, B, q, start, cold, pick⟩
    have hPair : P188.Along P fun _ T =>
        Nonempty (JetKernelTreeShellControl (sourceRGShellPairing T.outer
          (movingNativeCorrectionSymbol T.outer)) S.κ.val (infraredScale T.outer.shell 0) Ci Cg) := by
      exact Eventually.of_forall fun β h ξ i sites => (hShell i (pick β h ξ i sites).1.val).1
    exact P.density_zero_close_along_of_prescribedExponent hF hP hL S.κ hc hρ p.property hη
      S.yNonneg hCi hCg hFree hComparison.outer hComparison.spatial hSpace hG.scale_le_one
      hDegree hG.degree_le hRate hBranch hSelf hR hσ hRun hPair

end TiltedIsing.Impl.RG
