-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.DensityCorrectedSeedDefect
public import TiltedIsing.Impl.RG.DensitySelectedCalibrationS8
import TiltedIsing.Impl.RG.DensitySelectedUniformDiscMass
import TiltedIsing.Impl.RG.DensityInitialBareDegree
import TiltedIsing.Impl.RG.DensityCalibrationFromDiscMass
import TiltedIsing.Impl.RG.BulkFirstStepRates

/-! # Uniform corrected singleton defect on the selected run -/

public section

namespace TiltedIsing.Impl.RG

open Dimers Filter Lozenge Packet3 Weak51
open scoped ENNReal NNReal

local instance selectedSeedFieldOrder : LinearOrder FieldOccurrence :=
  inferInstanceAs (LinearOrder (Fin 4 ×ₗ (ℤ ×ₗ ℤ)))

/-- A uniform seed bound in the anchored chart of the selected native run. -/
@[expose] def P188.Selection.InitialSingletonRemainder
    {F : Family} {W : CoefficientRgCompactLiquidWeightSet} {support : P188.Pos}
    (S : P188.Selection F W support) (κ ρ : ℝ) : Prop :=
  ∃ C > 0, P188.Along S fun d T =>
    ∀ r : Fin 3,
      Nonempty (HmsosSampledOneSourceInitialAt T.native κ ρ C d
        (sourceRGRawOneSource
          (sourceRGSourceFieldDifference T.native T.shells T.prescription T.compensated
            (T.sourceField (E := {(0, r)})) 0) (fun _ => 1)))

set_option backward.isDefEq.respectTransparency false in
/-- On the selected run the bare state and corrected singleton defect
obey one uniform bound in the physical anchored remainder chart. -/
theorem P188.Selection.initialSingletonRemainder_along_of_prescribedExponent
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
    (hDiscSpace : (2 * κ.val) * Real.sqrt S.s.val ≤ S.a.val / 2)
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
    S.InitialSingletonRemainder κ.val ρ := by
  obtain ⟨B, I, hB, hI, hMass⟩ :=
    S.initialDiscMasses_along_of_prescribedExponent hF hP hL hc (by positivity [κ.property]) hρ.le hP₀
      hFree hOuter hSpatial hDiscSpace hDegree hRate
  let A := 16 * (1 + 4 / η^2 + 24 / η^4) * (S.s.val^2)⁻¹ + (6 * ρ^2 + ρ^4) * Y
  have hA : 0 ≤ A := by unfold A; positivity
  obtain ⟨C, hC, hSeed⟩ :=
    hmsosSampledOneSourceInitialAt_of_outerDiscDefect κ.property hρ S.s.property hA hB.le hI.le hc₁ hcΓ
  have hDecay : Tendsto (coefficientRgMovingScale S.B.val S.q.val) atTop (nhds 0) :=
    firstBulkRate_tendsto_zero S.B.val S.q.val S.q.property
  have hDone := hDecay.eventually_le_const (by norm_num : (0 : ℝ) < 1)
  have hColdLimit : Tendsto (fun β => ((c₁ / cΓ) * A) *
      coefficientRgMovingScale S.B.val S.q.val β) atTop (nhds 0) := by
    simpa only [mul_zero, coefficientRgMovingScale] using
      (firstBulkRate_tendsto_zero S.B.val S.q.val S.q.property).const_mul ((c₁ / cΓ) * A)
  have hCold := hColdLimit.eventually_le_const (by norm_num : (0 : ℝ) < 1 / 2)
  refine ⟨C, hC, ?_⟩
  unfold P188.Along at hRun hMass hPair ⊢
  filter_upwards [hRun, hMass, hPair, hCold, hDone] with β hRun hMass hPair hCold hDone
  intro h ξ i sites r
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
  obtain ⟨⟨hDefect, hDefectBound⟩, ⟨hFull, hFullBound⟩⟩ := hMass h ξ i sites r
  let bare := movingFirstStepBareSingleEdge (F.D.slice β) β (ξ.val.1, ξ.val.2)
    (T.packetOne.K T.weight) T.parameter T.packetOne.packingSize
    (T.packetOne.packing T.weight) T.sites (hmsosSampledPlanarSourceEdge (0, r))
  let lift V := coefficientRgZeroJetRaw (coefficientRgTorusFirstStepOrderedBulkKernel V T.outer.shell.p)
  let U := lift (fun V => T.bulk V (Finsupp.single (0, r) 1))
  let Q := lift bare
  have hQ : ∀ n, n ≠ 2 → ∀ α x, Q n α x = 0 := by
    intro n hn α x
    exact movingFirstStepBareSingleEdge_zeroJetRaw_eq_zero_of_degree (F.D.slice β) β (ξ.val.1, ξ.val.2)
      (T.packetOne.K T.weight) T.parameter T.packetOne.packingSize
      (T.packetOne.packing T.weight) T.sites (hmsosSampledPlanarSourceEdge (0, r))
      T.outer.shell.p hn α x
  obtain ⟨G⟩ := hPair h ξ i sites
  let g := sourceRGShellPairing T.outer (movingNativeCorrectionSymbol T.outer)
  have hs : infraredScale T.outer.shell 0 = S.s.val := T.outerScale_zero_eq
  have hRunScale : infraredScale (P188.run S β h ξ i sites).outer.shell 0 = S.s.val := hs
  have hSeed' := hSeed (g := g) (by simpa only [hRunScale] using G) hSelf hBranch T.outerInput
    (by simpa only [hs] using hFinite) (by simpa only [hs] using hSmall) hd hDone
    (by simpa only [hs] using hOrd) T.native T.nativeScale_zero_eq U Q hQ
    (by simpa only [hRunScale, U, Q, lift, bare, T] using hDefect)
    (by simpa only [hRunScale, U, Q, lift, bare, T, d] using hDefectBound)
    (by simpa only [hRunScale, U, lift, T] using hFull)
    (by simpa only [hRunScale, U, lift, T] using hFullBound)
  rw [T.initialSingleton_eq_outerCarry_add_marked_of_corrected (0, r) hR hCorrected hσ hMarked]
  exact hSeed'

/-- The stopped preflight reserves pay the quadratic first moment on
the same member as the full corrected singleton. -/
theorem P188.Selection.initialSingletonRemainder_along_of_s8ReceiverGuards
    {F : Family} (hF : Admissible F) (hP : HoneycombTorusParitySignInput)
    (hL : FreeLiquidLawExistenceInput)
    {W : CoefficientRgCompactLiquidWeightSet} (S : S8Selection F W)
    (P : P188.Selection F W S.support) (hs : P.s = S.s) (hb : P.b = S.b)
    (hPacket : HEq P.P S.P) (hε : P.ε = S.ε) (ha : P.a = S.A)
    {p : P188.Pos} (hG : S8SelectedReceiverGuards S p)
    {lo ext ρW : ℝ} {hlo : 0 < lo} {hExt : 0 < ext} {hρW : 0 < ρW}
    {hFree : ∀ i : W.weights, p.val ≤ freeDimerPressure i.val}
    (hComparison : S8SelectedExplicitComparisonCaps S hL hP p hlo hExt hρW hFree)
    (hDiscSpace : 4 * S.κ.val * Real.sqrt S.s.val ≤ S.A.val)
    (hDegree : 2 * S.ρ * Real.sqrt S.s.val ≤ S.markDegree.val)
    (hRate : P.q.val ≤ min F.D.c₀ ((3 * p.val / 32) * F.D.c₀))
    {a c K : P188.Pos} {R σ : ℝ≥0} (hR : 0 < R) (hσ : 0 < σ)
    (hRun : P188.Along P fun d T =>
      ‖T.parameter.val‖ ≤ S.Y * d ∧ P188.Corrected T a c K R ∧
        firstBulkSourceMarkedNorm T.bulk T.spatialWeight T.fieldWeight σ < ⊤) :
    P.InitialSingletonRemainder S.κ.val S.ρ := by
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
    exact P.initialSingletonRemainder_along_of_prescribedExponent hF hP hL S.κ hc hρ p.property hη
      S.yNonneg hCi hCg hFree hComparison.outer hComparison.spatial hSpace (by linarith only [hDiscSpace]) hG.scale_le_one
      hDegree hG.degree_le hRate hBranch hSelf hR hσ hRun hPair

end TiltedIsing.Impl.RG
