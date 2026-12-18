-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3PartitionExportRunningDiscWick

public section

namespace TiltedIsing.Impl.RG.Packet3

open Dimers Filter Grassmann Lozenge Transfer Weak51
open scoped ENNReal NNReal Topology FirstSourceGaussianBanach

local instance comparisonRunningRowsOrder : LinearOrder FieldOccurrence :=
  inferInstanceAs (LinearOrder (Fin 4 ×ₗ (ℤ ×ₗ ℤ)))

/-- Specialize the common running disc to the sampled stopped shell and the
cold bound on its ordinary input, retaining the Wick and response outputs
together. Translation of the shell pairing supplies the two free sites. -/
theorem s8Stopped_runningRows_of_sampledShell_and_ordinaryCeiling
    {F : Family} {W : CoefficientRgCompactLiquidWeightSet} {S : S8Selection F W}
    {a : ℝ} {pressure : {x : ℝ // 0 < x}}
    (hShort : S8SelectedShortCaps S a pressure.val) (hG : S8SelectedReceiverGuards S pressure)
    (hMarkedRadius : S8SelectedPositiveMarkedRadius S)
    (C : JetFlowConstants) (hκS : C.κ ≤ S.κ.val) (hρS : C.ρ ≤ S.ρ)
    {Cp U₀ B₀ : ℝ} (hCp : 0 < Cp) (hU₀ : 0 ≤ U₀) (hB₀ : 0 < B₀)
    (hQuarter : C.c₁ / C.cΓ * U₀ ≤ 1 / 4)
    (hSmall : (C.c₁ / C.cΓ) / 2 * (U₀ + (Cp / C.c₁ * (S.s.val / 2)) * B₀) ≤ 1 / 160) :
    ∃ (R : ℝ) (radius : Finset CoefficientRgEdge → NNReal) (r : Finset CoefficientRgEdge → ℝ),
      0 < R ∧ (∀ E, 0 < radius E) ∧ (∀ E, (radius E : ℝ) = R / (2 * ((E.card : ℝ) + 1))) ∧
      (∀ E, (E.card : ℝ) * (radius E : ℝ) ≤ R / 2) ∧
      (∀ E, 0 < r E) ∧
    ∀ᶠ β : ℝ in atTop, ∀ {N : ℕ} (p : S8SelectorPoint S N β)
      (hm : firstBulkSourceMarkedNorm (movingFirstStepBulkKernel p.cert (S.P.K p.i)
        S.P.packingSize (S.P.packing p.i) p.sites p.y) S.A S.markDegree 0 ≤
          ENNReal.ofReal (coefficientRgMovingScale S.Cd S.cd β))
      (critical : SourceCriticalCoordinates),
    let T := p.toNativeTrajectory hm critical
    let s := infraredScale T.native.shell
    let U j := sourceRGSourceFreeInput T.native T.shells T.prescription T.compensated j
    (∀ j, |T.normalization.z j| ≤ 1 / 192) →
    (∀ j, SourceRGShellBounds T.native j C.κ C.c₁ C.cΓ (T.shells j)) →
    (∀ j (l m : JetLeg) (x : ℤ × ℤ),
      ‖(sourceRGShellPairing T.native (T.shells j)).value (l, x) (m, 0)‖ *
        jetKernelOneStepLineWeight C.κ (s j) x ≤ Cp * (s j) ^ (1 + (l.2.order + m.2.order))) →
    (∀ j, (U j).normAt C.κ C.ρ (s j) ≤ ENNReal.ofReal U₀) →
    (∀ j, (∀ E n a x, ∃ q, HasFPowerSeriesOnBall (𝕜 := ℂ)
      (fun Y : CoefficientRgFiniteSource E => sourceRGSourceFieldDifference T.native T.shells
        T.prescription T.compensated T.sourceField j Y n a x) q 0 (radius E)) ∧
      ∀ {m : ℕ}, m ≠ 0 → ∀ e : Fin m → CoefficientRgEdge,
        Summable (T.runningSourceWordRow j C.κ C.ρ e) ∧
        (∑' z, T.runningSourceWordRow j C.κ C.ρ e z) * R ^ m ≤ (7 / 6 : ℝ)^j * B₀) ∧
    (∀ j E (r : NNReal), SourceRGOrdinaryWickWordBudget (sourceRGPairing T.native T.shells j)
      (T.runningSourceInput j E) C.ρ (s j) (T.prescription.normalization j) r) ∧
    ∀ E : Finset CoefficientRgEdge, ∃ Φ : CoefficientRgFiniteSourceFunctional E,
      Φ.ultraviolet = T.uvSource ∧ Φ.scaleTerm = T.shellSource ∧ Φ.limit = T.sourceLimit ∧
      Φ.smallerRadius = r E ∧ Φ.tailConstant = 2 * (1 - coefficientRgSourceRatio)⁻¹ ∧
      ∀ X : CoefficientRgFiniteSource E, ‖X‖ < 2 * r E →
        AnalyticAt ℂ (T.uvSource (E := E)) X ∧ ‖T.uvSource X‖ ≤ 2 ∧
          ∀ j, AnalyticAt ℂ (T.shellSource (E := E) j) X := by
  obtain ⟨R, radius, r, hR, hRadius, hRadiusEq, hPack, hr, hRows⟩ :=
    s8Stopped_runningDisc_and_response_and_wick_of_selectedMarkedRadius
      hShort hG hMarkedRadius C hκS hρS hCp hB₀ hSmall
  refine ⟨R, radius, r, hR, hRadius, hRadiusEq, hPack, hr, hRows.mono ?_⟩
  intro β hRows N p hm critical T s U hRatios hShell hPoint hOrd
  apply hRows p hm critical
  · intro j
    exact (hRatios j).trans (by norm_num)
  · intro j
    exact (hShell j).1.2.some
  · intro j l m
    have hPair := (sourceRGPairing T.native T.shells j).translate (-m.2) l m
    have hValue : (sourceRGPairing T.native T.shells j).value
        (l.1, l.2 - m.2) (m.1, 0) =
        (sourceRGPairing T.native T.shells j).value l m := by
      simpa only [sub_eq_add_neg, add_neg_cancel] using hPair
    rw [← hValue]
    exact hPoint j l.1 m.1 (l.2 - m.2)
  · intro j
    have hReal := (ENNReal.toReal_mono ENNReal.ofReal_ne_top (hOrd j)).trans_eq
      (ENNReal.toReal_ofReal hU₀)
    exact ⟨(hOrd j).trans_lt ENNReal.ofReal_lt_top, hReal,
      (mul_le_mul_of_nonneg_left hReal (div_nonneg C.c₁_pos.le C.cΓ_pos.le)).trans hQuarter⟩

end TiltedIsing.Impl.RG.Packet3
