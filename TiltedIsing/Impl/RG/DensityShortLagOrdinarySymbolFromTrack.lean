-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBReferenceNativeTrackAllDepth
public import TiltedIsing.Impl.Reference.W4B1SlopeLocal
public import TiltedIsing.Impl.Reference.W4SelectedUVFamilyTransfer
import TiltedIsing.Impl.RG.DensitySampledSelectedBounds
import TiltedIsing.Impl.RG.RouteBReferenceCompactOrdinarySymbol

public section

open MeasureTheory
open scoped ENNReal

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Weak51

/-- The ordinary symbol on the birth track follows from the two depth-zero
UV ceilings and the linear history. The ordinary track supplies the
activity and the same labels used by the marked successor. -/
theorem shortLag_ordinarySymbol_of_uvCaps_and_ordinaryTrack
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b) (hsupport : 0 < support)
    (hBaseCap : s.val ≤ (packet7W4_B1_small support 1 hsupport one_pos).choose)
    (hSupportCap : s.val ≤ (selectedOrdinaryUVSeed_exactMomentumSupport support 1 hsupport one_pos).choose)
    {r M : ℝ} (hr : 0 < r) (hM : 0 ≤ M)
    (hHistory : ∀ i (g : ℂ), ‖g‖ < r → ∀ j,
      let D := packet7C3SelectedChart P i
      ‖nativeStepRatio D g j‖ ≤ M * ‖g‖ ∧ ‖packet7C3ComplexQuartic D j g‖ ≤ M * ‖g‖)
    {η : ℝ} (hη : 0 < η) :
    ∃ (C : JetFlowConstants) (δ θ G cap : ℝ),
      C.κ ≤ η ∧ 50 * Real.sqrt C.cΓ ≤ C.ρ ∧ 0 < δ ∧ 0 < θ ∧ 0 < cap ∧
      ∀ (i : W.weights × DressedSourceParameter s.val b) (g : ℂ), ‖g‖ < δ →
      let D := packet7C3SelectedChart P i
      let S := selectedOrdinaryUVSeedWords P i g
      let base := nativePositionOrdinaryTrackSeedLabels
      ∀ (κ ρ B : ℝ), 0 < κ → κ ≤ cap → 20 * Real.sqrt G ≤ ρ →
        θ * (B * ‖g‖) ≤ 1/2 →
        ∀ U : ℝ → NativePositionWords base.2,
          (∀ j, routeB_nativeOrdinaryTrackAt D g κ ρ B U S j) →
          (∀ j l, PlaneFlavourNeutral D ((nativePositionTrackLabels base j).2.colors 0 l) ∨
            nativePositionPlaneTrack base D g 1 0 S j 0 l = 0) →
          ∀ j, let L := (nativePositionTrackLabels base j).2
            PlaneLeafSymbolInv D (L.degree 0) (L.colors 0) (L.directions 0)
              (nativePositionPlaneTrack base D g 1 0 S j 0) j
              (fun f => (packet7C3SeedPhysicalFactor D f : ℂ))
              (bulk D (selectedOrdinaryUVEndpoint P i) g j) := by
  obtain ⟨C, d, hd, hC, hGram, hBulk⟩ :=
    packet8Density_selectedSampledBulkBounds_of_linearHistory P hη hr hM hHistory
  obtain ⟨θ, Γ, cap, a, hθ, hΓ, hCap, ha, hSymbol⟩ :=
    routeB_selectedOrdinaryTrack_symbol_of_compactBounds P
  obtain ⟨dB, hdB, hBase⟩ :=
    (packet7W4_B1_small support 1 hsupport one_pos).choose_spec.2 W s b P hBaseCap
  obtain ⟨_, dS, _, _, hdS, _, hSupp⟩ :=
    (selectedOrdinaryUVSeed_exactMomentumSupport support 1 hsupport one_pos).choose_spec.2 W s b P hSupportCap
  let G := (a + 4 * Real.sqrt Γ)^2
  refine ⟨C, min d (min dB dS), θ, G, cap, hC, hGram, lt_min hd (lt_min hdB hdS), hθ, hCap, ?_⟩
  intro i g hg D S base κ ρ B hκ hκcap hρ hSmall U hOrd hNeutral
  obtain ⟨hgd, hgB, hgS⟩ := lt_min_iff.mp hg |>.imp_right lt_min_iff.mp
  have hPrice : 0 ≤ a + 4 * Real.sqrt Γ := by positivity
  have hWidth := hρ
  dsimp only [G] at hWidth
  rw [Real.sqrt_sq hPrice] at hWidth
  have hSqrt : Real.sqrt Γ ≤ ρ / 4 := by linarith only [ha, hWidth, Real.sqrt_nonneg Γ]
  have hΓρ : Γ ≤ (ρ/4)^2 := by
    simpa only [Real.sq_sqrt (zero_le_one.trans hΓ)] using
      pow_le_pow_left₀ (Real.sqrt_nonneg Γ) hSqrt 2
  have hgSupport := (hSupp i g hgS.le).2.2.1
  rw [← nativeStepRatio_zero_eq] at hgSupport
  refine hSymbol i g κ ρ C hκ hκcap (by linarith only [hWidth, ha, Real.sqrt_nonneg Γ])
    (by linarith only [hWidth, hPrice]) (by linarith only [hWidth, ha, Real.sqrt_nonneg Γ])
    hΓρ hGram (hBulk i g hgd) hgSupport ?_ hNeutral (hBase i g hgB.le)
  intro j
  have hMass := (hOrd j).2.1
  refine ⟨hMass.trans_lt ENNReal.ofReal_lt_top, ?_⟩
  refine (mul_le_mul' le_rfl hMass).trans ?_
  rw [← ENNReal.ofReal_mul hθ.le]
  exact (ENNReal.ofReal_le_ofReal hSmall).trans (by
    rw [ENNReal.ofReal_div_of_pos (by norm_num : (0 : ℝ) < 2)]
    simp)

end TiltedIsing.Impl.Reference.Packet7R1
