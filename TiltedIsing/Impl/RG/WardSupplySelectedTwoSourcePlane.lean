-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CoefficientRgTheoremFromTracedProducersRemergedAtomicOnSelectedTwoSourcePlane
public import TiltedIsing.Impl.Reference.C3WardCalibratedAnalytic
import all TiltedIsing.Impl.RG.WardSupplyMarkedBudgetAndSourceShell
import TiltedIsing.Impl.RG.AtomicWardFromMemberDiscOn
import TiltedIsing.Impl.RG.WardSignedShellCompact
import TiltedIsing.Impl.Reference.W4UniformChartBounds

/-! # Ward supply on the unified selected plane -/

public section

open Filter Set
open TiltedIsing.Impl.Dimers TiltedIsing.Impl.Brouwer TiltedIsing.Impl.HoneycombParity
open TiltedIsing.Impl.Reference.GMT17Printed TiltedIsing.Impl.Reference TiltedIsing.Impl.Reference.Packet7R1
open scoped SchwartzMap Topology

namespace TiltedIsing.Impl.RG.Weak51

open scoped NNReal

/-- The unified plane input provides the UV limit and anchored shells.
The compact chart estimates identify the signed shells with the Ward shells.
The remaining estimates concern the volume limit and decay of the retained terminal. -/
theorem packet8WardSupply_selectedTwoSourcePlane_of_testedLimits
    (hBulk : WeightedBulkLocalStatisticsInput) (hL : FreeLiquidLawExistenceInput)
    (hksw : KSWDraft.Theorem1Statement) (hPrinted : GMT17Proposition10Input) :
    let hSelected (F : Family) (hF : Admissible F) :=
      packet10_stoppedProducersForP8_withNativeResponse_of_approvedInputsOnAndHistory
        hF hL honeycombTorusParitySignInput_holds hBulk brouwerFixedPointInput_holds hksw hPrinted
    let I (F : Family) (hF : Admissible F) := (hSelected F hF).choose
    let hCaps (F : Family) (hF : Admissible F) := (hSelected F hF).choose_spec.2.2.1
    (hS : ∀ F hF, SelectedTwoSourcePlane (I F hF)) →
    (hWardEstimates : ∀ F hF, ∃ R cap : ℝ, 0 < R ∧ 0 < cap ∧
      ∀ i, let D := packet7C3SelectedChart (I F hF).hRun.selection.P i
        ∀ (g r : ℝ), (g : ℂ) ∈ Metric.ball (0 : ℂ) R → 0 < r → r ≤ cap →
          (∀ k, ‖nativeStepRatio D (g : ℂ) k‖ < 1) →
          (∀ k, ∀ᶠ L : ℝ in atTop, nativeReceivingVacuum D (g : ℂ) L k ≠ 0) →
          ∀ (a b : Bool) (ψ : ℝ × ℝ → ℝ) (J₁ J₂ : 𝓢(ReferenceSamplingPlane, ℂ)),
              Packet8WardTestProfiles (packet8NativeBall r) ψ J₁ J₂ →
              let J := packet8CoupledProfiles (Pi.single a 1) (Pi.single b 1) J₁ J₂
              let f₁ L := packet7C3WardPeriodizedFourier D L (packet8ProfileFourier J₁)
              let f₂ L := packet7C3WardPeriodizedFourier D L (packet8ProfileFourier J₂)
              let S L := packet7C3WardTestedShellScalar D (g : ℂ) L
                (packet8ChiralitySign a) (packet8ChiralitySign b) (f₁ L) (f₂ L)
              let T L := packet7C3WardTestedTerminalScalar D (g : ℂ) L
                (packet8ChiralitySign a) (packet8ChiralitySign b) (f₁ L) (f₂ L)
              let φ p := packet8ProfileFourier J₁ ((packet7C3Parameters D).chart (-p)) *
                packet8ProfileFourier J₂ ((packet7C3Parameters D).chart p)
              let value := packet7C3WardTestedPlaneValue D ((packet7C3Parameters D).toWard g)
                (packet8ChiralitySign a) (packet8ChiralitySign b) φ (g : ℂ)
              (∃ C q : ℝ, 0 ≤ q ∧ q < 1 ∧
                ∀ H, ∀ᶠ L : Ici (1 : ℝ) in atTop, ‖T L.val H‖ ≤ C * q ^ H) ∧
              (∀ H, Tendsto (fun L : Ici (1 : ℝ) => (∑ j ∈ Finset.range H, S L.val j) + T L.val H)
                  atTop (𝓝 (value - packet9PlaneUVScalar D g J)))) →
    Packet8AtomicSupplyOn I hCaps (fun P => Packet8AtomicRadius (Packet8AtomicWardOn P)) := by
  intro hSelected I hCaps hS hWardEstimates
  apply packet8_atomicWardSupply_of_quartic_and_memberDiscOn
  · exact fun F hF _ _ => (hSelected F hF).choose_spec.2.2.2.2.1
  · exact fun F hF => (hSelected F hF).choose_spec.2.2.2.1
  · intro F hF
    have hAnchored := (selectedLimits_of_twoSourcePlane (hS F hF)).1
    obtain ⟨Rₐ, hRₐ, capₐ, hcapₐ, hA⟩ := hAnchored
    obtain ⟨Ru, hRu, capu, hcapu, hU⟩ := hS F hF
    obtain ⟨R, cap, hR, hcap, hE⟩ := hWardEstimates F hF
    let A := (I F hF).hRun.selection
    let ε : ℝ := (64 * (1 + Real.sqrt 1000))⁻¹
    have hε : 0 < ε := by dsimp [ε]; positivity
    have hsmall : Real.sqrt 1000 * ε ≤ 1 / 64 := by
      dsimp [ε]
      rw [mul_inv_le_iff₀ (by positivity)]
      nlinarith only [Real.sqrt_nonneg 1000]
    have hlo : 0 < A.s.val / (4 * (1 + A.b * A.s.val)) :=
      div_pos A.s.property (mul_pos (by norm_num)
        (add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg A.P.hb.le A.s.property.le)))
    obtain ⟨Rt, hRt, hShell⟩ := packet8Ward_signedShell_eventually_eq_on_compact
      (hi := 1 / 2) hlo (pow_pos A.s.property 2) ε hε hsmall
    refine ⟨min (min R (Rt : ℝ)) (min Rₐ (Ru : ℝ)), min cap (min capₐ capu),
      lt_min (lt_min hR (NNReal.coe_pos.mpr hRt)) (lt_min hRₐ (NNReal.coe_pos.mpr hRu)),
      lt_min hcap (lt_min hcapₐ hcapu), ?_⟩
    intro i D g r hg hr hrc hRatio hVac
    have hgR := Metric.ball_subset_ball ((min_le_left _ _).trans (min_le_left _ _)) hg
    have hgA := Metric.ball_subset_ball ((min_le_right _ _).trans (min_le_left _ _)) hg
    have hgT : ‖(g : ℂ)‖₊ < Rt := NNReal.coe_lt_coe.mp (by
      rw [coe_nnnorm]
      exact mem_ball_zero_iff.mp
        (Metric.ball_subset_ball ((min_le_left _ _).trans (min_le_right _ _)) hg))
    have hgU : ‖(g : ℂ)‖₊ < Ru := NNReal.coe_lt_coe.mp (by
      rw [coe_nnnorm]
      exact mem_ball_zero_iff.mp
        (Metric.ball_subset_ball ((min_le_right _ _).trans (min_le_right _ _)) hg))
    obtain ⟨⟨d⟩, hUV, _⟩ := hU i g hgU
    apply wardPair_of_anchored_and_prefix D ((packet7C3Parameters D).toWard g) g r
      (hA i g hgA r hr (hrc.trans ((min_le_right _ _).trans (min_le_left _ _))))
    intro a b ψ J₁ J₂ hTest
    obtain ⟨hBound, hPrefix⟩ :=
      hE i g r hgR hr (hrc.trans (min_le_left _ _)) hRatio hVac a b ψ J₁ J₂ hTest
    have hTransport := hShell D (packet7C3SelectedChart_gaussianWidth_mem_compact A.P i).2
      (packet7W4_selectedChart_discriminant_ge A.P i) g r hgT hVac a b ψ J₁ J₂ hTest
    let J := packet8CoupledProfiles (Pi.single a 1) (Pi.single b 1) J₁ J₂
    have hSupport : Packet9FourierSupportedIn capu J :=
      packet9FourierSupportedIn_labelled (fun i c k hk =>
        packet8TestPairs_subset_fourierSupportedPairs r ⟨ψ, hTest⟩ i c k
          ((hrc.trans ((min_le_right _ _).trans (min_le_right _ _))).trans hk)) a b
    obtain ⟨_, hN, hL⟩ := hUV d J hSupport
    have hEq : packet9UVScalarDFLim D g J =ᶠ[atTop] packet9UVScalarAt D g J :=
      hN.mono fun _ h => h.limUnder_eq
    have hSigned := hL.congr' hEq
    have hPlane : packet9PlaneUVScalar D g J = uvPlaneForm d J := by
      rw [packet9PlaneUVScalar_eq_limUnder]
      exact hSigned.limUnder_eq
    exact ⟨hTransport, hBound, packet9PlaneUVScalar D g J, hPlane.symm ▸ hSigned, hPrefix⟩

#check fun hBulk hL hksw hPrinted hDensity hS hWardEstimates =>
  coefficientRgTheorem_of_tracedWorkerProducers_remerged_atomicOn_p216_markedBudget_of_selectedTwoSourcePlane
    hBulk hL hksw hPrinted hDensity hS
    (packet8WardSupply_selectedTwoSourcePlane_of_testedLimits
      hBulk hL hksw hPrinted hS hWardEstimates)

end TiltedIsing.Impl.RG.Weak51
