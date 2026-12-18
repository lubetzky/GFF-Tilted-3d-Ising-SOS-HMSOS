-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CoefficientRgTheoremFromTracedProducersRemergedAtomicOnAnchoredShellTerminalBoundReferenceComponentsNear
public import TiltedIsing.Impl.RG.NativeLatticeTelescope

public import TiltedIsing.Impl.RG.StoppedRemergeNativeResponseOnAndTerminalCap
import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorUVSectionFinalAssemblyFromInputs
import TiltedIsing.Impl.RG.SelectedDiagonalMassFromS8ExactChartGuardedCaps
import TiltedIsing.Impl.RG.GaussianUVYNativeCharacterComposition
import TiltedIsing.Impl.RG.WardPrefixVolumeCompact
import all TiltedIsing.Impl.RG.WardSupplyMarkedBudgetAndSourceShell
import TiltedIsing.Impl.RG.AtomicWardFromMemberDiscOn
import TiltedIsing.Impl.RG.WardSignedShellCompact
import TiltedIsing.Impl.Reference.W4UniformChartBounds

@[expose] public section

namespace TiltedIsing.Impl.RG.Weak51

open Dimers Filter Lozenge MeasureTheory FiniteWindow.TwoRun Set
open TiltedIsing.Impl.Brouwer TiltedIsing.Impl.HoneycombParity
open TiltedIsing.Impl.Height TiltedIsing.Impl.Reference TiltedIsing.Impl.Transfer
open TiltedIsing.Impl.Reference.GMT17Printed TiltedIsing.Impl.Reference.Packet7R1
open TiltedIsing.Impl.RG.Packet3 TiltedIsing.Impl.RG.Packet3.PhysicalT3Successor
open scoped NNReal ContDiff RealInnerProductSpace SchwartzMap Topology

private theorem wardSupply_onSelectedFamily_of_testedLimits
    (hPrinted : GMT17Proposition10Input)
    (I : ∀ F : Family, ∀ hF : Admissible F,
      Packet10SectorLawStoppedProducerInputsForP8On F hF)
    (hCaps : ∀ F hF, (I F hF).hRun.selection.s.val ≤
      (packet10StoppedP188RemergeScaleCap (I F hF).hRun.support hPrinted).val)
    (hVacCap : ∀ F hF, (I F hF).hRun.selection.s.val ≤
      (selectedNativeReceivingVacua_of_proposition10
        (I F hF).hRun.support.val (I F hF).hRun.support.property hPrinted).choose)
    (hQuartic : Packet8AtomicSupplyOn I hCaps (fun P => Packet8AtomicQuarticOn P)) :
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
  intro hS hWardEstimates
  apply packet8_atomicWardSupply_of_quartic_and_memberDiscOn
  · exact hQuartic
  · exact hVacCap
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

/-- Supply the Ward estimate on a given stopped family from its quartic
and vacuum bounds, the selected two-source plane and the terminal decay. -/
theorem wardSupply_onSelectedFamily_of_terminalBound
    (hPrinted : GMT17Proposition10Input)
    (I : ∀ F : Family, ∀ hF : Admissible F,
      Packet10SectorLawStoppedProducerInputsForP8On F hF)
    (hCaps : ∀ F hF, (I F hF).hRun.selection.s.val ≤
      (packet10StoppedP188RemergeScaleCap (I F hF).hRun.support hPrinted).val)
    (hVacCap : ∀ F hF, (I F hF).hRun.selection.s.val ≤
      (selectedNativeReceivingVacua_of_proposition10
        (I F hF).hRun.support.val (I F hF).hRun.support.property hPrinted).choose)
    (hQuartic : Packet8AtomicSupplyOn I hCaps (fun P => Packet8AtomicQuarticOn P)) :
    (hS : ∀ F hF, SelectedTwoSourcePlane (I F hF)) →
    (hTerminalBound : ∀ F hF, ∃ R cap : ℝ, 0 < R ∧ 0 < cap ∧
      ∀ i, let D := packet7C3SelectedChart (I F hF).hRun.selection.P i
        ∀ (g r : ℝ), (g : ℂ) ∈ Metric.ball (0 : ℂ) R → 0 < r → r ≤ cap →
          (∀ k, ‖nativeStepRatio D (g : ℂ) k‖ < 1) →
          (∀ k, ∀ᶠ L : ℝ in atTop, nativeReceivingVacuum D (g : ℂ) L k ≠ 0) →
          ∀ (a b : Bool) (ψ : ℝ × ℝ → ℝ) (J₁ J₂ : 𝓢(ReferenceSamplingPlane, ℂ)),
              Packet8WardTestProfiles (packet8NativeBall r) ψ J₁ J₂ →
              let f₁ L := packet7C3WardPeriodizedFourier D L (packet8ProfileFourier J₁)
              let f₂ L := packet7C3WardPeriodizedFourier D L (packet8ProfileFourier J₂)
              let T L := packet7C3WardTestedTerminalScalar D (g : ℂ) L
                (packet8ChiralitySign a) (packet8ChiralitySign b) (f₁ L) (f₂ L)
              ∃ C q : ℝ, 0 ≤ q ∧ q < 1 ∧
                ∀ H, ∀ᶠ L : Ici (1 : ℝ) in atTop, ‖T L.val H‖ ≤ C * q ^ H) →
    Packet8AtomicSupplyOn I hCaps (fun P => Packet8AtomicRadius (Packet8AtomicWardOn P)) := by
  intro hS hTerminalBound
  apply wardSupply_onSelectedFamily_of_testedLimits hPrinted I hCaps hVacCap hQuartic hS
  intro F hF
  let A := (I F hF).hRun.selection
  by_cases hIndex : Nonempty ((I F hF).weights.weights × DressedSourceParameter A.s.val A.b)
  · let i₀ := Classical.choice hIndex
    let D₀ := packet7C3SelectedChart A.P i₀
    let ε : ℝ := (64 * (1 + Real.sqrt 1000))⁻¹
    have hε : 0 < ε := by dsimp [ε]; positivity
    have hsmall : Real.sqrt 1000 * ε ≤ 1 / 64 := by
      dsimp [ε]
      rw [mul_inv_le_iff₀ (by positivity)]
      nlinarith only [Real.sqrt_nonneg 1000]
    have hlo : 0 < A.s.val / (4 * (1 + A.b * A.s.val)) :=
      div_pos A.s.property (mul_pos (by norm_num)
        (add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg A.P.hb.le A.s.property.le)))
    obtain ⟨Rv, hRv, hVolume⟩ := packet8WardPrefix_volume_on_compact_of_signedUV
      D₀ (packet7C3SelectedChart_profile A.P i₀) ((packet7C3Parameters D₀).toWard 0)
      (hi := 1 / 2) hlo (pow_pos A.s.property 2) ε hε hsmall
    obtain ⟨Rb, capb, hRb, hcapb, hB⟩ := hTerminalBound F hF
    obtain ⟨Ru, hRu, capu, hcapu, hU⟩ := hS F hF
    refine ⟨min Rb (min Rv (Ru : ℝ)), min capb capu,
      lt_min hRb (lt_min hRv (NNReal.coe_pos.mpr hRu)), lt_min hcapb hcapu, ?_⟩
    intro i D g r hg hr hrc hRatio hVac a b ψ J₁ J₂ hTest J f₁ f₂ S T φ value
    have hgB := Metric.ball_subset_ball (min_le_left _ _) hg
    have hgV := Metric.ball_subset_ball ((min_le_right _ _).trans (min_le_left _ _)) hg
    have hgU : ‖(g : ℂ)‖₊ < Ru := NNReal.coe_lt_coe.mp (by
      rw [coe_nnnorm]
      exact mem_ball_zero_iff.mp
        (Metric.ball_subset_ball ((min_le_right _ _).trans (min_le_right _ _)) hg))
    refine ⟨hB i g r hgB hr (hrc.trans (min_le_left _ _)) hRatio hVac a b ψ J₁ J₂ hTest, ?_⟩
    obtain ⟨⟨d⟩, hUV, _⟩ := hU i g hgU
    have hSupport : Packet9FourierSupportedIn capu J :=
      packet9FourierSupportedIn_labelled (fun i c k hk =>
        packet8TestPairs_subset_fourierSupportedPairs r ⟨ψ, hTest⟩ i c k
          ((hrc.trans (min_le_right _ _)).trans hk)) a b
    obtain ⟨_, hN, hL⟩ := hUV d J hSupport
    have hSigned := hL.congr' (hN.mono fun _ h => h.limUnder_eq :
      packet9UVScalarDFLim D g J =ᶠ[atTop] packet9UVScalarAt D g J)
    have hUVPlane : Tendsto (packet9UVScalarAt D g J) atTop (𝓝 (packet9PlaneUVScalar D g J)) := by
      rw [packet9PlaneUVScalar_eq_limUnder, hSigned.limUnder_eq]
      exact hSigned
    exact hVolume D (packet7C3SelectedChart_profile A.P i)
      (packet7C3SelectedChart_gaussianWidth_mem_compact A.P i).2
      (packet7W4_selectedChart_discriminant_ge A.P i) g r hgV hRatio hVac a b ψ J₁ J₂ hTest hUVPlane
  · refine ⟨1, 1, zero_lt_one, zero_lt_one, fun i => ?_⟩
    exact (hIndex ⟨i⟩).elim

/-- Assemble Route D using the supplied family of stopped runs and its caps. -/
theorem coefficientRgTheorem_of_tracedWorkerProducers_remerged_atomicOn_p216_of_terminalCappedSelection_and_referenceComponentsNear_on
    (hBulk : WeightedBulkLocalStatisticsInput) (hL : FreeLiquidLawExistenceInput)
    (hksw : KSWDraft.Theorem1Statement) (hPrinted : GMT17Proposition10Input)
    (ε : ℝ) (hε : 0 < ε) (hsmall : Real.sqrt 1000 * ε ≤ 1 / 64)
    (I : ∀ F : Family, ∀ hF : Admissible F, Packet10SectorLawStoppedProducerInputsForP8On F hF)
    (hCaps : ∀ F hF, (I F hF).hRun.selection.s.val ≤
      (packet10StoppedP188RemergeScaleCap (I F hF).hRun.support hPrinted).val)
    (hVac : ∀ F hF, (I F hF).hRun.selection.s.val ≤
      (selectedNativeReceivingVacua_of_proposition10
        (I F hF).hRun.support.val (I F hF).hRun.support.property hPrinted).choose)
    (hQuarticAt : ∀ F hF, Packet8AtomicQuarticOn (I F hF))
    (hCorrected : ∀ F hF, Packet8AtomicCorrectedOn (I F hF))
    (hBulkAt : ∀ F hF, Packet8AtomicEventuallyOn (I F hF)
      (fun A _ => Nonempty (CoefficientRgBulkSourceResponseData
        (((I F hF).pressureChart _ A.stopped _ _ _ _).data.law A.point.val A.point.property))))
    (hNative : ∀ F hF, Packet9SelectedNativeSourceShellByEdgeSetOn (I F hF))
    (hHistory : ∀ F hF, Packet8C3OrdinaryHistoryMarkOn (I F hF))
    (hTerminal : ∀ F hF, Packet9SelectedScaleBelowTerminalShellCapOn (I F hF) hPrinted ε hε hsmall) :
    (hDensity : Packet8AtomicSupplyOn I hCaps (fun P => ∃ C, 0 < C ∧ Packet8AtomicDensityOn P C)) →
    (hAnchoredShell : ∀ F hF, ∃ R : ℝ≥0, 0 < R ∧ ∃ cap : ℝ, 0 < cap ∧
      ∀ i (g : ℝ), ‖(g : ℂ)‖₊ < R →
        let D := packet7C3SelectedChart (I F hF).hRun.selection.P i
        ∃ μ f, ∀ r : ℝ, 0 < r → r ≤ cap → Packet8AtomicAnchored D g r μ f) →
    let hS : ∀ F hF, SelectedTwoSourcePlane (I F hF) :=
      fun F hF => selectedTwoSourcePlane_of_anchoredShell (I F hF) (hAnchoredShell F hF)
    (hTerminalBound : ∀ F hF, ∃ R cap : ℝ, 0 < R ∧ 0 < cap ∧
      ∀ i, let D := packet7C3SelectedChart (I F hF).hRun.selection.P i
        ∀ (g r : ℝ), (g : ℂ) ∈ Metric.ball (0 : ℂ) R → 0 < r → r ≤ cap →
          (∀ k, ‖nativeStepRatio D (g : ℂ) k‖ < 1) →
          (∀ k, ∀ᶠ L : ℝ in atTop, nativeReceivingVacuum D (g : ℂ) L k ≠ 0) →
          ∀ (a b : Bool) (ψ : ℝ × ℝ → ℝ) (J₁ J₂ : 𝓢(ReferenceSamplingPlane, ℂ)),
              Packet8WardTestProfiles (packet8NativeBall r) ψ J₁ J₂ →
              let f₁ L := packet7C3WardPeriodizedFourier D L (packet8ProfileFourier J₁)
              let f₂ L := packet7C3WardPeriodizedFourier D L (packet8ProfileFourier J₂)
              let T L := packet7C3WardTestedTerminalScalar D (g : ℂ) L
                (packet8ChiralitySign a) (packet8ChiralitySign b) (f₁ L) (f₂ L)
              ∃ C q : ℝ, 0 ≤ q ∧ q < 1 ∧
                ∀ H, ∀ᶠ L : Ici (1 : ℝ) in atTop, ‖T L.val H‖ ≤ C * q ^ H) →
    let hQuartic : Packet8AtomicSupplyOn I hCaps (fun P => Packet8AtomicQuarticOn P) :=
      fun F hF _ _ => hQuarticAt F hF
    let hWard := wardSupply_onSelectedFamily_of_terminalBound hPrinted I hCaps
      hVac hQuartic hS hTerminalBound
    let hUV : Packet8AtomicSupplyOn I hCaps (fun P =>
      ∃ γ δ : ℝ, 0 < γ ∧ 0 < δ ∧ Packet8AtomicRadius (fun r => Packet8AtomicUVCommonDiscOn P r γ δ)) :=
      fun F hF _ _ => uvCommonDisc_of_twoSourcePlane (hS F hF)
    let hSignedVolumeLimits : ∀ F hF, Packet8AtomicMemberAnchoredLimitsOn (I F hF) :=
      fun F hF => (selectedLimits_of_twoSourcePlane (hS F hF)).1
    let hPlane : ∀ F hF, Packet8DerivativeFirstPlaneLimitsOn (I F hF) :=
      fun F hF =>
        let ⟨R, hR, cap, hc, hLimits⟩ := (selectedLimits_of_twoSourcePlane (hS F hF)).2
        ⟨R, hR, cap, hc, fun i g hg => (hLimits i g hg).1⟩
    let hUVRadius : Packet8AtomicSupplyOn I hCaps (fun P => Packet8AtomicRadius (Packet8AtomicUVRadiusOn P)) :=
      fun F hF hCap hAt => packet8_atomicUVRadiusOn_of_derivativeFirstPlaneLimits (I F hF)
        (hQuartic F hF hCap hAt) (hPlane F hF)
    let hShell := packet8_atomicShellSupply_of_quartic_and_vacuumCapOn
      hQuartic hVac
    let hPlaneShell := packet8_atomicPlaneSupply_of_quartic_and_memberAnchoredLimitsOn
      hQuartic hSignedVolumeLimits
    let density (F : Family) (hF : Admissible F) := packet8AtomicSupply_atOn hDensity F hF
    let uv (F : Family) (hF : Admissible F) := packet8AtomicSupply_atOn hUV F hF
    let radiusBeforeBand (F : Family) (hF : Admissible F) :=
      min (min (packet8AtomicSupply_atOn hUVRadius F hF).choose
        (packet8AtomicSupply_atOn hShell F hF).choose)
        (min (min (packet8AtomicSupply_atOn hWard F hF).choose
          (uv F hF).choose_spec.choose_spec.2.2.choose)
          (min (packet8AtomicSupply_atOn hPlaneShell F hF).choose 1))
    (hMarkedBudget : ∀ F hF, Packet8C3OrdinaryHistoryMarkOn (I F hF) → ∃ band : ℝ, 0 < band ∧
      Packet8AtomicMarkedBudgetOn (I F hF) (density F hF).choose (min (radiusBeforeBand F hF) band)) →
    (hComponents : ∀ F hF,
      Packet9SelectedScaleBelowTerminalShellCapOn (I F hF) hPrinted ε hε hsmall →
      Packet9AtomicReferenceComponentsNear (I F hF)) →
    CoefficientRgTheorem := by
  intro hDensity hAnchoredShell hS hTerminalBound
    hQuartic hWard hUV hSignedVolumeLimits hPlane hUVRadius hShell hPlaneShell density uv
    radiusBeforeBand hMarkedBudget hComponents
  have hAnnular := packet10AtomicAnnularOn_of_selectedLawFiniteCutoffNear I (fun F hF => by
    exact (hComponents F hF (hTerminal F hF)).toTestedComponentsNear (hNative F hF))
  let hP := honeycombTorusParitySignInput_holds
  let hBrouwer := brouwerFixedPointInput_holds
  refine coefficientRgTheorem_of_tracedWorkerProducers_forP8On_and_selectedDiagonalMass
    hP hL hBrouwer hPrinted I packet8UVYNativeCharacterReadout_of_step1 ?_ ?_ ?_
  · intro F hF
    let C := (density F hF).choose
    let uvt := packet8AtomicSupply_atOn hUVRadius F hF
    let shell := packet8AtomicSupply_atOn hShell F hF
    let ward := packet8AtomicSupply_atOn hWard F hF
    let uvAt := uv F hF
    let uvRadius := uvAt.choose_spec.choose_spec.2.2
    let plane := packet8AtomicSupply_atOn hPlaneShell F hF
    obtain ⟨band, hBand, hBudget⟩ := hMarkedBudget F hF (hHistory F hF)
    let r := min (radiusBeforeBand F hF) band
    have hr : 0 < r :=
      lt_min (lt_min (lt_min uvt.choose_spec.1 shell.choose_spec.1)
        (lt_min (lt_min ward.choose_spec.1 uvRadius.choose_spec.1)
          (lt_min plane.choose_spec.1 zero_lt_one))) hBand
    have hBefore : r ≤ radiusBeforeBand F hF := min_le_left _ _
    have hLeft : r ≤ min uvt.choose shell.choose := hBefore.trans (min_le_left _ _)
    have hRight : r ≤ min (min ward.choose uvRadius.choose) (min plane.choose 1) :=
      hBefore.trans (min_le_right _ _)
    have hMid : r ≤ min ward.choose uvRadius.choose := hRight.trans (min_le_left _ _)
    have hEnd : r ≤ min plane.choose 1 := hRight.trans (min_le_right _ _)
    have hShellAt := shell.choose_spec.2 r hr (hLeft.trans (min_le_right _ _))
    have hLattice := packet8AtomicLatticeOn_of_sourceShellSummabilityByEdgeSet (I F hF) (hNative F hF)
    have hRows := packet8AtomicBandRowsOn_of_markedBudget hr hLattice hBudget
    have hP4At := packet8AtomicP4On_of_bandRows hShellAt hRows
    exact packet8NativeInputsForP8On_of_atomicP4_of_nativeBulk (I F hF) (C := C) (r := r)
        (density F hF).choose_spec.1 hr (hEnd.trans (min_le_right _ _))
        uvAt.choose_spec.choose_spec.1 uvAt.choose_spec.choose_spec.2.1
        (hCorrected F hF) (hQuarticAt F hF) (density F hF).choose_spec.2 (hBulkAt F hF)
        hLattice
        hShellAt
        (uvt.choose_spec.2 r hr (hLeft.trans (min_le_left _ _)))
        (ward.choose_spec.2 r hr (hMid.trans (min_le_left _ _)))
        (uvRadius.choose_spec.2 r hr (hMid.trans (min_le_right _ _)))
        (plane.choose_spec.2 r hr (hEnd.trans (min_le_left _ _))) hP4At
  · intro F hF
    obtain ⟨β₉, hAt⟩ := hAnnular F hF
    refine ⟨β₉, fun β hβ hb x y hx => ?_⟩
    obtain ⟨B, hCompare⟩ := hAt β hβ hb x y hx
    exact packet9_annularEdgeSourceCumulantAt_of_largeScaleComparison _ B hCompare
  · intro F hF
    refine selectedDiagonalMass_of_s8SectionInputs_exactChart_guardedX109Caps
      F hF hksw hL hP hBulk hBrouwer hPrinted ?_ ?_
    · intro S p N lo hlo hGuards hStopped hReceive hSite hLongCaps
      let hFamilyMass := uvSectionLongNativeFamilyMassInputs_of_guardedSelectedContracts
        (hL := hL) (hP := hP) F hF S p N lo hlo hGuards hStopped hReceive hSite hLongCaps
      exact uvSectionS8LongNativeInputAfterFloor_of_familyInputs S p N lo hlo hFamilyMass
    · intro S p N lo hlo hGuards hStopped hReceive hSite hLongCaps hA hRatio hFamilyMass
      obtain ⟨Nsite, rate, budget, Kroot, Ksize, Abar, tRoot,
        hKroot, hKsize, hAbar, htRoot, hRatio', hBudget, hInputs⟩ :=
        uvSectionS8Y102Inputs_of_carrierClosed_withMassProfile (hF := hF)
          S p N lo hlo hGuards hStopped hReceive hSite hLongCaps hFamilyMass hRatio hA
      exact uvSectionS8NativeOmissionInputAfterFloor_of_profileAtReserves_and_binder
        S N p lo hlo hGuards hStopped hReceive hSite
        ⟨rate, budget, s8SelectedOmissionProfileAtReserves_of_uniformInputs S N p lo hlo hStopped
          rate budget Nsite Kroot Ksize Abar tRoot hKroot hKsize hAbar htRoot
          hRatio' hBudget hInputs⟩

/-- Route D on the selection with the history and terminal caps. The unified plane data and the
geometric retained-terminal estimate supply the Ward multiplier. The selected
UV quadratic form and anchored shell limits give the plane data, and the
native Taylor contract supplies the lattice telescope. The reference telescope
and tested majorant complete the annular comparison on the selected law.

| Premise | Content |
| --- | --- |
| `hBulk`, `hL`, `hksw`, `hPrinted` | External inputs |
| `hDensity` | hypothesis |
| `hAnchoredShell` | hypothesis |
| `hTerminalBound` | hypothesis |
| `hMarkedBudget` | hypothesis |
| `hComponents` | reference telescope and tested majorant near zero coupling |
-/
theorem coefficientRgTheorem_of_tracedWorkerProducers_remerged_atomicOn_p216_of_terminalCappedSelection_and_referenceComponentsNear
    (hBulk : WeightedBulkLocalStatisticsInput) (hL : FreeLiquidLawExistenceInput)
    (hksw : KSWDraft.Theorem1Statement) (hPrinted : GMT17Proposition10Input) :
    let ε : ℝ := (64 * (1 + Real.sqrt 1000))⁻¹
    let hε : 0 < ε := by dsimp [ε]; positivity
    let hsmall : Real.sqrt 1000 * ε ≤ 1 / 64 := by
      dsimp [ε]
      rw [mul_inv_le_iff₀ (by positivity)]
      nlinarith only [Real.sqrt_nonneg 1000]
    let hSelected (F : Family) (hF : Admissible F) :=
      packet10_stoppedProducersForP8_withNativeResponse_of_approvedInputsOnAndHistoryAndTerminalCap
        hF hL honeycombTorusParitySignInput_holds hBulk brouwerFixedPointInput_holds hksw hPrinted ε hε hsmall
    let I (F : Family) (hF : Admissible F) := (hSelected F hF).choose
    let hCaps (F : Family) (hF : Admissible F) := (hSelected F hF).choose_spec.2.2.1
    (hDensity : Packet8AtomicSupplyOn I hCaps (fun P => ∃ C, 0 < C ∧ Packet8AtomicDensityOn P C)) →
    (hAnchoredShell : ∀ F hF, ∃ R : ℝ≥0, 0 < R ∧ ∃ cap : ℝ, 0 < cap ∧
      ∀ i (g : ℝ), ‖(g : ℂ)‖₊ < R →
        let D := packet7C3SelectedChart (I F hF).hRun.selection.P i
        ∃ μ f, ∀ r : ℝ, 0 < r → r ≤ cap → Packet8AtomicAnchored D g r μ f) →
    let hS : ∀ F hF, SelectedTwoSourcePlane (I F hF) :=
      fun F hF => selectedTwoSourcePlane_of_anchoredShell (I F hF) (hAnchoredShell F hF)
    (hTerminalBound : ∀ F hF, ∃ R cap : ℝ, 0 < R ∧ 0 < cap ∧
      ∀ i, let D := packet7C3SelectedChart (I F hF).hRun.selection.P i
        ∀ (g r : ℝ), (g : ℂ) ∈ Metric.ball (0 : ℂ) R → 0 < r → r ≤ cap →
          (∀ k, ‖nativeStepRatio D (g : ℂ) k‖ < 1) →
          (∀ k, ∀ᶠ L : ℝ in atTop, nativeReceivingVacuum D (g : ℂ) L k ≠ 0) →
          ∀ (a b : Bool) (ψ : ℝ × ℝ → ℝ) (J₁ J₂ : 𝓢(ReferenceSamplingPlane, ℂ)),
              Packet8WardTestProfiles (packet8NativeBall r) ψ J₁ J₂ →
              let f₁ L := packet7C3WardPeriodizedFourier D L (packet8ProfileFourier J₁)
              let f₂ L := packet7C3WardPeriodizedFourier D L (packet8ProfileFourier J₂)
              let T L := packet7C3WardTestedTerminalScalar D (g : ℂ) L
                (packet8ChiralitySign a) (packet8ChiralitySign b) (f₁ L) (f₂ L)
              ∃ C q : ℝ, 0 ≤ q ∧ q < 1 ∧
                ∀ H, ∀ᶠ L : Ici (1 : ℝ) in atTop, ‖T L.val H‖ ≤ C * q ^ H) →
    let hQuartic : Packet8AtomicSupplyOn I hCaps (fun P => Packet8AtomicQuarticOn P) :=
      fun F hF _ _ => (hSelected F hF).choose_spec.2.2.2.2.1
    let hWard := wardSupply_onSelectedFamily_of_terminalBound hPrinted I hCaps
      (fun F hF => (hSelected F hF).choose_spec.2.2.2.1) hQuartic hS hTerminalBound
    let hUV : Packet8AtomicSupplyOn I hCaps (fun P =>
      ∃ γ δ : ℝ, 0 < γ ∧ 0 < δ ∧ Packet8AtomicRadius (fun r => Packet8AtomicUVCommonDiscOn P r γ δ)) :=
      fun F hF _ _ => uvCommonDisc_of_twoSourcePlane (hS F hF)
    let hSignedVolumeLimits : ∀ F hF, Packet8AtomicMemberAnchoredLimitsOn (I F hF) :=
      fun F hF => (selectedLimits_of_twoSourcePlane (hS F hF)).1
    let hPlane : ∀ F hF, Packet8DerivativeFirstPlaneLimitsOn (I F hF) :=
      fun F hF =>
        let ⟨R, hR, cap, hc, hLimits⟩ := (selectedLimits_of_twoSourcePlane (hS F hF)).2
        ⟨R, hR, cap, hc, fun i g hg => (hLimits i g hg).1⟩
    let hUVRadius : Packet8AtomicSupplyOn I hCaps (fun P => Packet8AtomicRadius (Packet8AtomicUVRadiusOn P)) :=
      fun F hF hCap hAt => packet8_atomicUVRadiusOn_of_derivativeFirstPlaneLimits (I F hF)
        (hQuartic F hF hCap hAt) (hPlane F hF)
    let hShell := packet8_atomicShellSupply_of_quartic_and_vacuumCapOn
      hQuartic (fun F hF => (hSelected F hF).choose_spec.2.2.2.1)
    let hPlaneShell := packet8_atomicPlaneSupply_of_quartic_and_memberAnchoredLimitsOn
      hQuartic hSignedVolumeLimits
    let density (F : Family) (hF : Admissible F) := packet8AtomicSupply_atOn hDensity F hF
    let uv (F : Family) (hF : Admissible F) := packet8AtomicSupply_atOn hUV F hF
    let radiusBeforeBand (F : Family) (hF : Admissible F) :=
      min (min (packet8AtomicSupply_atOn hUVRadius F hF).choose
        (packet8AtomicSupply_atOn hShell F hF).choose)
        (min (min (packet8AtomicSupply_atOn hWard F hF).choose
          (uv F hF).choose_spec.choose_spec.2.2.choose)
          (min (packet8AtomicSupply_atOn hPlaneShell F hF).choose 1))
    (hMarkedBudget : ∀ F hF, Packet8C3OrdinaryHistoryMarkOn (I F hF) → ∃ band : ℝ, 0 < band ∧
      Packet8AtomicMarkedBudgetOn (I F hF) (density F hF).choose (min (radiusBeforeBand F hF) band)) →
    (hComponents : ∀ F hF,
      Packet9SelectedScaleBelowTerminalShellCapOn (I F hF) hPrinted ε hε hsmall →
      Packet9AtomicReferenceComponentsNear (I F hF)) →
    CoefficientRgTheorem := by
  intro ε hε hsmall hSelected I hCaps hDensity hAnchoredShell hS hTerminalBound
    hQuartic hWard hUV hSignedVolumeLimits hPlane hUVRadius hShell hPlaneShell density uv
    radiusBeforeBand hMarkedBudget hComponents
  exact coefficientRgTheorem_of_tracedWorkerProducers_remerged_atomicOn_p216_of_terminalCappedSelection_and_referenceComponentsNear_on
    hBulk hL hksw hPrinted ε hε hsmall I hCaps
    (fun F hF => (hSelected F hF).choose_spec.2.2.2.1)
    (fun F hF => (hSelected F hF).choose_spec.2.2.2.2.1)
    (fun F hF => (hSelected F hF).choose_spec.2.2.2.2.2.1)
    (fun F hF => (hSelected F hF).choose_spec.2.2.2.2.2.2.1)
    (fun F hF => (hSelected F hF).choose_spec.2.2.2.2.2.2.2.1)
    (fun F hF => (hSelected F hF).choose_spec.2.2.2.2.2.2.2.2.2.2.1)
    (fun F hF => (hSelected F hF).choose_spec.2.2.2.2.2.2.2.2.2.2.2.2.2.1)
    hDensity hAnchoredShell hTerminalBound hMarkedBudget hComponents

end TiltedIsing.Impl.RG.Weak51
