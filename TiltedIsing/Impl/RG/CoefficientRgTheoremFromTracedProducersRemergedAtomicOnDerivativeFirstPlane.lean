-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CoefficientRgTheoremFromTracedProducersRemergedAtomicOnMarkedBudgetAndSourceShell
public import TiltedIsing.Impl.RG.AtomicUVRadiusFromDerivativeFirstPlaneOn
import TiltedIsing.Impl.RG.AtomicStoppedCouplingDiscOn
import TiltedIsing.Impl.RG.AtomicUVScalarPeriodOn
import TiltedIsing.Impl.RG.UVScalarSupportedCompact
import TiltedIsing.Impl.RG.ReferenceTerminalTailRepairedClause
import TiltedIsing.Impl.Reference.W4UniformChartBounds
import TiltedIsing.Impl.Reference.SelectedReceivingVacua

/-! # Compact Route D with derivative-first plane limits -/

@[expose] public section

namespace TiltedIsing.Impl.RG.Weak51

open Dimers Filter Lozenge MeasureTheory Set FiniteWindow.TwoRun
open TiltedIsing.Impl.Brouwer TiltedIsing.Impl.HoneycombParity
open TiltedIsing.Impl.Height TiltedIsing.Impl.Reference TiltedIsing.Impl.Transfer
open TiltedIsing.Impl.Reference.GMT17Printed TiltedIsing.Impl.Reference.Packet7R1
open TiltedIsing.Impl.RG.Packet3 TiltedIsing.Impl.RG.Packet3.PhysicalT3Successor
open scoped NNReal ContDiff RealInnerProductSpace SchwartzMap Topology

/-- Chart-uniform signed two-source real-period convergence of the
derivative-first scalar values on a common disc and Fourier support cap. -/
def Packet8DerivativeFirstPlaneLimitsOn {F : Family} {hF : Admissible F}
    (P : Packet10SectorLawStoppedProducerInputsForP8On F hF) : Prop :=
  ∃ R : ℝ≥0, 0 < R ∧ ∃ cap : ℝ, 0 < cap ∧
    ∀ i (g : ℝ), ‖(g : ℂ)‖₊ < R →
      let D := packet7C3SelectedChart P.hRun.selection.P i
      ∀ J : Fin 2 → Bool → 𝓢(ReferenceSamplingPlane, ℂ),
        Packet9FourierSupportedIn cap J →
        ∃ u : ℂ, Tendsto (packet9UVScalarDFLim D g J) atTop (𝓝 u)

/-- Supply the UV radius on the given stopped selection from its quartic
bound and signed two-source plane convergence. -/
theorem packet8_atomicUVRadiusOn_of_derivativeFirstPlaneLimits
    {F : Family} {hF : Admissible F} (P : Packet10SectorLawStoppedProducerInputsForP8On F hF)
    (hQuartic : Packet8AtomicQuarticOn P) (hPlane : Packet8DerivativeFirstPlaneLimitsOn P) :
    Packet8AtomicRadius (Packet8AtomicUVRadiusOn P) := by
  let S := P.hRun.selection
  let lo := S.s.val / (4 * (1 + S.b * S.s.val))
  have hlo : 0 < lo :=
    div_pos S.s.property (mul_pos (by norm_num)
      (add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg S.P.hb.le S.s.property.le)))
  let ε : ℝ := (64 * (1 + Real.sqrt 1000))⁻¹
  have hε : 0 < ε := by dsimp [ε]; positivity
  have hsmall : Real.sqrt 1000 * ε ≤ 1/64 := by
    dsimp [ε]
    rw [mul_inv_le_iff₀ (by positivity)]
    nlinarith [Real.sqrt_nonneg 1000]
  obtain ⟨Ruv, hRuv, hUV⟩ :=
    packet9UVScalar_supported_on_compact (hi := 1/2) hlo (pow_pos S.s.property 2) ε hε hsmall
  obtain ⟨Rplane, hRplane, cap, hcap, hLimit⟩ := hPlane
  have hCoupling := (packet8_atomicStoppedCoupling_mem_commonDiscs_of_quarticOn
    P hQuartic (lt_min hRuv hRplane) (zero_lt_one : (0 : ℝ) < 1)).mono
    fun _ h hbase β hβ hb x y hx => (h hbase β hβ hb x y hx).1
  refine packet8_atomicUVRadiusOn_of_selectedScalarLimits_and_coupling P hcap hCoupling ?_
  intro i g hg D
  have hWidth : packet7InitialRadius D / 2 ∈ Icc lo (1/2) :=
    (packet7C3SelectedChart_gaussianWidth_mem_compact S.P i).2
  have hΔ : S.s.val ^ 2 ≤ (packet7C3Parameters D).discriminant :=
    packet7W4_selectedChart_discriminant_ge S.P i
  have hGerm {m} {J : Fin m → Bool → 𝓢(ReferenceSamplingPlane, ℂ)}
      (hJ : Packet9FourierSupportedIn cap J) :=
    hUV D hWidth hΔ hJ g (hg.trans_le (min_le_left _ _))
  refine ⟨fun J₁ J₂ hJ => (hGerm (packet9FourierSupportedIn_four hJ)).mono (fun _ h => h.1), ?_⟩
  intro J hJ
  obtain ⟨u, hU⟩ := hLimit i g (hg.trans_le (min_le_right _ _)) J hJ
  exact packet9PlaneUVLimit_of_cutoffInterchange_and_derivativeFirstPeriod
    ((hGerm hJ).mono fun _ h => h.2) hU

/-- Compact Route D on one receiving-capped stopped run, with the band radius
intersected with the uniform shell, plane, Ward and UV test radii. The same
run supplies the quartic and corrected estimates and the native bulk response.

| Premise | Content |
| --- | --- |
| `hBulk`, `hL`, `hksw`, `hPrinted` | External inputs |
| `hDensity` | hypothesis |
| `hPlane` | Derivative-first two-source plane convergence |
| `hAnnular` | hypothesis |
| `hSignedVolumeLimits` | hypothesis |
| `hWard` | hypothesis |
| `hUV` | hypothesis |
| `hMarkedBudget` | hypothesis |
-/
theorem coefficientRgTheorem_of_tracedWorkerProducers_remerged_atomicOn_p216_markedBudget_of_derivativeFirstPlaneLimits
    (hBulk : WeightedBulkLocalStatisticsInput) (hL : FreeLiquidLawExistenceInput)
    (hksw : KSWDraft.Theorem1Statement) (hPrinted : GMT17Proposition10Input) :
    let hSelected (F : Family) (hF : Admissible F) :=
      packet10_stoppedProducersForP8_withNativeResponse_of_approvedInputsOnAndSourceShell
        hF hL honeycombTorusParitySignInput_holds hBulk brouwerFixedPointInput_holds hksw hPrinted
    let I (F : Family) (hF : Admissible F) := (hSelected F hF).choose
    let hCaps (F : Family) (hF : Admissible F) := (hSelected F hF).choose_spec.2.2.1
    (hDensity : Packet8AtomicSupplyOn I hCaps (fun P => ∃ C, 0 < C ∧ Packet8AtomicDensityOn P C)) →
    (hPlane : ∀ F hF, Packet8DerivativeFirstPlaneLimitsOn (I F hF)) →
    (hWard : Packet8AtomicSupplyOn I hCaps (fun P => Packet8AtomicRadius (Packet8AtomicWardOn P))) →
    (hUV : Packet8AtomicSupplyOn I hCaps (fun P =>
      ∃ γ δ : ℝ, 0 < γ ∧ 0 < δ ∧ Packet8AtomicRadius (fun r => Packet8AtomicUVCommonDiscOn P r γ δ))) →
    (hSignedVolumeLimits : ∀ F hF, Packet8AtomicMemberAnchoredLimitsOn (I F hF)) →
    let hQuartic : Packet8AtomicSupplyOn I hCaps (fun P => Packet8AtomicQuarticOn P) :=
      fun F hF _ _ => (hSelected F hF).choose_spec.2.2.2.2.1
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
    (hMarkedBudget : ∀ F hF, ∃ band : ℝ, 0 < band ∧
      Packet8AtomicMarkedBudgetOn (I F hF) (density F hF).choose (min (radiusBeforeBand F hF) band)) →
    (hAnnular : Packet10AtomicAnnularOn I) →
    CoefficientRgTheorem := by
  intro hSelected I hCaps hDensity hPlane hWard hUV hSignedVolumeLimits
    hQuartic hUVRadius hShell hPlaneShell density uv radiusBeforeBand hMarkedBudget hAnnular
  exact coefficientRgTheorem_of_tracedWorkerProducers_remerged_atomicOn_p216_markedBudget_of_nativeResponse_and_signedVolumeLimits_and_lattice
    hBulk hL hksw hPrinted hDensity hUVRadius hWard hUV hSignedVolumeLimits hMarkedBudget hAnnular

end TiltedIsing.Impl.RG.Weak51
