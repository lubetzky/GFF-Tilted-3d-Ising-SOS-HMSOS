-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.AtomicUVRadiusFromSelectedScalarsQuarticOn
public import TiltedIsing.Impl.RG.ReferenceTerminalTailRepaired
import TiltedIsing.Impl.RG.AtomicUVScalarPeriodOn
import TiltedIsing.Impl.RG.UVScalarSupportedCompact
import TiltedIsing.Impl.RG.ReferenceTerminalTailRepairedClause
import TiltedIsing.Impl.Reference.W4UniformChartBounds
import TiltedIsing.Impl.Reference.SelectedReceivingVacua

/-! # The UV radius from the derivative-first two-source plane limit -/

public section

namespace TiltedIsing.Impl.RG.Weak51

open Dimers Filter Lozenge Set
open TiltedIsing.Impl.Reference TiltedIsing.Impl.Reference.GMT17Printed
open TiltedIsing.Impl.Reference.Packet7R1 TiltedIsing.Impl.Transfer
open TiltedIsing.Impl.Brouwer TiltedIsing.Impl.HoneycombParity
open scoped NNReal SchwartzMap Topology

/-- The chart-uniform scalar germ and the stopped quartic bound supply the
 UV-radius binder given the signed two-source real-period convergence
of the derivative-first scalar values on a common disc. -/
theorem packet8_atomicUVRadiusSupply_of_p217DerivativeFirstPlaneLimits
    (hBulk : WeightedBulkLocalStatisticsInput) (hL : FreeLiquidLawExistenceInput)
    (hksw : KSWDraft.Theorem1Statement) (hPrinted : GMT17Proposition10Input) :
    let hSelected (F : Family) (hF : Admissible F) :=
      packet10_stoppedProducersForP8_withNativeResponse_of_approvedInputsOn
        hF hL honeycombTorusParitySignInput_holds hBulk brouwerFixedPointInput_holds hksw hPrinted
    let I (F : Family) (hF : Admissible F) := (hSelected F hF).choose
    let hCaps (F : Family) (hF : Admissible F) := (hSelected F hF).choose_spec.2.2.1
    (hPlane : ∀ F hF, ∃ R : ℝ≥0, 0 < R ∧ ∃ cap : ℝ, 0 < cap ∧
      ∀ i (g : ℝ), ‖(g : ℂ)‖₊ < R →
        let D := packet7C3SelectedChart (I F hF).hRun.selection.P i
        ∀ J : Fin 2 → Bool → 𝓢(ReferenceSamplingPlane, ℂ),
          Packet9FourierSupportedIn cap J →
          ∃ u : ℂ, Tendsto (packet9UVScalarDFLim D g J) atTop (𝓝 u)) →
    Packet8AtomicSupplyOn I hCaps (fun P => Packet8AtomicRadius (Packet8AtomicUVRadiusOn P)) := by
  intro hSelected I hCaps hPlane
  apply packet8_atomicUVRadiusSupply_of_p217SelectedScalars hBulk hL hksw hPrinted
  intro F hF
  let S := (I F hF).hRun.selection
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
  obtain ⟨Rplane, hRplane, cap, hcap, hLimit⟩ := hPlane F hF
  refine ⟨min Ruv Rplane, lt_min hRuv hRplane, cap, hcap, ?_⟩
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

end TiltedIsing.Impl.RG.Weak51
