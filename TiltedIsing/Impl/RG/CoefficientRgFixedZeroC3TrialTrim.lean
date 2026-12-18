-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CriticalFlowResizedEndpoint
public import TiltedIsing.Impl.RG.CoefficientRgUniformMatchedEndpoint
import TiltedIsing.Impl.RG.CoefficientRgEndpointCompensation
import Mathlib.Tactic

/-! # Transport the first-step endpoint budget to the outer trim -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open scoped ENNReal

/-- An endpoint budget measured at the first integration's outer scale
gives an outer trim budget. The scale transport costs a factor two
and uses the same spatial norm. -/
theorem physicalPacketFive_c3TrialTrim_of_endpointBudget :
    ∃ C a : ℝ, 0 < C ∧ 0 < a ∧
      ∀ (D : AdaptedInfraredCutoffData) (κ : {u : ℝ // 0 < u}), κ.val ≤ a →
        ∀ (ρ : ℝ), 0 ≤ ρ →
        ∀ (ε : ConditionalRGDegreeParameter), Real.sqrt 2 * ρ * ε.val ≤ 1 →
        ∀ (W : RenormalizedQuasiparticleInteraction) (hp : W.fermiPoint = D.shell.p) (d : ℝ),
          0 ≤ d →
          conditionalRGInfraredEndpointNorm ε D.shell.dStar κ W.kernel ≤ ENNReal.ofReal d →
          let U : JetKernel D.shell.p := hp ▸ W.toJetKernel
          (@JetKernel.trim (jetF54SamplingKernel D) _ U D.shell 0).normAt
            κ.val ρ (infraredScale D.shell 0) ≤ ENNReal.ofReal (C * d) := by
  obtain ⟨C, a, hC, ha, hTrim⟩ := packetFour_initialTrim_le_of_halfCutoffEndpoint
  refine ⟨C * 2, a, mul_pos hC (by norm_num), ha, ?_⟩
  intro D κ hκ ρ hρ ε hε W hp d hd hEnd U
  let sh := (criticalHalfCutoff D).shell.dStar
  have hsh : sh.val = D.shell.dStar.val / 2 := rfl
  have hle : sh.val ≤ D.shell.dStar.val := by rw [hsh]; linarith [D.shell.dStar.property]
  have hratio : D.shell.dStar.val / sh.val = 2 := by
    rw [hsh]
    field_simp [D.shell.dStar.property.ne']
  have hHalf := (conditionalRGInfraredEndpointNorm_le_of_scale_le ε sh D.shell.dStar κ hle W.kernel).trans
    (mul_le_mul_right hEnd (ENNReal.ofReal (D.shell.dStar.val / sh.val)))
  rw [hratio, ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2)] at hHalf
  simpa only [mul_assoc] using hTrim D κ hκ ρ hρ ε hε W hp (2 * d) hHalf

end TiltedIsing.Impl.RG.Packet3
