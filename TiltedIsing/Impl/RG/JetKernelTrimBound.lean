-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.JetKernelQuadraticTrimBound
public import TiltedIsing.Impl.RG.JetKernelQuarticTrimBound
public import TiltedIsing.Impl.RG.JetKernelTrimInputMass
public import TiltedIsing.Impl.RG.JetKernelTrimCoefficientAssembly
import Mathlib.Tactic

/-!
# The trimming norm inequality
 The sampling constant is uniform in scale and
real offset; moment constants are chosen after the fixed positive
spatial exponent and before the shell, degree, kernel and range.
The complete norm has constant `6 c_S max(Cmom1,Cmom2)`.
The independent initial-endpoint bound is not asserted here.
-/

public section
open Classical
open scoped BigOperators ENNReal
namespace TiltedIsing.Impl.RG

variable [JetSamplingKernel]

/-- The main norm inequality for the constructed
trimming map. Constants are uniform in shell, scale, degree and range.
The small-scale condition is the sampling chart used by the sampling identity. -/
theorem JetKernel.trim_normAt_le :
    ∃ cS c : ℝ, 1 ≤ cS ∧ 0 < c ∧ ∀ κ : ℝ, 0 < κ → κ ≤ c →
      ∃ Cmom1 Cmom2 : ℝ, 1 ≤ Cmom1 ∧ 1 ≤ Cmom2 ∧
        ∀ (D : InfraredShellData) (h : ℕ), JetSamplingKernel.Valid D (h + 1) →
          ∀ (ρ : ℝ) (p : Fin 2 → ℝ × ℝ) (K : JetKernel p),
          (K.trim D (h + 1)).normAt κ ρ (infraredScale D (h + 1)) ≤
            ENNReal.ofReal (6 * cS * max Cmom1 Cmom2) *
              K.pretrimNorm κ ρ (infraredScale D h) := by
  obtain ⟨CQ, cQ, hCQ, hcQ, hQ⟩ := JetKernel.quadraticTrimCoefficient_mass_le
  obtain ⟨CF, cF, hCF, hcF, hF⟩ := JetKernel.quarticTrimCoefficient_mass_le
  let cS := max 1 (max CQ CF)
  have hcS : 1 ≤ cS := le_max_left _ _
  have hQcS : CQ ≤ cS := (le_max_left CQ CF).trans (le_max_right _ _)
  have hFcS : CF ≤ cS := (le_max_right CQ CF).trans (le_max_right _ _)
  refine ⟨cS, min cQ cF, hcS, lt_min hcQ hcF, ?_⟩
  intro κ hκ hκc
  obtain ⟨MQ, hMQ, hq⟩ := hQ κ hκ (hκc.trans (min_le_left _ _))
  obtain ⟨MF, hMF, hf⟩ := hF κ hκ (hκc.trans (min_le_right _ _))
  let Cmom1 := max 1 MF
  let Cmom2 := max 1 MQ
  have hm1 : 1 ≤ Cmom1 := le_max_left _ _
  have hm2 : 1 ≤ Cmom2 := le_max_left _ _
  have hM : 1 ≤ max Cmom1 Cmom2 := hm1.trans (le_max_left _ _)
  have hQM : MQ ≤ max Cmom1 Cmom2 := (le_max_right _ _).trans (le_max_right _ _)
  have hFM : MF ≤ max Cmom1 Cmom2 := (le_max_right _ _).trans (le_max_left _ _)
  have hQconst : 6 * CQ * MQ ≤ 6 * cS * max Cmom1 Cmom2 := by
    have hh := mul_le_mul hQcS hQM hMQ.le (by linarith : 0 ≤ cS)
    nlinarith
  have hFconst : 6 * CF * MF ≤ 6 * cS * max Cmom1 Cmom2 := by
    have hh := mul_le_mul hFcS hFM hMF.le (by linarith : 0 ≤ cS)
    nlinarith
  have hR : (1 : ENNReal) ≤ ENNReal.ofReal (6 * cS * max Cmom1 Cmom2) := by
    have hh : 1 ≤ 6 * cS * max Cmom1 Cmom2 := by
      have hp := mul_le_mul hcS hM (by norm_num : (0 : ℝ) ≤ 1) (by linarith : 0 ≤ cS)
      nlinarith
    simpa only [ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal hh
  refine ⟨Cmom1, Cmom2, hm1, hm2, ?_⟩
  intro D h hd ρ p K
  have hs : 0 ≤ infraredScale D h :=
    (div_pos D.dStar.property (by positivity : (0 : ℝ) < 2 ^ h)).le
  rw [infraredScale_succ]
  apply K.trim_normAt_half_le_of_coefficientMass_bounds D (h + 1) κ ρ
    (infraredScale D h) hκ.le hs (ENNReal.ofReal (6 * cS * max Cmom1 Cmom2)) hR
  · have hh := hq D h hd p K
    rw [infraredScale_succ] at hh
    exact hh.trans (mul_le_mul (ENNReal.ofReal_le_ofReal hQconst)
      (K.quadraticTrim_inputMass_le κ (infraredScale D h)) bot_le bot_le)
  · have hh := hf D h hd p K
    rw [infraredScale_succ] at hh
    exact hh.trans (mul_le_mul (ENNReal.ofReal_le_ofReal hFconst)
      (K.quarticTrim_inputMass_le κ (infraredScale D h)) bot_le bot_le)

/-- The constructed trimming map preserves the analytic carrier:
finite pre-trimming norm gives finite output norm. Output finiteness
is a consequence of the trimming estimate, not an extra envelope premise. -/
theorem jetTrim_finiteAt_of_pretrimNorm_lt_top :
    ∃ c : ℝ, 0 < c ∧ ∀ κ : ℝ, 0 < κ → κ ≤ c →
      ∀ (D : InfraredShellData) (h : ℕ), JetSamplingKernel.Valid D (h + 1) →
        ∀ (ρ : ℝ) (p : Fin 2 → ℝ × ℝ) (K : JetKernel p),
        K.pretrimNorm κ ρ (infraredScale D h) < ⊤ →
          (K.trim D (h + 1)).FiniteAt κ ρ (infraredScale D (h + 1)) := by
  obtain ⟨cS, c, _, hc, hb⟩ := JetKernel.trim_normAt_le
  refine ⟨c, hc, ?_⟩
  intro κ hκ hκc
  obtain ⟨M1, M2, _, _, hm⟩ := hb κ hκ hκc
  intro D h hd ρ p K hK
  exact lt_of_le_of_lt (hm D h hd ρ p K) (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hK)

end TiltedIsing.Impl.RG
