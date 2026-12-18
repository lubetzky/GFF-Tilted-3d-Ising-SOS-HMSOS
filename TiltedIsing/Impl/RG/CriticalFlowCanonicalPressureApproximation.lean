-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CriticalFlowCanonicalVacuumPressure
public import TiltedIsing.Impl.RG.CriticalFlowCanonicalFreeDeterminantPressure
import all TiltedIsing.Impl.RG.CriticalFlowColdMatching
import Mathlib.Tactic

/-! # The total native pressure in the canonical log gauge -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Dimers Filter Topology Transfer Weak51
open scoped ENNReal

/-- On the same native matched member, the pressure in the two-sided
partition normalization is uniformly close to the free pressure in the
original weight gauge. The prepared planar history and shell bounds are
the ones used in the zero-source normalization comparison
(Theorem 5.39 [`thm:canonical-local-limit`]; Lemma 5.43 [`lem:pressure-equal-density`]). Uses the honeycomb-parity and free-liquid inputs. -/
theorem physicalPacketFive_canonicalPressureApproximation_of_preparedBounds
    (F : TemperatureIndexedFamily (ℝ × ℝ)) (W : CoefficientRgCompactLiquidWeightSet)
    (hexistence : FreeLiquidLawExistenceInput) (hparity : HoneycombTorusParitySignInput)
    (support ε : ℝ) (hSupport : 0 < support) (hε : 0 < ε) :
    ∃ cap > (0 : ℝ),
      ∀ {s : {x : ℝ // 0 < x}} {b : ℝ} (P : VacuumPacketOneMember W support s b),
        s.val ≤ cap → b ≤ cap →
      ∀ (κ ρ c₁ cΓ cGram M C₀ c₀ Y : ℝ),
        0 < κ → 0 < ρ → 0 ≤ c₁ → 0 < cGram → cΓ ≤ cGram → 0 ≤ M → 0 < C₀ → 0 < c₀ → 0 < Y →
        4 * ((5/4) * Real.sqrt cGram / ρ) ≤ 1 →
      ∀ᶠ β : ℝ in atTop, let Fβ := F.slice β
      ∀ (hβ : β ∈ Fβ.betaRange) (ξ : ℝ × ℝ) (hξ : ξ ∈ Fβ.parameterRange)
        (_Q : RGCoefficientSplitCertificate Fβ β hβ ξ hξ),
      ∀ (i : W.weights) (y : DressedSourceParameter s.val b),
        ‖y.val‖ ≤ Y * coefficientRgMovingScale C₀ c₀ β →
        let A := movingNativeChart (P.O i y)
        let D := physicalNativeShellChart A
        ∀ (V : JetKernel A.shell.p)
          (u : (j : ℕ) → KernelState (physicalKernelChart A false) j),
          PhysicalT3ReferenceHistory A V u →
          (∀ j, SourceRGShellBounds D j κ c₁ cΓ (PhysicalT2BulkHistory.shells A V j)) →
          (∀ j, (PhysicalT2BulkHistory.input A V j).normAt κ ((5/4) * ρ) (infraredScale D.shell j) ≤
            ENNReal.ofReal (M * coefficientRgMovingScale C₀ c₀ β)) →
          let p := hmsosTunedDressedPressure (sourceFastSetup (P.fast i) y) +
            (physicalT3NativeVacuumDensity Fβ β ξ P i y V u ρ cGram).re
          |p - Real.log i.val.a -
            freeSectorLogWeightPressure (coefficientRgLogLiquidCoordinates i.val)| ≤ ε := by
  obtain ⟨sV, hsV, hVac⟩ := physicalT3_nativeVacuumDensity_small_of_preparedBounds F W
    hexistence hparity support (ε/2) hSupport (half_pos hε)
  obtain ⟨sD, hsD, hDet⟩ := physicalPacketFive_canonicalDeterminant_toFreePressure_on_member W
  refine ⟨min sD (min 1 sV), lt_min hsD (lt_min one_pos hsV), ?_⟩
  intro s b P hs hb κ ρ c₁ cΓ cGram M C₀ c₀ Y hκ hρ hc₁ hGram hCost hM hC₀ hc₀ hY hReserve
  have hDet := hDet P (hs.trans (min_le_left ..)) (hb.trans (min_le_left ..)) hC₀ hc₀
    (show 0 < 3*Y by positivity) (ε/2) (half_pos hε)
  have hVac := hVac P (hs.trans ((min_le_right ..).trans (min_le_right ..)))
    (hb.trans ((min_le_right ..).trans (min_le_left ..))) κ ρ c₁ cΓ cGram M C₀ c₀
    hκ hρ hc₁ hGram hCost hM hC₀ hc₀ hReserve
  filter_upwards [hDet, hVac] with β hDet hVac
  intro Fβ hβ ξ hξ Q i y hy A D V u hHist hShell hMass p
  have hDet := hDet i y ((packetFour_chartNorm_le_three_norm y.val).trans
    ((mul_le_mul_of_nonneg_left hy (by norm_num : (0 : ℝ) ≤ 3)).trans_eq (by ring)))
  let Δ := physicalT3NativeVacuumDensity Fβ β ξ P i y V u ρ cGram
  have hVac := (Complex.abs_re_le_norm Δ).trans (hVac hβ ξ hξ Q i y V u hHist hShell hMass)
  let pD := hmsosTunedDressedPressure (sourceFastSetup (P.fast i) y)
  let f := freeSectorLogWeightPressure (coefficientRgLogLiquidCoordinates i.val)
  change |pD + Δ.re - Real.log i.val.a - f| ≤ ε
  rw [show pD + Δ.re - Real.log i.val.a - f = (pD - Real.log i.val.a - f) + Δ.re by ring]
  exact (abs_add_le _ _).trans ((add_le_add hDet hVac).trans_eq (add_halves ε))

end TiltedIsing.Impl.RG.Packet3
