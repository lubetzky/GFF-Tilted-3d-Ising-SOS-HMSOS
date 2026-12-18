-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorUVSectionShortFibrePriceBudget
import all TiltedIsing.Impl.RG.CommonSignedTreeTorusT3UVFieldLongPrincipalFixedActivity

/-! # Scale-sensitive rooted pressure for short endpoints -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Filter Lozenge Transfer Weak51 PhysicalT3Successor
open scoped Classical ENNReal

/-- The pressure activity has a uniform rooted bound at the moving
temperature scale, with a torus floor fixed before temperature. -/
theorem uvSectionS8ShortPressureActivity_rootedCap
    (F : TemperatureIndexedFamily (ℝ × ℝ)) (W : CoefficientRgCompactLiquidWeightSet)
    {K p Cd cd : ℝ} (hK : 1 ≤ K) (hp : 0 < p) (hCd : 0 < Cd)
    (hcdt : cd ≤ F.c₀) (hcdf : cd ≤ (3 * p / 32) * F.c₀) :
    ∃ C : ℝ, ∃ N : ℕ, 0 < C ∧
      ∀ᶠ β : ℝ in atTop, ∀ {support : ℝ} {s : {x : ℝ // 0 < x}} {b : ℝ}
        {P : VacuumPacketOneMember W support s b} (d : UVSectionS8PhysicalDatum (F.slice β) P β),
        N ≤ d.T.scale → ∀ x,
          (∑' q, if x ∈ torusFirstTreesInputSupport q then
            uvSectionS8ShortPressureActivity d K p q *
              TiltedIsing.Impl.rootedTreeExpWeight (ENNReal.ofReal (p / 16))
                (torusFirstTreesInputSupport q)
            else 0) ≤ ENNReal.ofReal (C * coefficientRgMovingScale Cd cd β) := by
  let v := p / 16
  have hv : 0 ≤ v := by dsimp [v]; positivity
  obtain ⟨Kt, hKt, hthin⟩ := torusFirstTrees_thinRootedSum_expBound_indexed F K v hK hv
  obtain ⟨Kf, N, hKf, hfat⟩ := principalFatRootedSum_of_fixedSizeFloor F (p / 2) v
    (by positivity) hv (by dsimp [v]; linarith)
  refine ⟨(Kt + Kf) / Cd, N, by positivity, ?_⟩
  filter_upwards [hthin, hfat, eventually_ge_atTop (1 : ℝ)] with β hthin hfat hβ
  intro support s b P d hN x
  let thin (q : RGTorusPattern d.T) :=
    ENNReal.ofReal ((K * rgFermionThinRate (F.slice β) β) ^ (2 * rgTorusPatternSize q))
  let fat (q : RGTorusPattern d.T) := if d.Q.torusFatPart d.T d.hT q = 0 then 0
    else ENNReal.ofReal (Real.exp (-(p / 2) * rgTorusPatternSize q))
  have ht := hthin d.hβ d.ξ d.hξ d.Q d.T d.hT thin (fun _ => le_rfl) x
  have hf := hfat d.hβ d.ξ d.hξ d.Q d.T d.hT hN fat
    (fun q hq => if_pos hq) (fun q => by unfold fat; split <;> simp) x
  rw [show -(p / 2 - 2 * v) / 4 = -(3 * p / 32) by dsimp [v]; ring] at hf
  have hscale := uvPrincipal_rootedDecay_le_movingScale F hKt.le hKf.le hp hCd le_rfl
    hcdt hcdf d.hβ hβ
  refine le_trans ?_ (le_trans (add_le_add ht hf) ?_)
  · rw [Summable.tsum_sum ENNReal.summable ENNReal.summable]
    simp only [uvSectionS8ShortPressureActivity, zero_mul, ite_self, tsum_zero, add_zero]
    rw [← ENNReal.tsum_add]
    apply ENNReal.tsum_le_tsum
    intro q
    change (if x ∈ rgTorusPatternSupport q then (thin q + fat q) *
      TiltedIsing.Impl.rootedTreeExpWeight (ENNReal.ofReal v) (rgTorusPatternSupport q) else 0) ≤ _
    split_ifs <;> simp [add_mul]
  · rw [← ENNReal.ofReal_add (mul_nonneg hKt.le (Real.exp_nonneg _))
      (mul_nonneg hKf.le (Real.exp_nonneg _))]
    exact ENNReal.ofReal_le_ofReal hscale

end TiltedIsing.Impl.RG.Packet3
