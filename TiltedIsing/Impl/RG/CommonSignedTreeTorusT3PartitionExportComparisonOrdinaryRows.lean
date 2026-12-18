-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3PartitionExportComparisonRateTransport

public section

namespace TiltedIsing.Impl.RG.Packet3

open Dimers Grassmann Lozenge Transfer
open scoped ENNReal

/-- Reuse the initialized ordinary charts for the sourced restart at any
admissible wider spatial rate. The mass ceiling and winding prefactor are
fixed before the receiving frame by shrinking the cold activity. -/
theorem s8Stopped_comparisonOrdinaryRows_of_coldPrefix
    {T : RGTorusShape} (G : CoefficientRgSampledPhysicalGrid T)
    (D : AdaptedInfraredCutoffData) (V : ℕ → JetKernel D.shell.p)
    (J : ℕ) (Q : ℕ → FiniteVolumeJetChart (torusFirstStepModePeriodLattice T))
    {κ κWide κCalc ρ b Aerr d B rate c : ℝ}
    (hκ : 0 ≤ κ) (hρ : 0 < ρ) (hκWide : κ ≤ κWide) (hWide : κWide ≤ κCalc)
    (hRate : c ≤ rate) (hB : 0 ≤ B) (hCold : Aerr * d ≤ min b B)
    (hV : ∀ j, (V j).FiniteAt κ ρ (infraredScale D.shell j))
    (hCalc : ∀ j, (V j).FiniteAt κCalc ρ (infraredScale D.shell j)) :
    let Γ := torusFirstStepModePeriodLattice T
    let s := infraredScale D.shell
    let P j := G.periodize D hκ hρ j (V j) (hV j)
    (∀ j ≤ J, max ‖Q j‖ ‖P j‖ ≤ b + Aerr * d ∧
      ‖Q j - P j‖ ≤ Aerr * d * Real.exp (-rate * Real.sqrt ((T.scale : ℝ) * s j))) →
    ∃ hw : ∀ j, (V j).FiniteAt κWide ρ (s j),
      let W j := G.periodize D (hκ.trans hκWide) hρ j (V j) (hw j)
      ∀ j ≤ J, max ‖Q j‖ ‖P j‖ ≤ 2 * b ∧
        ‖Q j - P j‖ ≤ B * Real.exp (-c * Real.sqrt ((T.scale : ℝ) * s j)) ∧
        finiteVolumeJetChartDecode Γ κ ρ (s j) (P j) =
          finiteVolumeJetChartDecode Γ κWide ρ (s j) (W j) := by
  intro Γ s P hQ
  have hPositive (j : ℕ) : 0 < s j := div_pos D.shell.dStar.property (pow_pos zero_lt_two _)
  have hw (j : ℕ) : (V j).FiniteAt κWide ρ (s j) :=
    ((V j).normAt_le_of_spatialWeight_le (hPositive j).le hWide).trans_lt (hCalc j)
  refine ⟨hw, ?_⟩
  intro W j hj
  obtain ⟨hMass, hWind⟩ := hQ j hj
  refine ⟨hMass.trans ?_, hWind.trans ?_,
    s8Stopped_periodize_decode_eq_of_two_rates G D j (V j) hκ (hκ.trans hκWide) hρ (hV j) (hw j)⟩
  · linarith only [hCold.trans (min_le_left b B)]
  · exact mul_le_mul (hCold.trans (min_le_right b B))
      (Real.exp_le_exp.mpr
        (mul_le_mul_of_nonneg_right (neg_le_neg hRate) (Real.sqrt_nonneg _)))
      (Real.exp_pos _).le hB

end TiltedIsing.Impl.RG.Packet3
