-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Sector.FreeCentralSectorThetaPartition

import TiltedIsing.Impl.Sector.FreeCentralSectorGaussianShift
import TiltedIsing.Impl.Transfer.FreeWeightUniform

/-! # The Gaussian finite-size comparison at the matched center -/

@[expose] public section

namespace TiltedIsing.Impl.RG

open TiltedIsing.Impl.Lozenge

noncomputable section

private theorem eta_eq_partition_eta (τ : ℂ) :
    ModularForm.eta τ = Complex.exp (Real.pi * Complex.I * τ / 12) *
      ∏' n : ℕ, (1 - Complex.exp (2 * Real.pi * Complex.I * (n + 1 : ℂ) * τ)) := by
  simp only [ModularForm.eta, ModularForm.eta_q_eq_cexp, Function.Periodic.qParam]
  congr 2
  norm_num
  ring

/-- At attainable matched counts the finite-size factor is exactly the
sum of the four theta products. The winding center is integral, so
its translation in the lattice Gaussian preserves the sum. -/
theorem freeSectorThetaPartition_eq_factor (T : RGTorusShape) (ρ : OpenDensitySimplex)
    (counts : Fin 3 → ℕ)
    (hk : ∃ M : RGTorusPerfectEdgeMatching T, rgTorusPerfectMatchingOrientationCounts M = counts)
    (hρ : ∀ i, ρ.1 i = (counts i.rev : ℝ) / freeSectorVolume T) :
    (∑ i : TorusParityClass, freeSectorThetaProduct T ρ (freeSectorParityTwist i)) / 2 =
      freeSectorPartitionFactor T ρ := by
  obtain ⟨M, hM⟩ := hk
  obtain ⟨q, hq⟩ := freeSectorHomologyStatement.1 T M
  have hm : freeSectorCenter T ρ = realHex q := by
    rw [freeSectorHomologyStatement.2.2 T counts ρ hρ, ← hM, hq]
  rw [freeSectorThetaPartition_eq_shiftedGaussian, hm, ← zero_add (realHex q),
    freeSectorShiftedGaussianSum_add_int, freeSectorShiftedGaussianSum_zero, eta_eq_partition_eta]
  simp only [freeSectorPartitionFactor, freeSectorConformalShape, freeSectorScaleConformalShape,
    freeSectorGaussianSum, freeSectorGaussianTerm, Prod.fst_zero, Prod.snd_zero, zero_mul, add_zero]

/-- Statement — the proof of Lemma 5.41 [`lem:free-central-sector`]. The off-singular comparison and
the internal singular extension give the uniform Gaussian finite-size
comparison at density-matched attainable counts. The compact density
set and shape bound precede the threshold and the moving data. -/
theorem freeSectorPartitionAsymptoticStatement_of_offSingular
    (h : FreeSectorOffSingularThetaComparisonStatement) : FreeSectorPartitionAsymptoticStatement := by
  intro K hK H ε hε
  obtain ⟨N₁, hZ⟩ := freeSectorPartition_eq_half_sum_gridNorm H
  obtain ⟨N₂, hθ⟩ := freeSectorThetaComparisonStatement_of_offSingular h K hK H (ε / 2) (by positivity)
  refine ⟨max N₁ N₂, fun T hN hT counts hk ρ hρ hcounts => ?_⟩
  obtain ⟨ha, hb, hc⟩ := freeSectorWeights_triangle ρ
  have hsum := hZ T ((le_max_left ..).trans hN) hT (freeWeights ρ) rfl
    (Transfer.freeWeights_positive ρ 1) (Transfer.freeWeights_positive ρ 2) ha hb hc
  change freeSectorPartition ρ T = (∑ i : TorusParityClass,
    ‖∏ z ∈ freeSectorCharacterGrid T (freeSectorParityTwist i), freeSectorGridSymbol ρ z‖) / 2 at hsum
  rw [hsum, ← freeSectorThetaPartition_eq_factor T ρ counts hk hcounts, ← mul_div_assoc,
    Finset.mul_sum, ← sub_div, ← Finset.sum_sub_distrib, abs_div, abs_of_nonneg (by norm_num : 0 ≤ (2 : ℝ))]
  apply (div_le_iff₀ (by norm_num : 0 < (2 : ℝ))).2
  calc
    _ ≤ ∑ i : TorusParityClass,
        |freeSectorNormalizedGridProduct T ρ (freeSectorParityTwist i) -
          freeSectorThetaProduct T ρ (freeSectorParityTwist i)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i : TorusParityClass, ε / 2 :=
      Finset.sum_le_sum fun i _ => hθ T ((le_max_right ..).trans hN) hT ρ hρ (freeSectorParityTwist i)
    _ = ε * 2 := by simp [Fintype.card_prod]; ring

end

end TiltedIsing.Impl.RG

end
