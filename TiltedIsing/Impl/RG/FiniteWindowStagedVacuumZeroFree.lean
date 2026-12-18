-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.FiniteWindowStagedVacuumLabelled
import all TiltedIsing.Impl.Reference.SelectedOrdinarySuccessor

/-! # Closed-disc vacuum nonvanishing from connected vacuum coefficients -/

public section

open MeasureTheory
open scoped BigOperators

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow

open TiltedIsing.Impl.Reference Packet7R1 GMT20Parameters TwoBlock
open TiltedIsing.Impl.Grassmann

private theorem stepLogCoefficient_smul {m : ℕ} (C : Fin m → ℂ) (X : Alg m)
    (n : ℕ) (z : ℂ) :
    stepLogCoefficient C (z • X) n = z ^ n • stepLogCoefficient C X n := by
  rw [stepLogCoefficient_eq_cumulant, stepLogCoefficient_eq_cumulant, map_smul]
  simp only [map_smul]
  simp_rw [← firstSourceCumulantMultilinear_gaussian]
  rw [MultilinearMap.map_smul_univ, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [smul_comm, map_smul]

/-- Absolute summability of the vacuum logarithm gives nonvanishing
of the vacuum polynomial throughout the closed unit disc. -/
theorem stagedVacuum_ne_zero_on_unitDisc_of_vacuumLog {m : ℕ}
    (C : Fin m → ℂ) {X : Alg m} (hX : scalarPart X = 0)
    (hEven : parityMap _ (splitAlg X) = splitAlg X)
    (hVacuum : Summable (fun n => ‖scalarPart (stepLogCoefficient C X n)‖))
    {z : ℂ} (hz : ‖z‖ ≤ 1) :
    scalarPart (partialWick C (expTrunc (z • X))) ≠ 0 := by
  have hVac (n : ℕ) : ‖scalarPart (stepLogCoefficient C (z • X) n)‖ ≤
      ‖scalarPart (stepLogCoefficient C X n)‖ := by
    rw [stepLogCoefficient_smul, map_smul, norm_smul, norm_pow]
    exact mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hz)
  have hLog : Summable (fun n => ‖scalarPart (stepLogCoefficient C (z • X) n)‖) :=
    hVacuum.of_nonneg_of_le (fun _ => norm_nonneg _) hVac
  exact (stepLog_coord_hasSum_of_vacuumLog C
    (by rw [map_smul, hX, smul_zero])
    (by simp only [map_smul, hEven]) hLog).1

end TiltedIsing.Impl.RG.Weak51.FiniteWindow
