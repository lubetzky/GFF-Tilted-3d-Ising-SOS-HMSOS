-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferenceLatticeUVCellCoordinates
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Tactic

/-! # Shape chart change of variables for the local energy, -/

public section

open MeasureTheory Set

namespace TiltedIsing.Impl.RG

/-- The unit-area shape chart takes the side-`t` square integral to the
physical cell integral. Closing the square leaves the measure unchanged. -/
theorem referenceLatticeChiralChart_integral
    (S : Matrix (Fin 2) (Fin 2) ℝ) (hS : S.det ≠ 0)
    (hvol : referenceLatticeVolume S = 1)
    (t : ℝ) (ht : 0 < t) (hB : (t • S).det ≠ 0)
    (g : (ℝ × ℝ) → ℝ) :
    (∫ y in Icc 0 t ×ˢ Icc 0 t, g (referenceLatticeMatrixApply S y)) =
      ∫ x in ZSpan.fundamentalDomain (referenceLatticePeriodBasis (t • S) hB), g x := by
  let D := ZSpan.fundamentalDomain (referenceLatticePeriodBasis (t • S) hB)
  let U := Ico (0 : ℝ) t ×ˢ Ico 0 t
  let e := referenceLatticeMatrixContinuousLinearEquiv S hS
  have he (v : ℝ × ℝ) : referenceLatticeMatrixApply (t • S) v = e (t • v) := by
    change referenceLatticeMatrixApply (t • S) v = referenceLatticeMatrixApply S (t • v)
    rw [referenceLatticeMatrixApply_smul_matrix, referenceLatticeMatrixApply_smul]
  have hpre : e ⁻¹' D = U := by
    ext y
    change e y ∈ D ↔ y ∈ U
    rw [show D = referenceLatticeMatrixApply (t • S) ''
      (Ico (0 : ℝ) 1 ×ˢ Ico 0 1) from (referenceLattice_period_cell_image (t • S) hB).symm]
    constructor
    · rintro ⟨v, hv, hv'⟩
      rw [he] at hv'
      rw [← e.injective hv']
      exact ⟨⟨mul_nonneg ht.le hv.1.1, by
        simpa using mul_lt_mul_of_pos_left hv.1.2 ht⟩,
        ⟨mul_nonneg ht.le hv.2.1, by simpa using mul_lt_mul_of_pos_left hv.2.2 ht⟩⟩
    · intro hy
      refine ⟨t⁻¹ • y, ?_, ?_⟩
      · refine ⟨⟨mul_nonneg (inv_nonneg.mpr ht.le) hy.1.1, ?_⟩,
          ⟨mul_nonneg (inv_nonneg.mpr ht.le) hy.2.1, ?_⟩⟩
        · exact (inv_mul_lt_iff₀ ht).mpr (by simpa using hy.1.2)
        · exact (inv_mul_lt_iff₀ ht).mpr (by simpa using hy.2.2)
      · rw [he, smul_smul, mul_inv_cancel₀ ht.ne', one_smul]
  have hD : MeasurableSet D := ZSpan.fundamentalDomain_measurableSet _
  have hU : MeasurableSet U := measurableSet_Ico.prod measurableSet_Ico
  have habs : |S.det⁻¹| = 1 := by
    rw [abs_inv, show |S.det| = 1 from hvol, inv_one]
  let G := fun x => (g x : ℂ)
  have hc := referenceLatticeMatrixApply_integral S hS (D.indicator G)
  rw [habs, one_smul] at hc
  have hInd : (fun y => D.indicator G (e y)) = U.indicator (fun y => G (e y)) := by
    rw [← hpre]
    rfl
  change (∫ y, D.indicator G (e y)) = _ at hc
  rw [hInd, integral_indicator hD, integral_indicator hU] at hc
  have hclosed : (volume : Measure (ℝ × ℝ)).restrict (Icc 0 t ×ˢ Icc 0 t) =
      volume.restrict U := by
    change _ = volume.restrict (Ico (0 : ℝ) t ×ˢ Ico 0 t)
    rw [Measure.volume_eq_prod, ← Measure.prod_restrict, ← Measure.prod_restrict,
      Measure.restrict_congr_set (Ico_ae_eq_Icc (a := (0 : ℝ)) (b := t))]
  rw [hclosed]
  apply Complex.ofReal_injective
  change (↑(∫ y in U, g (e y)) : ℂ) = ↑(∫ x in D, g x)
  simpa only [G, integral_complex_ofReal] using hc

end TiltedIsing.Impl.RG
