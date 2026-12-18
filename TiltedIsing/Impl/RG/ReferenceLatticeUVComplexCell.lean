-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferenceLatticeUVFundamentalDomain
import Mathlib.Tactic

/-! # Complex integration on the period cell -/

public section

namespace TiltedIsing.Impl.RG

open MeasureTheory

/-- A complex-valued quotient integral is the integral over the period cell. -/
theorem referenceLatticePeriodQuotientMeasure_complex_integral
    (B : Matrix (Fin 2) (Fin 2) ℝ) (hB : B.det ≠ 0)
    (f : ((ℝ × ℝ) ⧸ referenceLatticePeriodSubgroup B) → ℂ)
    (hf : AEStronglyMeasurable f (referenceLatticePeriodQuotientMeasure B hB)) :
    ∫ x, f x ∂referenceLatticePeriodQuotientMeasure B hB =
      ∫ x in ZSpan.fundamentalDomain (referenceLatticePeriodBasis B hB),
        f (QuotientAddGroup.mk x) := by
  apply integral_map
  · exact (QuotientAddGroup.measurable_coe
      (S := referenceLatticePeriodSubgroup B)).aemeasurable
  · exact hf

/-- Continuous complex-valued functions on the period quotient are integrable. -/
theorem referenceLatticePeriodQuotientMeasure_complex_integrable_continuous
    (B : Matrix (Fin 2) (Fin 2) ℝ) (hB : B.det ≠ 0)
    (f : ((ℝ × ℝ) ⧸ referenceLatticePeriodSubgroup B) → ℂ)
    (hf : Continuous f) : Integrable f (referenceLatticePeriodQuotientMeasure B hB) := by
  let D := ZSpan.fundamentalDomain (referenceLatticePeriodBasis B hB)
  have hc : Continuous (fun x : ℝ × ℝ => f (QuotientAddGroup.mk x)) :=
    hf.comp (QuotientAddGroup.continuous_mk)
  have hi : IntegrableOn (fun x : ℝ × ℝ => f (QuotientAddGroup.mk x)) D := by
    apply (hc.continuousOn.integrableOn_compact ?_).mono_set subset_closure
    exact (ZSpan.fundamentalDomain_isBounded (referenceLatticePeriodBasis B hB)).isCompact_closure
  have hm : Measurable f := by
    apply QuotientAddGroup.measurable_from_quotient.mpr
    exact hc.measurable
  apply (integrable_map_measure hm.aestronglyMeasurable
    (QuotientAddGroup.measurable_coe (S := referenceLatticePeriodSubgroup B)).aemeasurable).2
  exact hi

end TiltedIsing.Impl.RG
