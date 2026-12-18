-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferenceLatticeUVShellMeasurability
import Mathlib.Tactic

/-! # Integrability of periodized shell magnitudes -/

public section

namespace TiltedIsing.Impl.RG

open MeasureTheory

/-- A continuous period-quotient function is integrable against the cell measure. -/
theorem referenceLatticePeriodQuotientMeasure_integrable_continuous
    (B : Matrix (Fin 2) (Fin 2) ℝ) (hB : B.det ≠ 0)
    (f : ((ℝ × ℝ) ⧸ referenceLatticePeriodSubgroup B) → ℝ)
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

/-- A shell magnitude has finite mass on the period quotient. -/
theorem referenceLatticeTorusShellMagnitude_integrable
    (χ : ReferenceLatticeProfile) (B : Matrix (Fin 2) (Fin 2) ℝ) (hB : B.det ≠ 0)
    (h : ℤ) (ω : Bool) :
    Integrable (referenceLatticeTorusShellMagnitude χ B h ω)
      (referenceLatticePeriodQuotientMeasure B hB) :=
  referenceLatticePeriodQuotientMeasure_integrable_continuous B hB _
    (referenceLatticeTorusShellMagnitude_continuous χ B hB h ω)

/-- A finite shell-band magnitude has finite mass on the period quotient. -/
theorem referenceLatticeTorusShellBandMagnitude_integrable
    (χ : ReferenceLatticeProfile) (B : Matrix (Fin 2) (Fin 2) ℝ) (hB : B.det ≠ 0)
    (s : Finset ℤ) (ω : Bool) :
    Integrable (referenceLatticeTorusShellBandMagnitude χ B s ω)
      (referenceLatticePeriodQuotientMeasure B hB) :=
  referenceLatticePeriodQuotientMeasure_integrable_continuous B hB _
    (referenceLatticeTorusShellBandMagnitude_continuous χ B hB s ω)

/-- The mass of a finite band is bounded by the sum of its shell masses. -/
theorem referenceLatticeTorusShellBandMagnitude_integral_le_sum
    (χ : ReferenceLatticeProfile) (B : Matrix (Fin 2) (Fin 2) ℝ) (hB : B.det ≠ 0)
    (s : Finset ℤ) (ω : Bool) :
    (∫ x, referenceLatticeTorusShellBandMagnitude χ B s ω x
      ∂referenceLatticePeriodQuotientMeasure B hB) ≤
      ∑ h ∈ s, ∫ x, referenceLatticeTorusShellMagnitude χ B h ω x
        ∂referenceLatticePeriodQuotientMeasure B hB := by
  have hi (h : ℤ) : Integrable (referenceLatticeTorusShellMagnitude χ B h ω)
      (referenceLatticePeriodQuotientMeasure B hB) :=
    referenceLatticeTorusShellMagnitude_integrable χ B hB h ω
  rw [← integral_finsetSum s (fun h _ => hi h)]
  apply integral_mono (referenceLatticeTorusShellBandMagnitude_integrable χ B hB s ω)
    (integrable_finset_sum s (fun h _ => hi h))
  intro x
  refine Quotient.inductionOn x ?_
  intro y
  simp only [referenceLatticeTorusShellBandMagnitude_mk, referenceLatticeTorusShellMagnitude_mk]
  exact norm_sum_le _ _

end TiltedIsing.Impl.RG
