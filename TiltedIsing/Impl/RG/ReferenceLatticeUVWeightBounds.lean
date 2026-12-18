-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferenceLatticeUVQuotientWeight
public import TiltedIsing.Impl.RG.ReferenceLatticeUVShellMeasurability

/-! # Elementary bounds for the period weight -/

public section
namespace TiltedIsing.Impl.RG
open MeasureTheory
open scoped ENNReal

/-- A nonnegative exponential rate makes the period weight at least one. -/
theorem referenceLatticePeriodWeight_one_le
    (B : Matrix (Fin 2) (Fin 2) ℝ) (κ : ℝ) (hκ : 0 ≤ κ) (x : ℝ × ℝ) :
    1 ≤ referenceLatticePeriodWeight B κ x := by
  unfold referenceLatticePeriodWeight
  apply le_iInf
  intro n
  rw [← ENNReal.ofReal_one]
  apply ENNReal.ofReal_le_ofReal
  have hnorm : 0 ≤ ‖-x + referenceLatticePeriodHom B n‖ := norm_nonneg _
  have hexp : 1 ≤ Real.exp (2 * κ * Real.sqrt ‖-x + referenceLatticePeriodHom B n‖) :=
    Real.one_le_exp (by positivity)
  nlinarith [sq_nonneg ‖-x + referenceLatticePeriodHom B n‖]

/-- The quotient weight is at least one when its rate is nonnegative. -/
theorem referenceLatticeQuotientWeight_one_le
    (B : Matrix (Fin 2) (Fin 2) ℝ) (κ : ℝ) (hκ : 0 ≤ κ)
    (x : (ℝ × ℝ) ⧸ referenceLatticePeriodSubgroup B) :
    1 ≤ referenceLatticeQuotientWeight B κ x := by
  induction x using Quotient.inductionOn with
  | h x => exact referenceLatticePeriodWeight_one_le B κ hκ x

/-- The period weight is finite, independently of lattice invertibility. -/
theorem referenceLatticePeriodWeight_lt_top
    (B : Matrix (Fin 2) (Fin 2) ℝ) (κ : ℝ) (x : ℝ × ℝ) :
    referenceLatticePeriodWeight B κ x < ⊤ := by
  exact (referenceLatticePeriodWeight_le_image B κ x 0).trans_lt ENNReal.ofReal_lt_top

/-- The descended weight is finite at every quotient point. -/
theorem referenceLatticeQuotientWeight_lt_top
    (B : Matrix (Fin 2) (Fin 2) ℝ) (κ : ℝ)
    (x : (ℝ × ℝ) ⧸ referenceLatticePeriodSubgroup B) :
    referenceLatticeQuotientWeight B κ x < ⊤ := by
  induction x using Quotient.inductionOn with
  | h x => exact referenceLatticePeriodWeight_lt_top B κ x

/-- The descended weight is measurable for the quotient measurable space. -/
theorem referenceLatticeQuotientWeight_measurable
    (B : Matrix (Fin 2) (Fin 2) ℝ) (κ : ℝ) :
    Measurable (referenceLatticeQuotientWeight B κ) := by
  rw [measurable_from_quotient]
  exact referenceLatticePeriodWeight_measurable B κ

/-- The weighted estimate also gives a lattice-uniform unweighted cell mass. -/
theorem referenceLatticeTorusShell_unweighted_mass_bound (χ : ReferenceLatticeProfile) :
    ∃ C : ℝ, 0 < C ∧ ∀ B : Matrix (Fin 2) (Fin 2) ℝ,
      ∀ hB : B.det ≠ 0, ∀ h : ℤ, 0 ≤ h → ∀ ω : Bool,
      (∫⁻ x in ZSpan.fundamentalDomain (referenceLatticePeriodBasis B hB),
        ‖referenceLatticeTorusShellImageKernel χ B h ω x‖ₑ) ≤
        ENNReal.ofReal (C * (2 : ℝ)^(-h)) := by
  obtain ⟨κ, C, hκ, hC, hmass⟩ := referenceLatticeTorusShell_weighted_mass_bound χ
  refine ⟨C, hC, ?_⟩
  intro B hB h hh ω
  refine (lintegral_mono fun x => ?_).trans (hmass B hB h hh ω)
  calc
    ‖referenceLatticeTorusShellImageKernel χ B h ω x‖ₑ =
        1 * ‖referenceLatticeTorusShellImageKernel χ B h ω x‖ₑ := by simp
    _ ≤ referenceLatticePeriodWeight B κ x *
        ‖referenceLatticeTorusShellImageKernel χ B h ω x‖ₑ :=
      mul_le_mul (referenceLatticePeriodWeight_one_le B κ hκ.le x) le_rfl (by positivity) (by positivity)

/-- Weighted shell mass on the physical period quotient. The constants do
not depend on the period matrix. -/
theorem referenceLatticeTorusShell_quotient_weighted_mass_bound
    (χ : ReferenceLatticeProfile) :
    ∃ κ C : ℝ, 0 < κ ∧ 0 < C ∧ ∀ B : Matrix (Fin 2) (Fin 2) ℝ,
      ∀ hB : B.det ≠ 0, ∀ h : ℤ, 0 ≤ h → ∀ ω : Bool,
      (∫⁻ x, referenceLatticeQuotientWeight B κ x *
        ENNReal.ofReal (referenceLatticeTorusShellMagnitude χ B h ω x)
          ∂referenceLatticePeriodQuotientMeasure B hB) ≤
        ENNReal.ofReal (C * (2 : ℝ)^(-h)) := by
  obtain ⟨κ, C, hκ, hC, hmass⟩ := referenceLatticeTorusShell_weighted_mass_bound χ
  refine ⟨κ, C, hκ, hC, ?_⟩
  intro B hB h hh ω
  have hmag : Measurable (referenceLatticeTorusShellMagnitude χ B h ω) := by
    apply QuotientAddGroup.measurable_from_quotient.mpr
    simpa only [Function.comp_def, referenceLatticeTorusShellMagnitude_mk] using
      (referenceLatticeTorusShellImageKernel_continuous χ B hB h ω).norm.measurable
  have hm : Measurable (fun x => referenceLatticeQuotientWeight B κ x *
      ENNReal.ofReal (referenceLatticeTorusShellMagnitude χ B h ω x)) :=
    (referenceLatticeQuotientWeight_measurable B κ).mul hmag.ennreal_ofReal
  unfold referenceLatticePeriodQuotientMeasure
  rw [lintegral_map hm (QuotientAddGroup.measurable_coe (S := referenceLatticePeriodSubgroup B))]
  simpa only [referenceLatticeQuotientWeight_mk, referenceLatticeTorusShellMagnitude_mk,
    ofReal_norm] using hmass B hB h hh ω

end TiltedIsing.Impl.RG
