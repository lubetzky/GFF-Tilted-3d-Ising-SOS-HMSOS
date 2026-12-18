-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.AllOrderReferencePeriodizationIntegral
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Tactic

/-! # Unfolding the period cells without a restriction on spectral support

The UV scales do not obey the small-support restriction in the
matching-scale periodization. The same half-open cells can be used,
with all lattice translates included.
-/

public section
open MeasureTheory Set
open scoped ENNReal
namespace TiltedIsing.Impl.RG

/-- The translates of the half-open central cell cover the entire lifted
plane, including the boundary of each cell exactly once. -/
theorem referenceUV_samplingCells_iUnion :
    (⋃ z : ℤ × ℤ, referenceSamplingCell z) = Set.univ := by
  apply Set.eq_univ_of_forall
  intro x
  let z₀ : ℤ := ⌈x 0 - 1 / 2⌉
  let z₁ : ℤ := ⌈x 1 - 1 / 2⌉
  refine Set.mem_iUnion.mpr ⟨(z₀, z₁), ?_⟩
  have hcell (y : ℝ) :
      y ∈ Set.Ioc ((⌈y - 1 / 2⌉ : ℤ) - (1 / 2 : ℝ))
        ((⌈y - 1 / 2⌉ : ℤ) + (1 / 2 : ℝ)) := by
    constructor
    · linarith [Int.ceil_lt_add_one (y - 1 / 2)]
    · linarith [Int.le_ceil (y - 1 / 2)]
  exact ⟨hcell (x 0), hcell (x 1)⟩

/-- Periodization followed by integration over the central half-open
cell equals the whole-plane integral. Absolute integrability pays
for the exchange of the image series and the integral. -/
theorem referenceUV_integral_tsum_periodization
    (g : (Fin 2 → ℝ) → ℂ) (hg : Integrable g) :
    (∫ x in referenceSamplingCell (0, 0),
      ∑' z : ℤ × ℤ, g (x + ![(z.1 : ℝ), (z.2 : ℝ)])) = ∫ x, g x := by
  let cell := referenceSamplingCell (0, 0)
  let shift := fun z : ℤ × ℤ => (![ (z.1 : ℝ), (z.2 : ℝ)] : Fin 2 → ℝ)
  have hint (z : ℤ × ℤ) :
      Integrable (fun x => g (x + shift z)) (volume.restrict cell) :=
    (hg.comp_add_right _).integrableOn
  have hlin (z : ℤ × ℤ) :
      (∫⁻ x in cell, ‖g (x + shift z)‖ₑ) =
        ∫⁻ x in referenceSamplingCell z, ‖g x‖ₑ := by
    have hn := referenceSamplingCell_integral_translate z (fun x => (‖g x‖ : ℂ))
    simp only [integral_complex_ofReal, Complex.ofReal_inj] at hn
    rw [← ofReal_integral_norm_eq_lintegral_enorm (hint z),
      ← ofReal_integral_norm_eq_lintegral_enorm hg.integrableOn]
    exact congrArg ENNReal.ofReal hn
  have hsum : (∑' z, ∫⁻ x in cell, ‖g (x + shift z)‖ₑ) ≠ ∞ := by
    simp_rw [hlin]
    rw [← lintegral_iUnion referenceSamplingCell_measurable referenceSamplingCell_disjoint,
      referenceUV_samplingCells_iUnion, Measure.restrict_univ]
    exact hg.hasFiniteIntegral.ne
  change (∫ x in cell, ∑' z, g (x + shift z)) = _
  calc
    _ = ∑' z, ∫ x in cell, g (x + shift z) :=
      integral_tsum (fun z => (hint z).aestronglyMeasurable) hsum
    _ = ∑' z, ∫ x in referenceSamplingCell z, g x :=
      tsum_congr (fun z => referenceSamplingCell_integral_translate z g)
    _ = _ := by
      rw [← integral_iUnion referenceSamplingCell_measurable referenceSamplingCell_disjoint
        hg.integrableOn, referenceUV_samplingCells_iUnion, Measure.restrict_univ]

end TiltedIsing.Impl.RG
