-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferenceLatticeUVWeightedUnfolding

/-! # Weighted shell mass on a period lattice -/

public section
namespace TiltedIsing.Impl.RG
open MeasureTheory
open scoped ENNReal

/-- The radial planar weight, minimized over the reflected period images. -/
@[expose] noncomputable def referenceLatticePeriodWeight
    (B : Matrix (Fin 2) (Fin 2) ℝ) (κ : ℝ) (x : ℝ × ℝ) : ℝ≥0∞ :=
  ⨅ n : ℤ × ℤ, ENNReal.ofReal
    ((1 + ‖-x + referenceLatticePeriodHom B n‖)^2 *
      Real.exp (2 * κ * Real.sqrt ‖-x + referenceLatticePeriodHom B n‖))

/-- The period weight is bounded by the weight of each image. -/
theorem referenceLatticePeriodWeight_le_image
    (B : Matrix (Fin 2) (Fin 2) ℝ) (κ : ℝ) (x : ℝ × ℝ) (n : ℤ × ℤ) :
    referenceLatticePeriodWeight B κ x ≤ ENNReal.ofReal
      ((1 + ‖-x + referenceLatticePeriodHom B n‖)^2 *
        Real.exp (2 * κ * Real.sqrt ‖-x + referenceLatticePeriodHom B n‖)) :=
  iInf_le _ n

/-- The image-minimized weight is invariant under lattice translations. -/
theorem referenceLatticePeriodWeight_add_period
    (B : Matrix (Fin 2) (Fin 2) ℝ) (κ : ℝ) (x : ℝ × ℝ) (m : ℤ × ℤ) :
    referenceLatticePeriodWeight B κ (x + referenceLatticePeriodHom B m) =
      referenceLatticePeriodWeight B κ x := by
  apply le_antisymm
  · apply le_iInf
    intro n
    have h := referenceLatticePeriodWeight_le_image B κ
      (x + referenceLatticePeriodHom B m) (n + m)
    have he : -(x + referenceLatticePeriodHom B m) +
        referenceLatticePeriodHom B (n + m) = -x + referenceLatticePeriodHom B n := by
      rw [map_add]; abel
    rw [he] at h
    exact h
  · apply le_iInf
    intro n
    have h := referenceLatticePeriodWeight_le_image B κ x (n - m)
    have he : -x + referenceLatticePeriodHom B (n - m) =
        -(x + referenceLatticePeriodHom B m) + referenceLatticePeriodHom B n := by
      rw [map_sub]; abel
    rw [he] at h
    exact h

/-- The image-minimized weight on the physical period quotient. -/
@[expose] noncomputable def referenceLatticeQuotientWeight
    (B : Matrix (Fin 2) (Fin 2) ℝ) (κ : ℝ) :
    (ℝ × ℝ) ⧸ referenceLatticePeriodSubgroup B → ℝ≥0∞ :=
  Quotient.lift (referenceLatticePeriodWeight B κ) (by
    intro x y hxy
    obtain ⟨m, hm⟩ := QuotientAddGroup.leftRel_apply.mp hxy
    change referenceLatticePeriodHom B m = -x + y at hm
    have hy : y = x + referenceLatticePeriodHom B m := by rw [hm]; abel
    rw [hy, referenceLatticePeriodWeight_add_period])

/-- The quotient weight evaluates at any representative. -/
theorem referenceLatticeQuotientWeight_mk
    (B : Matrix (Fin 2) (Fin 2) ℝ) (κ : ℝ) (x : ℝ × ℝ) :
    referenceLatticeQuotientWeight B κ (QuotientAddGroup.mk x) =
      referenceLatticePeriodWeight B κ x := rfl

/-- The period weight is measurable as a countable infimum. -/
theorem referenceLatticePeriodWeight_measurable
    (B : Matrix (Fin 2) (Fin 2) ℝ) (κ : ℝ) :
    Measurable (referenceLatticePeriodWeight B κ) := by
  unfold referenceLatticePeriodWeight
  apply Measurable.iInf
  intro n
  apply Measurable.ennreal_ofReal
  have hc : Continuous (fun x : ℝ × ℝ =>
      (1 + ‖-x + referenceLatticePeriodHom B n‖)^2 *
        Real.exp (2 * κ * Real.sqrt ‖-x + referenceLatticePeriodHom B n‖)) := by
    fun_prop
  exact hc.measurable

/-- Positive-scale weighted shell masses are bounded uniformly in the period lattice. -/
theorem referenceLatticeTorusShell_weighted_mass_bound (χ : ReferenceLatticeProfile) :
    ∃ κ C : ℝ, 0 < κ ∧ 0 < C ∧ ∀ B : Matrix (Fin 2) (Fin 2) ℝ,
      ∀ hB : B.det ≠ 0, ∀ h : ℤ, 0 ≤ h → ∀ ω : Bool,
      (∫⁻ x in ZSpan.fundamentalDomain (referenceLatticePeriodBasis B hB),
        referenceLatticePeriodWeight B κ x *
          ‖referenceLatticeTorusShellImageKernel χ B h ω x‖ₑ) ≤
        ENNReal.ofReal (C * (2 : ℝ)^(-h)) := by
  obtain ⟨κ, C, hκ, hC, hmass⟩ := referenceLatticePlanarShell_weighted_mass_bound χ
  refine ⟨κ, C, hκ, hC, ?_⟩
  intro B hB h hh ω
  let w : ℝ × ℝ → ℝ := fun x => (1 + ‖x‖)^2 * Real.exp (2 * κ * Real.sqrt ‖x‖)
  have hw : Continuous w := by dsimp [w]; fun_prop
  have hw0 (x : ℝ × ℝ) : 0 ≤ w x := by dsimp [w]; positivity
  have hunfold := referenceLatticeTorusShellImageKernel_weighted_lintegral_le χ B hB h ω
    (fun x => ENNReal.ofReal (w x)) hw.measurable.ennreal_ofReal
    (referenceLatticePeriodWeight B κ) (referenceLatticePeriodWeight_le_image B κ)
  refine hunfold.trans ?_
  obtain ⟨hi, hb⟩ := hmass h hh ω
  have heq : (∫⁻ x, ENNReal.ofReal (w x) *
      ‖shellInverseFourierInterpolation (referenceLatticeShellProfilePropagator χ h ω) x‖ₑ) =
      ENNReal.ofReal (∫ x, ‖shellInverseFourierInterpolation
        (referenceLatticeShellProfilePropagator χ h ω) x‖ * w x) := by
    rw [ofReal_integral_eq_lintegral_ofReal hi (Filter.Eventually.of_forall (fun x => by positivity))]
    apply lintegral_congr
    intro x
    rw [ENNReal.ofReal_mul (norm_nonneg _), mul_comm, ofReal_norm]
  rw [heq]
  exact ENNReal.ofReal_le_ofReal hb

end TiltedIsing.Impl.RG
