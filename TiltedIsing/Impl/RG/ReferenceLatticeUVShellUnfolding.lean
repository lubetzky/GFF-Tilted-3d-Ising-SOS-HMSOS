-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferenceLatticeUVShellIntegrability
import TiltedIsing.Impl.RG.ReferenceLatticeShellProductTrace
import TiltedIsing.Impl.Reference.GMT17PureLocalDecayPow
import Mathlib.Tactic

/-! # Unfolding integration over the period lattice -/

public section

namespace TiltedIsing.Impl.RG

open MeasureTheory
open scoped ENNReal

/-- Integer period coordinates are unique for an invertible period matrix. -/
theorem referenceLatticePeriodHom_injective
    (B : Matrix (Fin 2) (Fin 2) ℝ) (hB : B.det ≠ 0) :
    Function.Injective (referenceLatticePeriodHom B) := by
  intro m n h
  have h' : ((m.1 : ℝ), (m.2 : ℝ)) = ((n.1 : ℝ), (n.2 : ℝ)) := by
    apply (referenceLatticeMatrixContinuousLinearEquiv B hB).injective
    change referenceLatticeMatrixApply B ((m.1 : ℝ), (m.2 : ℝ)) =
      referenceLatticeMatrixApply B ((n.1 : ℝ), (n.2 : ℝ)) at h
    simpa only [referenceLatticeMatrixContinuousLinearEquiv_apply] using h
  apply Prod.ext
  · have hh : (m.1 : ℝ) = (n.1 : ℝ) := congrArg Prod.fst h'
    exact_mod_cast hh
  · have hh : (m.2 : ℝ) = (n.2 : ℝ) := congrArg Prod.snd h'
    exact_mod_cast hh

/-- The integral on the plane unfolds into translates of one period cell. -/
theorem referenceLatticePeriod_integral_eq_tsum_cell
    (B : Matrix (Fin 2) (Fin 2) ℝ) (hB : B.det ≠ 0)
    (f : ℝ × ℝ → ℝ) (hf : Integrable f) :
    ∫ x, f x = ∑' n : ℤ × ℤ,
      ∫ x in ZSpan.fundamentalDomain (referenceLatticePeriodBasis B hB),
        f (referenceLatticePeriodHom B n + x) := by
  let e : (ℤ × ℤ) ≃ referenceLatticePeriodSubgroup B :=
    Equiv.ofBijective (fun n => ⟨referenceLatticePeriodHom B n, ⟨n, rfl⟩⟩)
      ⟨fun m n h => referenceLatticePeriodHom_injective B hB (congrArg Subtype.val h),
        fun x => by
          obtain ⟨n, hn⟩ := x.property
          exact ⟨n, Subtype.ext hn⟩⟩
  letI : Countable (referenceLatticePeriodSubgroup B) := e.surjective.countable
  rw [(referenceLatticePeriod_isAddFundamentalDomain B hB).integral_eq_tsum'' f hf]
  exact (e.tsum_eq _).symm

/-- The nonnegative integral unfolds without any integrability assumption. -/
theorem referenceLatticePeriod_lintegral_eq_tsum_cell
    (B : Matrix (Fin 2) (Fin 2) ℝ) (hB : B.det ≠ 0)
    (f : ℝ × ℝ → ℝ≥0∞) :
    ∫⁻ x, f x = ∑' n : ℤ × ℤ,
      ∫⁻ x in ZSpan.fundamentalDomain (referenceLatticePeriodBasis B hB),
        f (referenceLatticePeriodHom B n + x) := by
  let e : (ℤ × ℤ) ≃ referenceLatticePeriodSubgroup B :=
    Equiv.ofBijective (fun n => ⟨referenceLatticePeriodHom B n, ⟨n, rfl⟩⟩)
      ⟨fun m n h => referenceLatticePeriodHom_injective B hB (congrArg Subtype.val h),
        fun x => by
          obtain ⟨n, hn⟩ := x.property
          exact ⟨n, Subtype.ext hn⟩⟩
  letI : Countable (referenceLatticePeriodSubgroup B) := e.surjective.countable
  rw [(referenceLatticePeriod_isAddFundamentalDomain B hB).lintegral_eq_tsum'' f]
  exact (e.tsum_eq _).symm

/-- Tonelli unfolding for a reflected image sum. -/
theorem referenceLatticePeriod_lintegral_reflected_images
    (B : Matrix (Fin 2) (Fin 2) ℝ) (hB : B.det ≠ 0)
    (f : ℝ × ℝ → ℝ≥0∞) (hf : Measurable f) :
    (∫⁻ x in ZSpan.fundamentalDomain (referenceLatticePeriodBasis B hB),
      ∑' n : ℤ × ℤ, f (-x + referenceLatticePeriodHom B n)) = ∫⁻ x, f x := by
  rw [lintegral_tsum (f := fun (n : ℤ × ℤ) x => f (-x + referenceLatticePeriodHom B n)) (fun n => (hf.comp
    (continuous_neg.add continuous_const).measurable).aemeasurable)]
  have h := referenceLatticePeriod_lintegral_eq_tsum_cell B hB (fun x => f (-x))
  calc
    _ = ∑' n : ℤ × ℤ,
        ∫⁻ x in ZSpan.fundamentalDomain (referenceLatticePeriodBasis B hB),
          f (-(referenceLatticePeriodHom B n + x)) := by
      rw [← (Equiv.neg (ℤ × ℤ)).tsum_eq]
      apply tsum_congr
      intro n
      change (∫⁻ x in ZSpan.fundamentalDomain (referenceLatticePeriodBasis B hB),
        f (-x + referenceLatticePeriodHom B (-n))) = _
      simp only [map_neg, neg_add_rev]
    _ = ∫⁻ x, f (-x) := h.symm
    _ = ∫⁻ x, f x := (Measure.measurePreserving_neg (volume : Measure (ℝ × ℝ))).lintegral_comp hf

/-- The periodized shell mass on a cell is bounded by the planar shell mass. -/
theorem referenceLatticeTorusShellImageKernel_lintegral_le_planar
    (χ : ReferenceLatticeProfile) (B : Matrix (Fin 2) (Fin 2) ℝ) (hB : B.det ≠ 0)
    (h : ℤ) (ω : Bool) :
    (∫⁻ x in ZSpan.fundamentalDomain (referenceLatticePeriodBasis B hB),
      ‖referenceLatticeTorusShellImageKernel χ B h ω x‖ₑ) ≤
    ∫⁻ x, ‖shellInverseFourierInterpolation
      (referenceLatticeShellProfilePropagator χ h ω) x‖ₑ := by
  let F := shellInverseFourierInterpolation (referenceLatticeShellProfilePropagator χ h ω)
  have hm : Measurable (fun x => ‖F x‖ₑ) :=
    (TiltedIsing.Impl.Reference.continuous_shellInverseFourierInterpolation
      (referenceLatticeShellProfilePropagator_contDiff χ h ω).continuous
      (referenceLatticeShellProfilePropagator_hasCompactSupport χ h ω)).enorm.measurable
  calc
    _ ≤ ∫⁻ x in ZSpan.fundamentalDomain (referenceLatticePeriodBasis B hB),
        ∑' n : ℤ × ℤ, ‖F (-x + referenceLatticePeriodHom B n)‖ₑ := by
      apply lintegral_mono
      intro x
      change ‖∑' n : ℤ × ℤ, referenceDensityTorusImageSign n *
        F (-x + referenceLatticePeriodHom B n)‖ₑ ≤ _
      refine enorm_tsum_le_tsum_enorm.trans ?_
      apply ENNReal.tsum_le_tsum
      intro n
      have hs : ‖referenceDensityTorusImageSign n‖ = 1 := by
        by_cases hn : Even (n.1 + n.2) <;> simp [referenceDensityTorusImageSign, hn]
      simp [enorm_mul, ← ofReal_norm, hs]
    _ = _ := referenceLatticePeriod_lintegral_reflected_images B hB _ hm

end TiltedIsing.Impl.RG
