-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferenceLatticeUVFundamentalDomain
import TiltedIsing.Impl.RG.ReferenceLatticeShellPoisson
import Mathlib.Tactic

/-! # Continuity of periodized shell magnitudes -/

public section

namespace TiltedIsing.Impl.RG

/-- The finite Fourier representation makes each image shell continuous. -/
theorem referenceLatticeTorusShellImageKernel_continuous
    (χ : ReferenceLatticeProfile) (B : Matrix (Fin 2) (Fin 2) ℝ) (hB : B.det ≠ 0)
    (h : ℤ) (ω : Bool) : Continuous (referenceLatticeTorusShellImageKernel χ B h ω) := by
  let N := h.toNat
  have hh : h ≤ (N : ℤ) := by dsimp [N]; omega
  have heq : referenceLatticeTorusShellImageKernel χ B h ω = fun x =>
      (∑ k ∈ (referenceLatticeRetainedModeSet_finite χ B hB N).toFinset,
        referenceLatticeShellPropagator χ (referenceLatticeModeMomentum B) h ω k *
          Complex.exp (-Complex.I * (momentumPairing (referenceLatticeModeMomentum B k) x : ℝ))) /
        (referenceLatticeVolume B : ℂ) := by
    funext x
    exact (referenceLattice_shell_finite_poisson_normalized χ B hB N h hh ω x).symm
  rw [heq]
  apply Continuous.div_const
  apply continuous_finsetSum
  intro k hk
  apply Continuous.const_mul
  apply Complex.continuous_exp.comp
  apply Continuous.const_mul
  apply Complex.continuous_ofReal.comp
  exact (continuous_const.mul continuous_fst).add (continuous_const.mul continuous_snd)

/-- Shell magnitudes are continuous on the physical period quotient. -/
theorem referenceLatticeTorusShellMagnitude_continuous
    (χ : ReferenceLatticeProfile) (B : Matrix (Fin 2) (Fin 2) ℝ) (hB : B.det ≠ 0)
    (h : ℤ) (ω : Bool) : Continuous (referenceLatticeTorusShellMagnitude χ B h ω) := by
  apply (QuotientAddGroup.isQuotientMap_mk (referenceLatticePeriodSubgroup B)).continuous_iff.mpr
  simpa only [Function.comp_def, referenceLatticeTorusShellMagnitude_mk] using
    (referenceLatticeTorusShellImageKernel_continuous χ B hB h ω).norm

/-- Finite shell-band magnitudes are continuous on the physical period quotient. -/
theorem referenceLatticeTorusShellBandMagnitude_continuous
    (χ : ReferenceLatticeProfile) (B : Matrix (Fin 2) (Fin 2) ℝ) (hB : B.det ≠ 0)
    (s : Finset ℤ) (ω : Bool) : Continuous (referenceLatticeTorusShellBandMagnitude χ B s ω) := by
  apply (QuotientAddGroup.isQuotientMap_mk (referenceLatticePeriodSubgroup B)).continuous_iff.mpr
  simp only [Function.comp_def, referenceLatticeTorusShellBandMagnitude_mk]
  exact (continuous_finsetSum _ (fun h _ =>
    referenceLatticeTorusShellImageKernel_continuous χ B hB h ω)).norm

/-- A shell magnitude integrates over the quotient as over the period cell. -/
theorem referenceLatticeTorusShellMagnitude_integral
    (χ : ReferenceLatticeProfile) (B : Matrix (Fin 2) (Fin 2) ℝ) (hB : B.det ≠ 0)
    (h : ℤ) (ω : Bool) :
    ∫ x, referenceLatticeTorusShellMagnitude χ B h ω x ∂referenceLatticePeriodQuotientMeasure B hB =
      ∫ x in ZSpan.fundamentalDomain (referenceLatticePeriodBasis B hB),
        ‖referenceLatticeTorusShellImageKernel χ B h ω x‖ := by
  have hm : Measurable (referenceLatticeTorusShellMagnitude χ B h ω) := by
    apply QuotientAddGroup.measurable_from_quotient.mpr
    simpa only [Function.comp_def, referenceLatticeTorusShellMagnitude_mk] using
      (referenceLatticeTorusShellImageKernel_continuous χ B hB h ω).norm.measurable
  rw [referenceLatticePeriodQuotientMeasure_integral B hB _ hm.aestronglyMeasurable]
  rfl

/-- The same quotient integration formula applies to finite shell bands. -/
theorem referenceLatticeTorusShellBandMagnitude_integral
    (χ : ReferenceLatticeProfile) (B : Matrix (Fin 2) (Fin 2) ℝ) (hB : B.det ≠ 0)
    (s : Finset ℤ) (ω : Bool) :
    ∫ x, referenceLatticeTorusShellBandMagnitude χ B s ω x ∂referenceLatticePeriodQuotientMeasure B hB =
      ∫ x in ZSpan.fundamentalDomain (referenceLatticePeriodBasis B hB),
        ‖∑ h ∈ s, referenceLatticeTorusShellImageKernel χ B h ω x‖ := by
  have hm : Measurable (referenceLatticeTorusShellBandMagnitude χ B s ω) := by
    apply QuotientAddGroup.measurable_from_quotient.mpr
    simp only [Function.comp_def, referenceLatticeTorusShellBandMagnitude_mk]
    exact (continuous_finsetSum _ (fun h _ =>
      referenceLatticeTorusShellImageKernel_continuous χ B hB h ω)).norm.measurable
  rw [referenceLatticePeriodQuotientMeasure_integral B hB _ hm.aestronglyMeasurable]
  rfl

end TiltedIsing.Impl.RG
