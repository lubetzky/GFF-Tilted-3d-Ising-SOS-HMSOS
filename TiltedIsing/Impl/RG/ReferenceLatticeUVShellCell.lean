-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferenceLatticeUVComplexCell
public import TiltedIsing.Impl.RG.ReferenceLatticeUVShellFourierPair
import TiltedIsing.Impl.RG.ReferenceLatticeUVShellMeasurability
import Mathlib.Tactic

/-! # Integrability of complex shell pairs on a period cell -/

public section
namespace TiltedIsing.Impl.RG

open MeasureTheory

/-- The product of two physical image shells is integrable over one period cell. -/
theorem referenceLatticeTorusShellPair_cell_integrable
    (χ : ReferenceLatticeProfile) (B : Matrix (Fin 2) (Fin 2) ℝ)
    (hB : B.det ≠ 0) (h j : ℤ) (ω ν : Bool) :
    IntegrableOn (fun x : ℝ × ℝ =>
      referenceLatticeTorusShellPair χ B h j ω ν (QuotientAddGroup.mk x))
      (ZSpan.fundamentalDomain (referenceLatticePeriodBasis B hB)) := by
  have hc : Continuous (fun x : ℝ × ℝ =>
      referenceLatticeTorusShellPair χ B h j ω ν (QuotientAddGroup.mk x)) := by
    change Continuous (fun x : ℝ × ℝ => referenceLatticeTorusShellImageKernel χ B h ω x *
      referenceLatticeTorusShellImageKernel χ B j ν x)
    exact (referenceLatticeTorusShellImageKernel_continuous χ B hB h ω).mul
      (referenceLatticeTorusShellImageKernel_continuous χ B hB j ν)
  apply (hc.continuousOn.integrableOn_compact ?_).mono_set subset_closure
  exact (ZSpan.fundamentalDomain_isBounded (referenceLatticePeriodBasis B hB)).isCompact_closure

/-- Each product of two Fourier phases is integrable over the period cell. -/
theorem referenceLatticeTorusShellPair_phase_cell_integrable
    (B : Matrix (Fin 2) (Fin 2) ℝ) (hB : B.det ≠ 0) (k l : ℤ × ℤ) :
    IntegrableOn (fun x : ℝ × ℝ =>
      Complex.exp (-Complex.I * (momentumPairing (referenceLatticeModeMomentum B k) x : ℝ)) *
      Complex.exp (-Complex.I * (momentumPairing (referenceLatticeModeMomentum B l) x : ℝ)))
      (ZSpan.fundamentalDomain (referenceLatticePeriodBasis B hB)) := by
  have hc (m : ℤ × ℤ) : Continuous (fun x : ℝ × ℝ =>
      Complex.exp (-Complex.I * (momentumPairing (referenceLatticeModeMomentum B m) x : ℝ))) := by
    apply Complex.continuous_exp.comp
    apply Continuous.const_mul
    apply Complex.continuous_ofReal.comp
    exact (continuous_const.mul continuous_fst).add (continuous_const.mul continuous_snd)
  apply ((hc k).mul (hc l)).continuousOn.integrableOn_compact ?_ |>.mono_set subset_closure
  exact (ZSpan.fundamentalDomain_isBounded (referenceLatticePeriodBasis B hB)).isCompact_closure

/-- The shell-pair integral is a finite sum of integrals of Fourier terms. -/
theorem referenceLatticeTorusShellPair_cell_integral_eq_sum
    (χ : ReferenceLatticeProfile) (B : Matrix (Fin 2) (Fin 2) ℝ)
    (hB : B.det ≠ 0) (N : ℕ) (h j : ℤ) (hh : h ≤ N) (hj : j ≤ N)
    (ω ν : Bool) :
    (∫ x in ZSpan.fundamentalDomain (referenceLatticePeriodBasis B hB),
      referenceLatticeTorusShellPair χ B h j ω ν (QuotientAddGroup.mk x)) =
    ∑ k ∈ (referenceLatticeRetainedModeSet_finite χ B hB N).toFinset,
      ∑ l ∈ (referenceLatticeRetainedModeSet_finite χ B hB N).toFinset,
        ∫ x in ZSpan.fundamentalDomain (referenceLatticePeriodBasis B hB),
          (referenceLatticeShellPropagator χ (referenceLatticeModeMomentum B) h ω k *
            Complex.exp (-Complex.I * (momentumPairing (referenceLatticeModeMomentum B k) x : ℝ)) /
              (referenceLatticeVolume B : ℂ)) *
          (referenceLatticeShellPropagator χ (referenceLatticeModeMomentum B) j ν l *
            Complex.exp (-Complex.I * (momentumPairing (referenceLatticeModeMomentum B l) x : ℝ)) /
              (referenceLatticeVolume B : ℂ)) := by
  classical
  let S := (referenceLatticeRetainedModeSet_finite χ B hB N).toFinset
  let F := fun k l (x : ℝ × ℝ) =>
    (referenceLatticeShellPropagator χ (referenceLatticeModeMomentum B) h ω k *
      Complex.exp (-Complex.I * (momentumPairing (referenceLatticeModeMomentum B k) x : ℝ)) /
        (referenceLatticeVolume B : ℂ)) *
    (referenceLatticeShellPropagator χ (referenceLatticeModeMomentum B) j ν l *
      Complex.exp (-Complex.I * (momentumPairing (referenceLatticeModeMomentum B l) x : ℝ)) /
        (referenceLatticeVolume B : ℂ))
  have hi (k l : ℤ × ℤ) : IntegrableOn (F k l)
      (ZSpan.fundamentalDomain (referenceLatticePeriodBasis B hB)) := by
    have heq : F k l = fun x =>
        (referenceLatticeShellPropagator χ (referenceLatticeModeMomentum B) h ω k *
         referenceLatticeShellPropagator χ (referenceLatticeModeMomentum B) j ν l /
         (referenceLatticeVolume B : ℂ) ^ 2) *
        (Complex.exp (-Complex.I * (momentumPairing (referenceLatticeModeMomentum B k) x : ℝ)) *
         Complex.exp (-Complex.I * (momentumPairing (referenceLatticeModeMomentum B l) x : ℝ))) := by
      funext x
      dsimp [F]
      ring
    rw [heq]
    exact (referenceLatticeTorusShellPair_phase_cell_integrable B hB k l).const_mul _
  calc
    _ = ∫ x in ZSpan.fundamentalDomain (referenceLatticePeriodBasis B hB),
        ∑ k ∈ S, ∑ l ∈ S, F k l x := by
      apply integral_congr_ae
      filter_upwards with x
      rw [referenceLatticeTorusShellPair_eq_finite_fourier_product χ B hB N h j hh hj ω ν x]
      simp only [F, S, Finset.sum_div, Finset.sum_mul, Finset.mul_sum]
      exact Finset.sum_comm
    _ = ∑ k ∈ S, ∑ l ∈ S, ∫ x in
        ZSpan.fundamentalDomain (referenceLatticePeriodBasis B hB), F k l x := by
      rw [integral_finsetSum S (fun k _ => integrable_finsetSum S (fun l _ => hi k l))]
      apply Finset.sum_congr rfl
      intro k hk
      exact integral_finsetSum S (fun l _ => hi k l)

end TiltedIsing.Impl.RG
