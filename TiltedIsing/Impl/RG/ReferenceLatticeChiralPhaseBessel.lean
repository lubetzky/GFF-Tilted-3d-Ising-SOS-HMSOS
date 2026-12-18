-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferenceLatticeChiralCellBessel
import Mathlib.Tactic

/-! # Orthogonal half-shifted Fourier coefficients on the physical cell -/

public section

open MeasureTheory
open scoped BigOperators ComplexConjugate

namespace TiltedIsing.Impl.RG

/-- Bessel's inequality in the normalized antiperiodic Fourier basis.
The input is an arbitrary square-integrable field on the physical cell. -/
theorem referenceLatticeChiralPhase_cell_bessel {ι : Type*} [Fintype ι]
    (B : Matrix (Fin 2) (Fin 2) ℝ) (hB : B.det ≠ 0)
    (k : ι → ℤ × ℤ) (hk : Function.Injective k) (F : (ℝ × ℝ) → ℂ) :
    let μ := (volume : Measure (ℝ × ℝ)).restrict
      (ZSpan.fundamentalDomain (referenceLatticePeriodBasis B hB))
    Integrable F μ → Integrable (fun x => ‖F x‖ ^ 2) μ →
    referenceLatticeVolume B *
        (∑ i, ‖(∫ x, conj (referenceLatticeChiralPhase B (k i) x) * F x ∂μ) /
          (referenceLatticeVolume B : ℂ)‖ ^ 2) ≤ ∫ x, ‖F x‖ ^ 2 ∂μ := by
  classical
  intro μ hF hF₂
  let p := referenceLatticeChiralPhase B
  let U := fun x => conj (p 0 x) * F x
  let j := fun i => -k i
  have hj : Function.Injective j := neg_injective.comp hk
  have hp (x : ℝ × ℝ) : ‖p 0 x‖ = 1 := by
    simp [p, referenceLatticeChiralPhase, Complex.norm_exp, Complex.mul_re]
  have hpn (x : ℝ × ℝ) : ‖U x‖ = ‖F x‖ := by simp [U, hp]
  have hpc : Continuous (p 0) := by unfold p referenceLatticeChiralPhase momentumPairing; fun_prop
  have hU : Integrable U μ := hF.bdd_mul (c := 1) hpc.star.aestronglyMeasurable
    (Filter.Eventually.of_forall fun x => by simp [hp])
  have hU₂ : Integrable (fun x => ‖U x‖ ^ 2) μ := by simpa only [hpn] using hF₂
  let s := (Finset.univ : Finset ι).image j
  have h := referenceLatticeChiralFieldMoment_bessel B hB U s hU hU₂
  have hsum : (∑ q ∈ s, ‖referenceLatticeChiralFieldMoment B hB U q 0‖ ^ 2) =
      ∑ i, ‖referenceLatticeChiralFieldMoment B hB U (j i) 0‖ ^ 2 :=
    Finset.sum_image (fun _ _ _ _ hh => hj hh)
  rw [hsum] at h
  have hm (i : ι) : referenceLatticeChiralFieldMoment B hB U (j i) 0 =
      (∫ x, conj (p (k i) x) * F x ∂μ) / (referenceLatticeVolume B : ℂ) := by
    have he := referenceLatticeChiralFieldMoment_eq_difference B hB U 0 (k i)
    rw [zero_sub] at he
    rw [← he, referenceLatticeChiralFieldMoment]
    congr 1
    apply integral_congr_ae
    filter_upwards with x
    rw [← referenceLatticeChiralPhase_conj]
    change (p 0 x * conj (p (k i) x)) * (conj (p 0 x) * F x) = _
    calc
      _ = (conj (p 0 x) * p 0 x) * (conj (p (k i) x) * F x) := by ring
      _ = _ := by rw [Complex.conj_mul', hp]; simp
  simpa only [hm, hpn] using h

end TiltedIsing.Impl.RG
