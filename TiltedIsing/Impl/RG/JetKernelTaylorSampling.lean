-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.JetKernelLowDerivatives
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic

/-!
# Taylor interpolation on actual low functions

§5.4.1 [`sec:infrared-scales`].
These identities use actual derivatives of low functions. There is no
regularity or moment premise beyond membership in the low carrier.
Sampling is applied at the real interpolation point only.
-/

public section
open Classical MeasureTheory
open scoped BigOperators ContDiff
namespace TiltedIsing.Impl.RG

/-- Directional differentiation along an affine line, at every
interpolation parameter. -/
theorem JetLowFunction.hasDerivAt_affine {R : ℝ} {α : Fin 4}
    (φ : JetLowFunction R α) (x u : ℂ) (t : ℝ) :
    HasDerivAt (fun v : ℝ => φ.value (x + v • u))
      ((φ.directional u).value (x + t • u)) t := by
  have hf : HasDerivAt (fun v : ℝ => φ.value (x + t • u + v • u))
      ((φ.directional u).value (x + t • u)) (id t - t) := by
    simpa only [id_eq, sub_self] using φ.hasDerivAt_directional (x + t • u) u
  have hh := HasDerivAt.scomp (h := fun v : ℝ => v - t) t hf ((hasDerivAt_id t).sub_const t)
  convert hh using 1
  · funext v
    congr 1
    rw [sub_smul]
    abel
  · simp

/-- The first-order interpolation formula. It remains valid for atomic spectral measures. -/
theorem JetLowFunction.taylor_first {R : ℝ} {α : Fin 4}
    (φ : JetLowFunction R α) (x u : ℂ) :
    φ.value (x + u) - φ.value x =
      ∫ t in (0 : ℝ)..1, (φ.directional u).value (x + t • u) := by
  have hc : Continuous (fun t : ℝ => (φ.directional u).value (x + t • u)) :=
    (φ.directional u).contDiff.continuous.comp (by fun_prop)
  have hh := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t _ => φ.hasDerivAt_affine x u t) (hc.intervalIntegrable 0 1)
  simpa only [one_smul, zero_smul, add_zero] using hh.symm

/-- The quadratic second-order integral remainder, with the factor
(1-t) retained. Coordinate expansion gives 2/m! in the quadratic case. -/
theorem JetLowFunction.taylor_second {R : ℝ} {α : Fin 4}
    (φ : JetLowFunction R α) (x u : ℂ) :
    φ.value (x + u) - φ.value x - (φ.directional u).value x =
      ∫ t in (0 : ℝ)..1,
        (1 - t) • ((φ.directional u).directional u).value (x + t • u) := by
  let F := fun t : ℝ => φ.value (x + t • u)
  let G := fun t : ℝ => (φ.directional u).value (x + t • u)
  let H := fun t : ℝ => ((φ.directional u).directional u).value (x + t • u)
  have hd (t : ℝ) : HasDerivAt (fun t : ℝ => F t + (1 - t) • G t)
      ((1 - t) • H t) t := by
    have hf : HasDerivAt F (G t) t := φ.hasDerivAt_affine x u t
    have hg : HasDerivAt G (H t) t := (φ.directional u).hasDerivAt_affine x u t
    have hprod : HasDerivAt (fun v : ℝ => (1 - v) • G v)
        ((-1 : ℝ) • G t + (1 - t) • H t) t := by
      convert! (((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t)).smul hg) using 1
      <;> simp [add_comm]
    convert hf.add hprod using 1
    simp only [neg_smul, one_smul]
    abel
  have hc : Continuous (fun t : ℝ => (1 - t) • H t) :=
    (by fun_prop : Continuous (fun t : ℝ => 1 - t)).smul
      (((φ.directional u).directional u).contDiff.continuous.comp (by fun_prop))
  have hh := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hd t)
    (hc.intervalIntegrable 0 1)
  dsimp [F, G, H] at hh
  simpa [sub_add_eq_sub_sub] using hh.symm

/-- The interpolation derivative is sampled exactly at every real
Taylor point. Thus the cutoff enters the remainder, rather than
projecting a recursively carried kernel. -/
theorem JetLowFunction.taylor_sampling {R : ℝ} {α : Fin 4}
    (φ : JetLowFunction R α) (D : InfraredShellData) (h : ℕ)
    (hR : R ≤ 2 * infraredScale D h) (hchart : R ≤ Real.pi)
    (x u : ℂ) (t : ℝ) :
    HasSum (fun y : Fin 2 → ℤ =>
      shellInverseFourierInterpolation (renormalizedExternalCutoff D h)
        (((x + t • u).re, (x + t • u).im) - ((y 0 : ℝ), (y 1 : ℝ))) *
        (φ.directional u).value (⟨(y 0 : ℝ), (y 1 : ℝ)⟩ : ℂ))
      ((φ.directional u).value (x + t • u)) :=
  φ.sampling_directional D h hR hchart (x + t • u) u

end TiltedIsing.Impl.RG
