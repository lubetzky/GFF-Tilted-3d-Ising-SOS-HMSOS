-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.JetKernelLowSummationByParts
import Mathlib.Tactic

/-! # Summation by parts with the summable occurrence in either color

 The signed spectral
coordinate of the second field cancels the physical Fourier derivative
of the first field. The first function is the actual summable occurrence.
-/

public section
open Classical MeasureTheory
open scoped BigOperators ContDiff
namespace TiltedIsing.Impl.RG

/-- Summation by parts for arbitrary low-field labels, retaining the
actual summable first occurrence and every finite spectral measure. -/
theorem JetLowFunction.summationByParts_general
    {R : ℝ} {α β : Fin 4} (φ : JetLowFunction R α)
    (ψ : JetLowFunction R β) (hR : 0 < R) (hRπ : R < Real.pi)
    (hφ : Summable (fun x : ℤ × ℤ => ‖φ.latticeValue x‖)) (e : Fin 2)
    (hφe : Summable (fun x : ℤ × ℤ => ‖(φ.jet (JetMultiIndex.unit e)).latticeValue x‖)) :
    HasSum (fun x : ℤ × ℤ =>
      (φ.jet (JetMultiIndex.unit e)).latticeValue x * ψ.latticeValue x +
        φ.latticeValue x * (ψ.jet (JetMultiIndex.unit e)).latticeValue x) 0 := by
  let Q := jetSignedCoordinates β
  have hQ : Measurable Q := by
    unfold Q jetSignedCoordinates
    fun_prop
  have h1 := jetFirstFourier_measure_pairing
    (φ.jet (JetMultiIndex.unit e)).latticeValue hφe Q hQ
    ψ.spectralMeasure ψ.density ψ.density_integrable
  simp only [Q, ← ψ.latticeValue_eq_character_integral] at h1
  have h2 := jetFirstFourier_measure_pairing φ.latticeValue hφ Q hQ
    (ψ.jet (JetMultiIndex.unit e)).spectralMeasure
    (ψ.jet (JetMultiIndex.unit e)).density (ψ.jet (JetMultiIndex.unit e)).density_integrable
  simp only [Q, ← (ψ.jet (JetMultiIndex.unit e)).latticeValue_eq_character_integral] at h2
  simp only [ψ.jet_spectralMeasure, ψ.jet_density] at h2
  have hgi : Integrable (fun q : ℂ =>
      jetLegMultiplier β (JetMultiIndex.unit e) (q.re, q.im) * ψ.density q)
      ψ.spectralMeasure := by
    have hi : Integrable (ψ.jet (JetMultiIndex.unit e)).density ψ.spectralMeasure := by
      simpa only [ψ.jet_spectralMeasure] using (ψ.jet (JetMultiIndex.unit e)).density_integrable
    apply hi.congr
    filter_upwards with q
    exact ψ.jet_density (JetMultiIndex.unit e) q
  have hi1 := jetLatticeFourier_integrable_mul
    (φ.jet (JetMultiIndex.unit e)).latticeValue hφe (fun q => -Q q) hQ.neg
      ψ.spectralMeasure ψ.density ψ.density_integrable
  have hi2 := jetLatticeFourier_integrable_mul φ.latticeValue hφ (fun q => -Q q) hQ.neg
      ψ.spectralMeasure _ hgi
  have he :
      (∫ q, jetLatticeFourier (φ.jet (JetMultiIndex.unit e)).latticeValue (-Q q) *
        ψ.density q ∂ψ.spectralMeasure) +
      (∫ q, jetLatticeFourier φ.latticeValue (-Q q) *
        (jetLegMultiplier β (JetMultiIndex.unit e) (q.re, q.im) *
          ψ.density q) ∂ψ.spectralMeasure) = 0 := by
    rw [← integral_add hi1 hi2]
    apply integral_eq_zero_of_ae
    filter_upwards [ψ.support] with q hq
    have hc : ‖-Q q‖ ≤ Real.pi := by
      rw [norm_neg]
      exact (jetSignedCoordinates_norm_le β q).trans (hq.trans hRπ.le)
    rw [φ.jet_latticeFourier hR hRπ hφ (JetMultiIndex.unit e) (-Q q) hc]
    simp only [Q, ← jetDerivativePolynomial_signed β (JetMultiIndex.unit e), jetDerivativePolynomial_unit]
    fin_cases e <;> simp [jetMomentumCoordinate, Prod.fst_neg, Prod.snd_neg, Complex.ofReal_neg]
    all_goals ring
  have hh := h1.add h2
  rwa [he] at hh

end TiltedIsing.Impl.RG

/-!
## Verbatim internal statements

### `JetLowFunction.summationByParts_general`

```lean
theorem JetLowFunction.summationByParts_general
 {R: ℝ} {α β : Fin 4} (φ : JetLowFunction R α)
 (ψ : JetLowFunction R β) (hR: 0 < R) (hRπ : R < Real.pi)
 (hφ : Summable (fun x: ℤ × ℤ => ‖φ.latticeValue x‖)) (e: Fin 2)
 (hφe: Summable (fun x: ℤ × ℤ => ‖(φ.jet (JetMultiIndex.unit e)).latticeValue x‖)):
 HasSum (fun x: ℤ × ℤ =>
 (φ.jet (JetMultiIndex.unit e)).latticeValue x * ψ.latticeValue x +
 φ.latticeValue x * (ψ.jet (JetMultiIndex.unit e)).latticeValue x) 0
```

Quantifiers: every displayed binder, in its displayed order; section variables
used by the declaration have the types declared in the module above.
Hypotheses: each displayed named premise retains its literal type. Finiteness,
positivity, shell data, exact-chart and convergence premises are not implicit
source assumptions; source-facing choices discharge them where required.
Conclusion: the entire proposition or definition type after the final binder.
-/
