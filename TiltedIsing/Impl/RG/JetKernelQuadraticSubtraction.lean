-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.JetKernelTaylorCoefficientPairing
public import TiltedIsing.Impl.RG.JetKernelDirectionalCoordinates
import Mathlib.Tactic

/-! # Summed ordered quadratic Taylor subtraction

§5.4.1 [`sec:infrared-scales`]. The input is the actual
finite-norm kernel, and all sums below retain its complete relative
coordinate. An arbitrary translated anchor is kept throughout.
-/

public section
open Classical MeasureTheory
namespace TiltedIsing.Impl.RG

variable [JetSamplingKernel]

/-- The statement after the ordered input coefficients have been summed.
Absolute convergence follows from the actual input norm. -/
theorem JetKernel.FiniteAt.quadratic_sampled_first_subtraction
    {p : Fin 2 → ℝ × ℝ} {K : JetKernel p} {κ ρ s R : ℝ}
    (hK : K.FiniteAt κ ρ s) (hκ : 0 ≤ κ) (hρ : 0 < ρ) (hs : 0 < s)
    {α : Fin 4} (φ : JetLowFunction R α) (a : Fin 2 → JetLeg)
    (D : InfraredShellData) (k : ℕ) (hd : JetSamplingKernel.Valid D k)
    (hR : R ≤ JetSamplingKernel.plateau D k) (hchart : R ≤ Real.pi) (x : ℂ) :
    (∑' z : ℤ × ℤ, K.value 2 a ![0, z] *
      ∑' y : ℤ × ℤ, jetTaylorSampling D k 1 z y *
        (φ.directional (⟨(z.1 : ℝ), (z.2 : ℝ)⟩ : ℂ)).value
          (x + (⟨(y.1 : ℝ), (y.2 : ℝ)⟩ : ℂ))) =
      (∑' z : ℤ × ℤ, K.value 2 a ![0, z] *
        φ.value (x + (⟨(z.1 : ℝ), (z.2 : ℝ)⟩ : ℂ))) -
        (∑' z : ℤ × ℤ, K.value 2 a ![0, z]) * φ.value x := by
  have hp : Summable (fun z : ℤ × ℤ => ‖K.value 2 a ![0, z]‖) := by
    convert (hK.pinned_summable hκ hρ hs 0 a).comp_injective
      jetQuadraticRelativeEquiv.symm.injective using 1
    rfl
  have hv : Summable (fun z : ℤ × ℤ => K.value 2 a ![0, z] *
      φ.value (x + (⟨(z.1 : ℝ), (z.2 : ℝ)⟩ : ℂ))) := by
    apply (hp.mul_right (∫ q, ‖φ.density q‖ ∂φ.spectralMeasure)).of_norm_bounded
    intro z
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (φ.norm_value_le _) (norm_nonneg _)
  simp_rw [φ.sampled_taylor_first_at D k hd hR hchart x, mul_sub]
  rw [hv.tsum_sub (hp.of_norm.mul_right _), tsum_mul_right]

/-- The quadratic case after the ordered input coefficients have been summed, with
the affine term retained exactly. The first moment needed for its
convergence is a consequence of the positive spatial exponent. -/
theorem JetKernel.FiniteAt.quadratic_sampled_second_subtraction
    {p : Fin 2 → ℝ × ℝ} {K : JetKernel p} {κ ρ s R : ℝ}
    (hK : K.FiniteAt κ ρ s) (hκ : 0 < κ) (hρ : 0 < ρ) (hs : 0 < s)
    {α : Fin 4} (φ : JetLowFunction R α) (a : Fin 2 → JetLeg)
    (D : InfraredShellData) (k : ℕ) (hd : JetSamplingKernel.Valid D k)
    (hR : R ≤ JetSamplingKernel.plateau D k) (hchart : R ≤ Real.pi) (x : ℂ) :
    (∑' z : ℤ × ℤ, K.value 2 a ![0, z] *
      ∑' y : ℤ × ℤ, jetTaylorSampling D k 2 z y *
        ((φ.directional (⟨(z.1 : ℝ), (z.2 : ℝ)⟩ : ℂ)).directional
          (⟨(z.1 : ℝ), (z.2 : ℝ)⟩ : ℂ)).value
            (x + (⟨(y.1 : ℝ), (y.2 : ℝ)⟩ : ℂ))) =
      (∑' z : ℤ × ℤ, K.value 2 a ![0, z] *
        φ.value (x + (⟨(z.1 : ℝ), (z.2 : ℝ)⟩ : ℂ))) -
        (∑' z : ℤ × ℤ, K.value 2 a ![0, z]) * φ.value x -
        ∑' z : ℤ × ℤ, K.value 2 a ![0, z] *
          (φ.directional (⟨(z.1 : ℝ), (z.2 : ℝ)⟩ : ℂ)).value x := by
  have hp : Summable (fun z : ℤ × ℤ => ‖K.value 2 a ![0, z]‖) := by
    convert (hK.pinned_summable hκ.le hρ hs 0 a).comp_injective
      jetQuadraticRelativeEquiv.symm.injective using 1
    rfl
  have hv : Summable (fun z : ℤ × ℤ => K.value 2 a ![0, z] *
      φ.value (x + (⟨(z.1 : ℝ), (z.2 : ℝ)⟩ : ℂ))) := by
    apply (hp.mul_right (∫ q, ‖φ.density q‖ ∂φ.spectralMeasure)).of_norm_bounded
    intro z
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (φ.norm_value_le _) (norm_nonneg _)
  have hc := hp.of_norm.mul_right (φ.value x)
  have h0 := (hK.quadratic_monomial_summable hκ hρ hs a
    (JetMultiIndex.unit 0)).of_norm.mul_right ((φ.directional 1).value x)
  have h1 := (hK.quadratic_monomial_summable hκ hρ hs a
    (JetMultiIndex.unit 1)).of_norm.mul_right ((φ.directional Complex.I).value x)
  have hdirection : Summable (fun z : ℤ × ℤ => K.value 2 a ![0, z] *
      (φ.directional (⟨(z.1 : ℝ), (z.2 : ℝ)⟩ : ℂ)).value x) := by
    apply (h0.add h1).congr
    intro z
    rw [φ.directional_coordinate_value x (⟨(z.1 : ℝ), (z.2 : ℝ)⟩ : ℂ)]
    simp only [jetTaylorMonomial, JetMultiIndex.unit, Fin.prod_univ_two,
      jetMomentumCoordinate, rgIntegerDisplacement]
    norm_num
    ring
  simp_rw [φ.sampled_taylor_second_at D k hd hR hchart x, mul_sub]
  rw [(hv.sub hc).tsum_sub hdirection, hv.tsum_sub hc, tsum_mul_right]

end TiltedIsing.Impl.RG

/-!
## Verbatim internal statements

### `JetKernel.FiniteAt.quadratic_sampled_first_subtraction`

```lean
theorem JetKernel.FiniteAt.quadratic_sampled_first_subtraction
    {p : Fin 2 → ℝ × ℝ} {K : JetKernel p} {κ ρ s R : ℝ}
    (hK : K.FiniteAt κ ρ s) (hκ : 0 ≤ κ) (hρ : 0 < ρ) (hs : 0 < s)
    {α : Fin 4} (φ : JetLowFunction R α) (a : Fin 2 → JetLeg)
    (D : InfraredShellData) (k : ℕ) (hd : JetSamplingKernel.Valid D k)
    (hR : R ≤ JetSamplingKernel.plateau D k) (hchart : R ≤ Real.pi) (x : ℂ) :
    (∑' z : ℤ × ℤ, K.value 2 a ![0, z] *
      ∑' y : ℤ × ℤ, jetTaylorSampling D k 1 z y *
        (φ.directional (⟨(z.1 : ℝ), (z.2 : ℝ)⟩ : ℂ)).value
          (x + (⟨(y.1 : ℝ), (y.2 : ℝ)⟩ : ℂ))) =
      (∑' z : ℤ × ℤ, K.value 2 a ![0, z] *
        φ.value (x + (⟨(z.1 : ℝ), (z.2 : ℝ)⟩ : ℂ))) -
        (∑' z : ℤ × ℤ, K.value 2 a ![0, z]) * φ.value x
```

Quantifiers: all displayed binders, in their displayed order.
Kernel and convergence hypotheses: exactly the displayed `FiniteAt`, positivity,
or summability binders. Low fields: the displayed spectral carrier and its
sampling-plateau and chart conditions. The anchor and all positions are free
where displayed. Conclusion: the entire proposition after the final binder.
This internal ordered identity does not assert the full LowEquivalent formula
or a source-node theorem.

### `JetKernel.FiniteAt.quadratic_sampled_second_subtraction`

```lean
theorem JetKernel.FiniteAt.quadratic_sampled_second_subtraction
    {p : Fin 2 → ℝ × ℝ} {K : JetKernel p} {κ ρ s R : ℝ}
    (hK : K.FiniteAt κ ρ s) (hκ : 0 < κ) (hρ : 0 < ρ) (hs : 0 < s)
    {α : Fin 4} (φ : JetLowFunction R α) (a : Fin 2 → JetLeg)
    (D : InfraredShellData) (k : ℕ) (hd : JetSamplingKernel.Valid D k)
    (hR : R ≤ JetSamplingKernel.plateau D k) (hchart : R ≤ Real.pi) (x : ℂ) :
    (∑' z : ℤ × ℤ, K.value 2 a ![0, z] *
      ∑' y : ℤ × ℤ, jetTaylorSampling D k 2 z y *
        ((φ.directional (⟨(z.1 : ℝ), (z.2 : ℝ)⟩ : ℂ)).directional
          (⟨(z.1 : ℝ), (z.2 : ℝ)⟩ : ℂ)).value
            (x + (⟨(y.1 : ℝ), (y.2 : ℝ)⟩ : ℂ))) =
      (∑' z : ℤ × ℤ, K.value 2 a ![0, z] *
        φ.value (x + (⟨(z.1 : ℝ), (z.2 : ℝ)⟩ : ℂ))) -
        (∑' z : ℤ × ℤ, K.value 2 a ![0, z]) * φ.value x -
        ∑' z : ℤ × ℤ, K.value 2 a ![0, z] *
          (φ.directional (⟨(z.1 : ℝ), (z.2 : ℝ)⟩ : ℂ)).value x
```

Quantifiers: all displayed binders, in their displayed order.
Kernel and convergence hypotheses: exactly the displayed `FiniteAt`, positivity,
or summability binders. Low fields: the displayed spectral carrier and its
sampling-plateau and chart conditions. The anchor and all positions are free
where displayed. Conclusion: the entire proposition after the final binder.
This internal ordered identity does not assert the full LowEquivalent formula. -/
