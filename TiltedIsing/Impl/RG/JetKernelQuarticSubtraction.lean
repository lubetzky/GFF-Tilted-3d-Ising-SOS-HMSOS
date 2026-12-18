-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.JetKernelTaylorCoefficientPairing
public import TiltedIsing.Impl.RG.JetKernelSymbolJets
import Mathlib.Tactic

/-! # The summed ordered quartic subtraction

§5.4.1 [`sec:infrared-scales`]. The removed term below is the actual
quartic local readout of the full input kernel. The statement retains
an arbitrary translated anchor and genuine spectral low fields.
-/

public section
open Classical MeasureTheory
open scoped BigOperators
namespace TiltedIsing.Impl.RG

variable [JetSamplingKernel]

/-- The three sampled first-order rows in the ordered quartic telescope.
The anchor is free; only the sampling coordinates are relative. -/
@[expose] noncomputable def jetQuarticSampledRemainder {R : ℝ} {α : Fin 4 → Fin 4}
    (φ : (i : Fin 4) → JetLowFunction R (α i))
    (D : InfraredShellData) (k : ℕ) (x : ℂ) (z : RGAnchoredPositionTuple 3) : ℂ :=
  (φ 0).value x *
      (∑' y : ℤ × ℤ, jetTaylorSampling D k 1 (z.val 1) y *
        ((φ 1).directional (⟨((z.val 1).1 : ℝ), ((z.val 1).2 : ℝ)⟩ : ℂ)).value
          (x + (⟨(y.1 : ℝ), (y.2 : ℝ)⟩ : ℂ))) *
      (φ 2).value (x + (⟨((z.val 2).1 : ℝ), ((z.val 2).2 : ℝ)⟩ : ℂ)) *
      (φ 3).value (x + (⟨((z.val 3).1 : ℝ), ((z.val 3).2 : ℝ)⟩ : ℂ)) +
    (φ 0).value x * (φ 1).value x *
      (∑' y : ℤ × ℤ, jetTaylorSampling D k 1 (z.val 2) y *
        ((φ 2).directional (⟨((z.val 2).1 : ℝ), ((z.val 2).2 : ℝ)⟩ : ℂ)).value
          (x + (⟨(y.1 : ℝ), (y.2 : ℝ)⟩ : ℂ))) *
      (φ 3).value (x + (⟨((z.val 3).1 : ℝ), ((z.val 3).2 : ℝ)⟩ : ℂ)) +
    (φ 0).value x * (φ 1).value x * (φ 2).value x *
      (∑' y : ℤ × ℤ, jetTaylorSampling D k 1 (z.val 3) y *
        ((φ 3).directional (⟨((z.val 3).1 : ℝ), ((z.val 3).2 : ℝ)⟩ : ℂ)).value
          (x + (⟨(y.1 : ℝ), (y.2 : ℝ)⟩ : ℂ)))

/-- Summing the actual ordered quartic-case rows removes precisely the quartic
readout times the diagonal field product. No independent Taylor moment,
coefficient envelope, or canonical-input decomposition is assumed. -/
theorem JetKernel.FiniteAt.quartic_sampled_subtraction
    {p : Fin 2 → ℝ × ℝ} {K : JetKernel p} {κ ρ s R : ℝ}
    (hK : K.FiniteAt κ ρ s) (hκ : 0 ≤ κ) (hρ : 0 < ρ) (hs : 0 < s)
    (φ : (i : Fin 4) → JetLowFunction R i)
    (D : InfraredShellData) (k : ℕ) (hd : JetSamplingKernel.Valid D k)
    (hR : R ≤ JetSamplingKernel.plateau D k) (hchart : R ≤ Real.pi) (x : ℂ) :
    (∑' z : RGAnchoredPositionTuple 3,
      K.value 4 (fun i => (i, JetMultiIndex.zero)) z.val *
        jetQuarticSampledRemainder φ D k x z) =
      (∑' z : RGAnchoredPositionTuple 3,
        K.value 4 (fun i => (i, JetMultiIndex.zero)) z.val *
          ∏ i, (φ i).value
            (x + (⟨((z.val i).1 : ℝ), ((z.val i).2 : ℝ)⟩ : ℂ))) -
        (K.localReadout s).quartic * ∏ i, (φ i).value x := by
  let a : Fin 4 → JetLeg := fun i => (i, JetMultiIndex.zero)
  let M : ℝ := ∏ i, ∫ q, ‖(φ i).density q‖ ∂(φ i).spectralMeasure
  have hrow (z : RGAnchoredPositionTuple 3) :
      jetQuarticSampledRemainder φ D k x z =
        (∏ i, (φ i).value
          (x + (⟨((z.val i).1 : ℝ), ((z.val i).2 : ℝ)⟩ : ℂ))) -
          ∏ i, (φ i).value x := by
    have hh := jetLowQuartic_sampled_telescope id (fun i => (φ i).translate x)
      D k hd hR hchart z.val z.property
    simpa only [JetLowFunction.translate_value, JetLowFunction.translate_directional,
      JetLowFunction.latticeValue, add_zero, jetQuarticSampledRemainder] using hh
  have hp := hK.pinned_summable hκ hρ hs 2 a
  have hprod : Summable (fun z : RGAnchoredPositionTuple 3 =>
      K.value 4 a z.val * ∏ i, (φ i).value
        (x + (⟨((z.val i).1 : ℝ), ((z.val i).2 : ℝ)⟩ : ℂ))) := by
    apply (hp.mul_right M).of_norm_bounded
    intro z
    rw [norm_mul, norm_prod]
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
    exact Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _)
      (fun i _ => (φ i).norm_value_le _)
  have hc : Summable (fun z : RGAnchoredPositionTuple 3 =>
      K.value 4 a z.val * ∏ i, (φ i).value x) := hp.of_norm.mul_right _
  simp_rw [hrow, mul_sub]
  rw [hprod.tsum_sub hc, tsum_mul_right]
  congr 2
  exact (K.symbol_at_zero 3 id).symm

end TiltedIsing.Impl.RG

/-!
## Verbatim internal statements

### `JetKernel.FiniteAt.quartic_sampled_subtraction`

```lean
theorem JetKernel.FiniteAt.quartic_sampled_subtraction
    {p : Fin 2 → ℝ × ℝ} {K : JetKernel p} {κ ρ s R : ℝ}
    (hK : K.FiniteAt κ ρ s) (hκ : 0 ≤ κ) (hρ : 0 < ρ) (hs : 0 < s)
    (φ : (i : Fin 4) → JetLowFunction R i)
    (D : InfraredShellData) (k : ℕ) (hd : JetSamplingKernel.Valid D k)
    (hR : R ≤ JetSamplingKernel.plateau D k) (hchart : R ≤ Real.pi) (x : ℂ) :
    (∑' z : RGAnchoredPositionTuple 3,
      K.value 4 (fun i => (i, JetMultiIndex.zero)) z.val *
        jetQuarticSampledRemainder φ D k x z) =
      (∑' z : RGAnchoredPositionTuple 3,
        K.value 4 (fun i => (i, JetMultiIndex.zero)) z.val *
          ∏ i, (φ i).value
            (x + (⟨((z.val i).1 : ℝ), ((z.val i).2 : ℝ)⟩ : ℂ))) -
        (K.localReadout s).quartic * ∏ i, (φ i).value x
```

Quantifiers: all displayed binders, in their displayed order.
Kernel and convergence hypotheses: exactly the displayed `FiniteAt`, positivity,
or summability binders. Low fields: the displayed spectral carrier and its
sampling-plateau and chart conditions. The anchor and all positions are free
where displayed. Conclusion: the entire proposition after the final binder.
This internal ordered identity does not assert the full LowEquivalent formula. -/
