-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.JetKernelQuarticReadoutAssembly
public import TiltedIsing.Impl.RG.JetKernelQuarticDiagonal
import Mathlib.Tactic

/-! # Ordered quartic subtraction without a reciprocal-momentum premise

The ordered diagonal retains its coefficient on every
label word. Exterior projection subsequently kills repeated labels and
identifies the entire diagonal with the actual local readout.
-/

public section
open Classical MeasureTheory
open scoped BigOperators
namespace TiltedIsing.Impl.RG

variable [JetSamplingKernel]

/-- The ordered quartic case subtracts the zero-momentum coefficient on every label
word before exterior projection; no extra carrier condition is needed. -/
theorem JetKernel.FiniteAt.quartic_sampled_subtraction_symbol
    {p : Fin 2 → ℝ × ℝ} {K : JetKernel p} {κ ρ s R : ℝ}
    (hK : K.FiniteAt κ ρ s) (hκ : 0 ≤ κ) (hρ : 0 < ρ) (hs : 0 < s)
    (α : Fin 4 → Fin 4) (φ : (i : Fin 4) → JetLowFunction R (α i))
    (D : InfraredShellData) (k : ℕ) (hd : JetSamplingKernel.Valid D k)
    (hR : R ≤ JetSamplingKernel.plateau D k) (hchart : R ≤ Real.pi)
    (x : ℂ) :
    (∑' z : RGAnchoredPositionTuple 3,
      K.value 4 (fun i => (α i, JetMultiIndex.zero)) z.val *
        jetQuarticSampledRemainder φ D k x z) =
      (∑' z : RGAnchoredPositionTuple 3,
        K.value 4 (fun i => (α i, JetMultiIndex.zero)) z.val *
          ∏ i, (φ i).value
            (x + (⟨((z.val i).1 : ℝ), ((z.val i).2 : ℝ)⟩ : ℂ))) -
        K.symbol 3 α 0 * ∏ i, (φ i).value x := by
  let a : Fin 4 → JetLeg := fun i => (α i, JetMultiIndex.zero)
  let M : ℝ := ∏ i, ∫ q, ‖(φ i).density q‖ ∂(φ i).spectralMeasure
  have hrow (z : RGAnchoredPositionTuple 3) :
      jetQuarticSampledRemainder φ D k x z =
        (∏ i, (φ i).value
          (x + (⟨((z.val i).1 : ℝ), ((z.val i).2 : ℝ)⟩ : ℂ))) -
          ∏ i, (φ i).value x := by
    have hh := jetLowQuartic_sampled_telescope α (fun i => (φ i).translate x)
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
  have hconst : Summable (fun z : RGAnchoredPositionTuple 3 =>
      K.value 4 a z.val * ∏ i, (φ i).value x) := hp.of_norm.mul_right _
  simp_rw [hrow, mul_sub]
  rw [hprod.tsum_sub hconst, tsum_mul_right]
  congr 2
  exact (K.symbol_at_zero 3 α).symm

end TiltedIsing.Impl.RG

/-!
## Verbatim internal statements

### `JetKernel.FiniteAt.quartic_sampled_subtraction_symbol`

```lean
theorem JetKernel.FiniteAt.quartic_sampled_subtraction_symbol
 {p: Fin 2 → ℝ × ℝ} {K: JetKernel p} {κ ρ s R: ℝ}
 (hK: K.FiniteAt κ ρ s) (hκ : 0 ≤ κ) (hρ : 0 < ρ) (hs: 0 < s)
 (α : Fin 4 → Fin 4) (φ : (i: Fin 4) → JetLowFunction R (α i))
 (D: InfraredShellData) (k: ℕ) (hd: JetSamplingKernel.Valid D k)
 (hR: R ≤ JetSamplingKernel.plateau D k) (hchart: R ≤ Real.pi)
 (x: ℂ):
 (∑' z: RGAnchoredPositionTuple 3,
 K.value 4 (fun i => (α i, JetMultiIndex.zero)) z.val *
 jetQuarticSampledRemainder φ D k x z) =
 (∑' z: RGAnchoredPositionTuple 3,
 K.value 4 (fun i => (α i, JetMultiIndex.zero)) z.val *
 ∏ i, (φ i).value
 (x + (⟨((z.val i).1 : ℝ), ((z.val i).2 : ℝ)⟩ : ℂ))) -
 K.symbol 3 α 0 * ∏ i, (φ i).value x
```

Quantifiers: every displayed binder, in its displayed order; section variables
used by the declaration have the types declared in the module above.
Hypotheses: each displayed named premise retains its literal type. Finiteness,
positivity, shell data, exact-chart and convergence premises are not implicit
source assumptions; source-facing choices discharge them where required.
Conclusion: the entire proposition or definition type after the final binder.
-/
