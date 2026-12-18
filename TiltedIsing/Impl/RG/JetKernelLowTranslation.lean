-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.JetKernelLowDerivatives
import Mathlib.Tactic

/-! # Translations of actual low functions

The sampling identity and Taylor subtraction, §5.4.1 [`sec:infrared-scales`].
Real interpolation points and freely summed lattice anchors are retained.
Translation multiplies the spectral density by a unit phase and preserves
the spectral support and its absolute mass.
-/

public section
open Classical MeasureTheory
namespace TiltedIsing.Impl.RG

/-- Translating a low field preserves integrability of its spectral
density without a loss in its absolute mass. -/
theorem JetLowFunction.translate_density_integrable {R : ℝ} {α : Fin 4}
    (φ : JetLowFunction R α) (x : ℂ) :
    Integrable (fun q => Complex.exp (Complex.I *
      ((jetLabelSign α * inner ℝ q x : ℝ) : ℂ)) * φ.density q) φ.spectralMeasure := by
  apply φ.density_integrable.norm.mono'
  · exact (by fun_prop : Continuous (fun q : ℂ => Complex.exp (Complex.I *
        ((jetLabelSign α * inner ℝ q x : ℝ) : ℂ)))).aestronglyMeasurable.mul
      φ.density_integrable.aestronglyMeasurable
  · filter_upwards with q
    simp [Complex.norm_exp]

/-- The same low carrier translated by an arbitrary real-plane vector. -/
@[expose] noncomputable def JetLowFunction.translate {R : ℝ} {α : Fin 4}
    (φ : JetLowFunction R α) (x : ℂ) : JetLowFunction R α where
  spectralMeasure := φ.spectralMeasure
  finite := φ.finite
  density q := Complex.exp (Complex.I *
    ((jetLabelSign α * inner ℝ q x : ℝ) : ℂ)) * φ.density q
  density_integrable := φ.translate_density_integrable x
  support := φ.support

/-- The translated carrier represents the actual translated field. -/
theorem JetLowFunction.translate_value {R : ℝ} {α : Fin 4}
    (φ : JetLowFunction R α) (x y : ℂ) :
    (φ.translate x).value y = φ.value (x + y) := by
  rw [JetLowFunction.value_eq_integral_phase, JetLowFunction.value_eq_integral_phase]
  apply integral_congr_ae
  filter_upwards with q
  simp only [translate, inner_add_right, mul_add, Complex.ofReal_add,
    mul_add, Complex.exp_add]
  ring

/-- Directional differentiation commutes with translation, retaining
the identical spectral measure and derivative multiplier. -/
theorem JetLowFunction.translate_directional {R : ℝ} {α : Fin 4}
    (φ : JetLowFunction R α) (x u : ℂ) :
    (φ.translate x).directional u = (φ.directional u).translate x := by
  cases φ
  simp only [translate, directional]
  congr 1
  funext q
  ring

end TiltedIsing.Impl.RG

/-!
## Verbatim internal statements

### `JetLowFunction.translate_density_integrable`

```lean
theorem JetLowFunction.translate_density_integrable {R: ℝ} {α : Fin 4}
 (φ : JetLowFunction R α) (x: ℂ):
 Integrable (fun q => Complex.exp (Complex.I *
 ((jetLabelSign α * inner ℝ q x: ℝ): ℂ)) * φ.density q) φ.spectralMeasure
```

Quantifiers: every displayed binder, in its displayed order.
Low carrier: `φ` has the displayed support radius `R` and field label `α`.
Translation and differentiation: `x`, `y`, `u` are arbitrary real-plane vectors.
No additional regularity, density or convergence premise occurs.
Conclusion: the entire proposition after the final binder colon.

### `JetLowFunction.translate_value`

```lean
theorem JetLowFunction.translate_value {R: ℝ} {α : Fin 4}
 (φ : JetLowFunction R α) (x y: ℂ):
 (φ.translate x).value y = φ.value (x + y)
```

Quantifiers: every displayed binder, in its displayed order.
Low carrier: `φ` has the displayed support radius `R` and field label `α`.
Translation and differentiation: `x`, `y`, `u` are arbitrary real-plane vectors.
No additional regularity, density or convergence premise occurs.
Conclusion: the entire proposition after the final binder colon.

### `JetLowFunction.translate_directional`

```lean
theorem JetLowFunction.translate_directional {R: ℝ} {α : Fin 4}
 (φ : JetLowFunction R α) (x u: ℂ):
 (φ.translate x).directional u = (φ.directional u).translate x
```

Quantifiers: every displayed binder, in its displayed order.
Low carrier: `φ` has the displayed support radius `R` and field label `α`.
Translation and differentiation: `x`, `y`, `u` are arbitrary real-plane vectors.
No additional regularity, density or convergence premise occurs.
Conclusion: the entire proposition after the final binder colon.
-/
