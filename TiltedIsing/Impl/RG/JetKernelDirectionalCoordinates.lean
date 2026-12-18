-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.JetKernelTaylorSampling
public import TiltedIsing.Impl.RG.JetKernelLowForm
import Mathlib.Tactic

/-! # Coordinate expansion of the actual directional Taylor jets

 Directional derivatives
are identified with the real Fréchet derivative of the low field, and
then expanded in the two coordinate directions. Mixed derivatives
commute on the spectral carrier itself.
-/

public section
open Classical
open scoped ContDiff
namespace TiltedIsing.Impl.RG

/-- The spectral directional derivative is evaluation of the actual
real Fréchet derivative of the low field. -/
theorem JetLowFunction.directional_value_eq_fderiv {R : ℝ} {α : Fin 4}
    (φ : JetLowFunction R α) (x u : ℂ) :
    (φ.directional u).value x = fderiv ℝ φ.value x u := by
  have hf : DifferentiableAt ℝ φ.value x :=
    φ.contDiff.differentiable (by simp) x
  have hg : HasDerivAt (fun t : ℝ => x + t • u) u 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const u).const_add x
  have hf' : HasFDerivAt φ.value (fderiv ℝ φ.value x) (x + (0 : ℝ) • u) := by
    simpa only [zero_smul, add_zero] using hf.hasFDerivAt
  have hh := hf'.comp_hasDerivAt 0 hg
  simpa only [zero_smul, add_zero] using
    (φ.hasDerivAt_directional x u).unique hh

/-- The first directional row is the sum of its two coordinate rows. -/
theorem JetLowFunction.directional_coordinate_value {R : ℝ} {α : Fin 4}
    (φ : JetLowFunction R α) (x u : ℂ) :
    (φ.directional u).value x =
      (u.re : ℂ) * (φ.directional 1).value x +
        (u.im : ℂ) * (φ.directional Complex.I).value x := by
  simp only [directional_value_eq_fderiv]
  have hu : u = u.re • (1 : ℂ) + u.im • Complex.I := by
    apply Complex.ext <;> simp
  conv_lhs => rw [hu]
  rw [map_add, map_smul, map_smul]
  rfl

/-- Coordinate derivatives commute as low functions, including their
measures, not merely as a pointwise smoothness assertion. -/
theorem JetLowFunction.directional_comm {R : ℝ} {α : Fin 4}
    (φ : JetLowFunction R α) (u v : ℂ) :
    (φ.directional u).directional v = (φ.directional v).directional u := by
  cases φ
  simp only [directional]
  congr 1
  funext q
  ring

/-- The second Taylor directional row has the coordinate coefficients
`z₀²`, `2 z₀ z₁`, `z₁²`, precisely `2 z^m / m!` for order two. -/
theorem JetLowFunction.directional_twice_coordinate_value {R : ℝ} {α : Fin 4}
    (φ : JetLowFunction R α) (x u : ℂ) :
    ((φ.directional u).directional u).value x =
      (u.re : ℂ) ^ 2 * ((φ.directional 1).directional 1).value x +
      2 * (u.re : ℂ) * (u.im : ℂ) *
        ((φ.directional 1).directional Complex.I).value x +
      (u.im : ℂ) ^ 2 *
        ((φ.directional Complex.I).directional Complex.I).value x := by
  rw [(φ.directional u).directional_coordinate_value x u,
    φ.directional_comm u 1, φ.directional_comm u Complex.I,
    (φ.directional 1).directional_coordinate_value x u,
    (φ.directional Complex.I).directional_coordinate_value x u,
    φ.directional_comm Complex.I 1]
  ring

end TiltedIsing.Impl.RG

/-!
## Verbatim internal statements

### `JetLowFunction.directional_value_eq_fderiv`

```lean
theorem JetLowFunction.directional_value_eq_fderiv {R: ℝ} {α : Fin 4}
 (φ : JetLowFunction R α) (x u: ℂ):
 (φ.directional u).value x = fderiv ℝ φ.value x u
```

Quantifiers: every displayed binder, in its displayed order.
Low carrier: `φ` is an actual spectral low function with radius `R` and label `α`.
Position and directions: `x,u,v` are arbitrary as displayed.
The conclusion derives the genuine derivatives from membership in that carrier; no derivative identity is a hypothesis.
Conclusion: the entire proposition after the final binder colon.

### `JetLowFunction.directional_coordinate_value`

```lean
theorem JetLowFunction.directional_coordinate_value {R: ℝ} {α : Fin 4}
 (φ : JetLowFunction R α) (x u: ℂ):
 (φ.directional u).value x =
 (u.re: ℂ) * (φ.directional 1).value x +
 (u.im: ℂ) * (φ.directional Complex.I).value x
```

Quantifiers: every displayed binder, in its displayed order.
Low carrier: `φ` is an actual spectral low function with radius `R` and label `α`.
Position and directions: `x,u,v` are arbitrary as displayed.
The conclusion derives the genuine derivatives from membership in that carrier; no derivative identity is a hypothesis.
Conclusion: the entire proposition after the final binder colon.

### `JetLowFunction.directional_comm`

```lean
theorem JetLowFunction.directional_comm {R: ℝ} {α : Fin 4}
 (φ : JetLowFunction R α) (u v: ℂ):
 (φ.directional u).directional v = (φ.directional v).directional u
```

Quantifiers: every displayed binder, in its displayed order.
Low carrier: `φ` is an actual spectral low function with radius `R` and label `α`.
Position and directions: `x,u,v` are arbitrary as displayed.
The conclusion derives the genuine derivatives from membership in that carrier; no derivative identity is a hypothesis.
Conclusion: the entire proposition after the final binder colon.

### `JetLowFunction.directional_twice_coordinate_value`

```lean
theorem JetLowFunction.directional_twice_coordinate_value {R: ℝ} {α : Fin 4}
 (φ : JetLowFunction R α) (x u: ℂ):
 ((φ.directional u).directional u).value x =
 (u.re: ℂ) ^ 2 * ((φ.directional 1).directional 1).value x +
 2 * (u.re: ℂ) * (u.im: ℂ) *
 ((φ.directional 1).directional Complex.I).value x +
 (u.im: ℂ) ^ 2 *
 ((φ.directional Complex.I).directional Complex.I).value x
```

Quantifiers: every displayed binder, in its displayed order.
Low carrier: `φ` is an actual spectral low function with radius `R` and label `α`.
Position and directions: `x,u,v` are arbitrary as displayed.
The conclusion derives the genuine derivatives from membership in that carrier; no derivative identity is a hypothesis.
Conclusion: the entire proposition after the final binder colon.
-/
