-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.JetKernelTrimScalar
public import TiltedIsing.Impl.RG.JetKernelDegreeMultiplier
import Mathlib.Tactic

/-! # Degree scaling commutes with sampled trimming

Every summand retains its
field degree. The identities are signed identities before norms and
require no exchange of two infinite sums.
-/

public section
open Classical
open scoped BigOperators
namespace TiltedIsing.Impl.RG

variable [JetSamplingKernel]

/-- Quadratic Taylor coefficients retain their exact degree multiplier. -/
theorem JetKernel.quadraticTrimCoefficient_degreeMultiply
    {p : Fin 2 → ℝ × ℝ} (K : JetKernel p) (b : ℕ → ℂ)
    (D : InfraredShellData) (k : ℕ) (a : Fin 2 → JetLeg) (y : ℤ × ℤ) :
    (K.degreeMultiply b).quadraticTrimCoefficient D k a y =
      b 1 * K.quadraticTrimCoefficient D k a y := by
  unfold quadraticTrimCoefficient
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro c _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro m _
  split_ifs
  · simp only [JetKernel.degreeMultiply, show 2 / 2 = 1 by omega, mul_assoc, tsum_mul_left]
  · simp

/-- The quartic telescope retains its exact degree multiplier. -/
theorem JetKernel.quarticTrimCoefficient_degreeMultiply
    {p : Fin 2 → ℝ × ℝ} (K : JetKernel p) (b : ℕ → ℂ)
    (D : InfraredShellData) (k : ℕ) (a : Fin 4 → JetLeg) (x : Fin 4 → ℤ × ℤ) :
    (K.degreeMultiply b).quarticTrimCoefficient D k a x =
      b 2 * K.quarticTrimCoefficient D k a x := by
  unfold quarticTrimCoefficient
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro e _
  split_ifs
  · have he (z : RGAnchoredPositionTuple 3) :
        (if jetQuarticTelescopeSupport j x z then
          (K.degreeMultiply b).value 4 (fun i => ((a i).1, JetMultiIndex.zero)) z.val *
            jetTaylorMonomial (z.val j.succ) (JetMultiIndex.unit e) *
            jetTaylorSampling D k 1 (z.val j.succ) (x j.succ) else 0) =
        b 2 * (if jetQuarticTelescopeSupport j x z then
          K.value 4 (fun i => ((a i).1, JetMultiIndex.zero)) z.val *
            jetTaylorMonomial (z.val j.succ) (JetMultiIndex.unit e) *
            jetTaylorSampling D k 1 (z.val j.succ) (x j.succ) else 0) := by
      split_ifs <;> simp only [JetKernel.degreeMultiply, show 4 / 2 = 2 by omega,
        mul_assoc, mul_zero]
    simp_rw [he]
    exact tsum_mul_left
  · simp

/-- Covariance restoration and exterior projection retain degree. -/
theorem JetKernel.ofRelative_degreeMultiply (p : Fin 2 → ℝ × ℝ)
    (f : (n : ℕ) → (Fin (n + 1) → JetLeg) → RGAnchoredPositionTuple n → ℂ)
    (b : ℕ → ℂ) :
    JetKernel.ofRelative p (fun n a x => b ((n + 1) / 2) * f n a x) =
      (JetKernel.ofRelative p f).degreeMultiply b := by
  apply JetKernel.ext_value
  funext n a x
  have he (c : Fin n → JetLeg) (y : Fin n → ℤ × ℤ) :
      jetRestoreRelative p (fun n a x => b ((n + 1) / 2) * f n a x) n c y =
        b (n / 2) * jetRestoreRelative p f n c y := by
    cases n with
    | zero => simp [jetRestoreRelative]
    | succ n => simp only [jetRestoreRelative]; split_ifs <;> ring
  change jetAntisymmetrize _ n a x = b (n / 2) * jetAntisymmetrize _ n a x
  simp only [jetAntisymmetrize, he, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro π _
  ring

/-- Every sampled remainder commutes exactly with arbitrary degree scaling. -/
theorem JetKernel.trim_degreeMultiply {p : Fin 2 → ℝ × ℝ}
    (K : JetKernel p) (b : ℕ → ℂ) (D : InfraredShellData) (k : ℕ) :
    (K.degreeMultiply b).trim D k = (K.trim D k).degreeMultiply b := by
  have he : (K.degreeMultiply b).trimRelativeCoefficients D k =
      fun n a x => b ((n + 1) / 2) * K.trimRelativeCoefficients D k n a x := by
    funext n a x
    rcases n with _ | _ | _ | _ | n <;> simp only [trimRelativeCoefficients]
    all_goals try simp only [mul_zero]
    all_goals split_ifs
    · exact quadraticTrimCoefficient_degreeMultiply K b D k a _
    · simp
    · exact quarticTrimCoefficient_degreeMultiply K b D k a _
    · simp
  unfold JetKernel.trim
  rw [he, JetKernel.ofRelative_degreeMultiply]
  apply JetKernel.ext_value
  funext n a x
  change (if jetIrrelevantWord a then b (n / 2) * K.value n a x else 0) + b (n / 2) * _ =
    b (n / 2) * ((if jetIrrelevantWord a then K.value n a x else 0) + _)
  split_ifs <;> ring

/-- Reference-normalized coefficients can be changed to any nonzero ratio. -/
theorem JetKernel.normalize_reference_degreeMultiply {p : Fin 2 → ℝ × ℝ}
    (K : JetKernel p) (a ζ : ℂ) (ha : a ≠ 0) :
    (K.normalize a).degreeMultiply (fun d => (a / ζ) ^ d) = K.normalize ζ := by
  apply JetKernel.ext_value
  funext n b x
  change (a / ζ) ^ (n / 2) * (a⁻¹ ^ (n / 2) * _) = _
  rw [← mul_assoc, ← mul_pow]
  have he : a / ζ * a⁻¹ = ζ⁻¹ := by field_simp
  rw [he]
  rfl

end TiltedIsing.Impl.RG

/-!
## Verbatim internal statements

These declarations are internal proof ingredients.
No source-node declaration is claimed in this module.

### `JetKernel.quadraticTrimCoefficient_degreeMultiply`

```lean
theorem JetKernel.quadraticTrimCoefficient_degreeMultiply
 {p: Fin 2 → ℝ × ℝ} (K: JetKernel p) (b: ℕ → ℂ)
 (D: InfraredShellData) (k: ℕ) (a: Fin 2 → JetLeg) (y: ℤ × ℤ):
 (K.degreeMultiply b).quadraticTrimCoefficient D k a y =
 b 1 * K.quadraticTrimCoefficient D k a y
```

Quantifiers: the displayed binders, and the module variables used by the statement, in order.
Carriers: the full finite kernel spaces and the seven source local coordinates, as displayed.
Hypotheses: precisely the displayed positivity, norm, reserve and small-activity conditions.
Conclusion: the complete type after the last binder colon, including displayed lets.

### `JetKernel.quarticTrimCoefficient_degreeMultiply`

```lean
theorem JetKernel.quarticTrimCoefficient_degreeMultiply
 {p: Fin 2 → ℝ × ℝ} (K: JetKernel p) (b: ℕ → ℂ)
 (D: InfraredShellData) (k: ℕ) (a: Fin 4 → JetLeg) (x: Fin 4 → ℤ × ℤ):
 (K.degreeMultiply b).quarticTrimCoefficient D k a x =
 b 2 * K.quarticTrimCoefficient D k a x
```

Quantifiers: the displayed binders, and the module variables used by the statement, in order.
Carriers: the full finite kernel spaces and the seven source local coordinates, as displayed.
Hypotheses: precisely the displayed positivity, norm, reserve and small-activity conditions.
Conclusion: the complete type after the last binder colon, including displayed lets.

### `JetKernel.ofRelative_degreeMultiply`

```lean
theorem JetKernel.ofRelative_degreeMultiply (p: Fin 2 → ℝ × ℝ)
 (f: (n: ℕ) → (Fin (n + 1) → JetLeg) → RGAnchoredPositionTuple n → ℂ)
 (b: ℕ → ℂ):
 JetKernel.ofRelative p (fun n a x => b ((n + 1) / 2) * f n a x) =
 (JetKernel.ofRelative p f).degreeMultiply b
```

Quantifiers: the displayed binders, and the module variables used by the statement, in order.
Carriers: the full finite kernel spaces and the seven source local coordinates, as displayed.
Hypotheses: precisely the displayed positivity, norm, reserve and small-activity conditions.
Conclusion: the complete type after the last binder colon, including displayed lets.

### `JetKernel.trim_degreeMultiply`

```lean
theorem JetKernel.trim_degreeMultiply {p: Fin 2 → ℝ × ℝ}
 (K: JetKernel p) (b: ℕ → ℂ) (D: InfraredShellData) (k: ℕ):
 (K.degreeMultiply b).trim D k = (K.trim D k).degreeMultiply b
```

Quantifiers: the displayed binders, and the module variables used by the statement, in order.
Carriers: the full finite kernel spaces and the seven source local coordinates, as displayed.
Hypotheses: precisely the displayed positivity, norm, reserve and small-activity conditions.
Conclusion: the complete type after the last binder colon, including displayed lets.

### `JetKernel.normalize_reference_degreeMultiply`

```lean
theorem JetKernel.normalize_reference_degreeMultiply {p: Fin 2 → ℝ × ℝ}
 (K: JetKernel p) (a ζ : ℂ) (ha: a ≠ 0):
 (K.normalize a).degreeMultiply (fun d => (a / ζ) ^ d) = K.normalize ζ
```

Quantifiers: the displayed binders, and the module variables used by the statement, in order.
Carriers: the full finite kernel spaces and the seven source local coordinates, as displayed.
Hypotheses: precisely the displayed positivity, norm, reserve and small-activity conditions.
Conclusion: the complete type after the last binder colon, including displayed lets.

-/
