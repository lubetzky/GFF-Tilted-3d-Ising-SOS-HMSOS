-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.JetKernelDegreeMultiplier

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic

open scoped Topology

/-! # The signed ratio birth in the outgoing field normalization -/

public section

namespace TiltedIsing.Impl.RG.Packet3

private theorem item4_inversePower_hasDerivAt {ζ : ℂ → ℂ} {dζ t : ℂ}
    (hζ : HasDerivAt ζ dζ t) (hne : ζ t ≠ 0) (m : ℕ) :
    HasDerivAt (fun y => (ζ y)⁻¹ ^ m)
      ((-(m : ℂ) * dζ / ζ t) * (ζ t)⁻¹ ^ m) t := by
  cases m with
  | zero => simpa using hasDerivAt_const t (1 : ℂ)
  | succ m =>
    convert (hζ.fun_inv hne).fun_pow (m + 1) using 1
    rw [Nat.add_sub_cancel, pow_succ]
    field_simp [hne]

/-- Convert the derivative of a fixed-degree group from old units to the
actual outgoing units. The multiplier is `-m * dζ / ζ` at degree `2m`.
See §5.4.1 [`sec:infrared-scales`]. -/
theorem item4_hasDerivAt_coefficient_of_unscaled
    (m : ℕ) {ζ A : ℂ → ℂ} {t dζ dA : ℂ}
    (hζ : HasDerivAt ζ dζ t) (hne : ζ t ≠ 0)
    (hA : HasDerivAt (fun y => ζ y ^ m * A y) dA t) :
    HasDerivAt A ((ζ t)⁻¹ ^ m * dA + (-(m : ℂ) * dζ / ζ t) * A t) t := by
  have hg := (item4_inversePower_hasDerivAt hζ hne m).mul hA
  have hNear : ∀ᶠ y in 𝓝 t, ζ y ≠ 0 :=
    hζ.continuousAt.eventually_ne hne
  have hEq : A =ᶠ[𝓝 t] (fun y => (ζ y)⁻¹ ^ m * (ζ y ^ m * A y)) := by
    filter_upwards [hNear] with y hy
    rw [← mul_assoc, ← mul_pow, inv_mul_cancel₀ hy, one_pow, one_mul]
  have hAt : (ζ t)⁻¹ ^ m * (ζ t ^ m * A t) = A t := hEq.eq_of_nhds.symm
  have hf : (-(m : ℂ) * dζ / ζ t) * (ζ t)⁻¹ ^ m * (ζ t ^ m * A t) =
      (-(m : ℂ) * dζ / ζ t) * A t := by rw [mul_assoc, hAt]
  change HasDerivAt (fun y => (ζ y)⁻¹ ^ m * (ζ y ^ m * A y))
    ((-(m : ℂ) * dζ / ζ t) * (ζ t)⁻¹ ^ m * (ζ t ^ m * A t) + (ζ t)⁻¹ ^ m * dA) t at hg
  rw [hf, add_comm] at hg
  exact hg.congr_of_eventuallyEq hEq

end TiltedIsing.Impl.RG.Packet3
