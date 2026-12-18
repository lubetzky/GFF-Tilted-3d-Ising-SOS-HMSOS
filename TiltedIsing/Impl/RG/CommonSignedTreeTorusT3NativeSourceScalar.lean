-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeTerminal
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Tactic

/-! # Exact ultraviolet, regular and terminal scalar decomposition -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Grassmann Transfer Weak51

/-- The relative scalar logarithm for one step of the stopped integral.
The ratio is based at zero source. -/
@[expose] noncomputable def physicalT3NativeSourceScalarIncrement
    (old₀ old₁ new₀ new₁ : ℂ) : ℂ :=
  Complex.log ((new₁ / old₁) / (new₀ / old₀))

private theorem exp_scalarIncrement {a₀ a₁ b₀ b₁ : ℂ}
    (ha₀ : a₀ ≠ 0) (ha₁ : a₁ ≠ 0) (hb₀ : b₀ ≠ 0) (hb₁ : b₁ ≠ 0) :
    (a₁ / a₀) * Complex.exp (physicalT3NativeSourceScalarIncrement a₀ a₁ b₀ b₁) =
      b₁ / b₀ := by
  rw [physicalT3NativeSourceScalarIncrement, Complex.exp_log
    (div_ne_zero (div_ne_zero hb₁ ha₁) (div_ne_zero hb₀ ha₀))]
  field_simp

private theorem exp_regularScalarPrefix (a₀ a₁ : ℕ → ℂ) (J : ℕ)
    (h₀ : ∀ j ≤ J, a₀ j ≠ 0) (h₁ : ∀ j ≤ J, a₁ j ≠ 0) :
    Complex.exp (Complex.log (a₁ 0 / a₀ 0) +
      ∑ j ∈ Finset.range J,
        physicalT3NativeSourceScalarIncrement (a₀ j) (a₁ j) (a₀ (j+1)) (a₁ (j+1))) =
      a₁ J / a₀ J := by
  induction J with
  | zero =>
    simp only [Finset.range_zero, Finset.sum_empty, add_zero]
    exact Complex.exp_log (div_ne_zero (h₁ 0 le_rfl) (h₀ 0 le_rfl))
  | succ J ih =>
    rw [Finset.sum_range_succ, ← add_assoc, Complex.exp_add,
      ih (fun j hj => h₀ j (Nat.le.step hj)) (fun j hj => h₁ j (Nat.le.step hj))]
    exact exp_scalarIncrement (h₀ J (Nat.le_succ J)) (h₁ J (Nat.le_succ J))
      (h₀ (J+1) le_rfl) (h₁ (J+1) le_rfl)

/-- The UV scalar, the regular shell increments and the last bounded-mode
increment exponentiate to the stopped augmentation ratio on the native
grid. Each logarithm is taken near its own zero-source ratio. The identity
only uses the scalar augmentations and holds also at singular twists. -/
theorem physicalT3_nativeStoppedAugmentation_eq_exp_sourceScalars
    {T : RGTorusShape} (G : CoefficientRgSampledPhysicalGrid T)
    (A : AdaptedInfraredCutoffData)
    (u : (j : ℕ) → KernelState (physicalKernelChart A false) j)
    (J : ℕ) (selected : Fin 2 → Fin G.modes) (UV₀ UV₁ : Algebra G.modes) :
    let a₀ j := grassmannScalarPart G.modes (physicalT3RegularMoment G A u UV₀ j)
    let a₁ j := grassmannScalarPart G.modes (physicalT3RegularMoment G A u UV₁ j)
    let b₀ := grassmannScalarPart 2 (physicalT3NativeStoppedPolynomial G A u J selected UV₀)
    let b₁ := grassmannScalarPart 2 (physicalT3NativeStoppedPolynomial G A u J selected UV₁)
    let U := Complex.log (a₁ 0 / a₀ 0)
    let W j := physicalT3NativeSourceScalarIncrement (a₀ j) (a₁ j) (a₀ (j+1)) (a₁ (j+1))
    let V := physicalT3NativeSourceScalarIncrement (a₀ J) (a₁ J) b₀ b₁
    (∀ j ≤ J, a₀ j ≠ 0) → (∀ j ≤ J, a₁ j ≠ 0) → b₀ ≠ 0 → b₁ ≠ 0 →
    b₁ = b₀ * Complex.exp (U + (∑ j ∈ Finset.range J, W j) + V) := by
  intro a₀ a₁ b₀ b₁ U W V h₀ h₁ hb₀ hb₁
  have hprefix : Complex.exp (U + ∑ j ∈ Finset.range J, W j) = a₁ J / a₀ J :=
    exp_regularScalarPrefix a₀ a₁ J h₀ h₁
  have hlast : (a₁ J / a₀ J) * Complex.exp V = b₁ / b₀ :=
    exp_scalarIncrement (h₀ J le_rfl) (h₁ J le_rfl) hb₀ hb₁
  rw [Complex.exp_add, hprefix, hlast, mul_div_cancel₀ _ hb₀]

end TiltedIsing.Impl.RG.Packet3
