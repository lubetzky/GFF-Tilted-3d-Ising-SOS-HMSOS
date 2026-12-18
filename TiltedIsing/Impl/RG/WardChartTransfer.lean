-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.WardInputs
public import TiltedIsing.Impl.RG.HeightMomentumConvention
import Mathlib.Tactic

/-!
# Native momentum versus height momentum for test functions

The native momentum of a height momentum `p` is `k = (p 0, -(p 1)) = packet8Refl p` (the reflection
`packet8ModeMomentum`, `HeightMomentumConvention.lean`). A real test function `ψ` of the
height momentum is the test function `ψ ∘ packet8ReflInv` of the native momentum, the integral over
the native plane is the integral over the height plane (the reflection preserves Lebesgue measure),
and the native ball `packet8NativeBall r` is the preimage of the height ball.
-/

@[expose] public section

open MeasureTheory Metric Set
open scoped ContDiff

namespace TiltedIsing.Impl.RG.Weak51

open TiltedIsing.Impl.Height

noncomputable section

local notation "Plane" => HeightTestPlane

/-- The native momentum `k = (p 0, -(p 1))` of a height momentum `p`. -/
def packet8Refl (p : Plane) : ℝ × ℝ := (p 0, -(p 1))

/-- The height momentum of a native momentum `k`, `p = (k.1, -k.2)`, as a continuous linear
equivalence. -/
def packet8ReflInvCLE : (ℝ × ℝ) ≃L[ℝ] Plane :=
  ((ContinuousLinearEquiv.prodCongr (ContinuousLinearEquiv.refl ℝ ℝ)
    (ContinuousLinearEquiv.neg ℝ)).trans (ContinuousLinearEquiv.finTwoArrow ℝ ℝ).symm).trans
    (EuclideanSpace.equiv (Fin 2) ℝ).symm

/-- The height momentum of a native momentum. -/
def packet8ReflInv (k : ℝ × ℝ) : Plane := packet8ReflInvCLE k

theorem packet8ReflInv_apply_zero (k : ℝ × ℝ) : packet8ReflInv k 0 = k.1 := by
  simp [packet8ReflInv, packet8ReflInvCLE]

theorem packet8ReflInv_apply_one (k : ℝ × ℝ) : packet8ReflInv k 1 = -k.2 := by
  simp [packet8ReflInv, packet8ReflInvCLE]

theorem packet8Refl_packet8ReflInv (k : ℝ × ℝ) : packet8Refl (packet8ReflInv k) = k := by
  simp [packet8Refl, packet8ReflInv_apply_zero, packet8ReflInv_apply_one]

theorem packet8ReflInv_packet8Refl (p : Plane) : packet8ReflInv (packet8Refl p) = p := by
  ext i
  fin_cases i
  · simp [packet8ReflInv_apply_zero, packet8Refl]
  · simp [packet8ReflInv_apply_one, packet8Refl]

theorem continuous_packet8ReflInv : Continuous packet8ReflInv := packet8ReflInvCLE.continuous

theorem contDiff_packet8ReflInv : ContDiff ℝ ∞ packet8ReflInv := packet8ReflInvCLE.contDiff

theorem continuous_packet8Refl : Continuous packet8Refl := by
  unfold packet8Refl
  fun_prop

theorem packet8ReflInv_eq_zero_iff (k : ℝ × ℝ) : packet8ReflInv k = 0 ↔ k = 0 := by
  constructor
  · intro h
    have := congrArg packet8Refl h
    rw [packet8Refl_packet8ReflInv] at this
    rw [this]
    simp [packet8Refl]
  · rintro rfl
    simp [packet8ReflInv]

/-- The ball of native momenta of radius `r`: the preimage of the height ball. -/
def packet8NativeBall (r : ℝ) : Set (ℝ × ℝ) := packet8ReflInv ⁻¹' ball (0 : Plane) r

/-- The reflection preserves Lebesgue measure: the integral over the native plane of a function of
`k` is the integral over the height plane of the function at `k = packet8Refl p`. -/
theorem integral_comp_packet8Refl (f : ℝ × ℝ → ℂ) :
    ∫ p : Plane, f (packet8Refl p) = ∫ k : ℝ × ℝ, f k := by
  let e : Plane ≃ᵐ ℝ × ℝ :=
    (packet8ModeMomentum.toHomeomorph.toMeasurableEquiv).trans
      ((MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).symm.trans MeasurableEquiv.finTwoArrow)
  have he : MeasurePreserving e volume volume :=
    (volume_preserving_finTwoArrow ℝ).comp
      ((EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 2)).comp
        packet8ModeMomentum.measurePreserving)
  have hee : ∀ p, e p = packet8Refl p := by
    intro p
    obtain ⟨h0, h1⟩ := packet8ModeMomentum_coord p
    change ((packet8ModeMomentum p) 0, (packet8ModeMomentum p) 1) = _
    rw [h0, h1]; rfl
  have := he.integral_comp' (g := f)
  simpa only [hee] using this

end

end TiltedIsing.Impl.RG.Weak51

