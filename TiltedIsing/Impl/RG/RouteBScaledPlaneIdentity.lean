-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.F54ReferenceRun
public import TiltedIsing.Impl.RG.RouteBSourceScale

/-! # The signed plane comparison at the rescaled source price -/

public section

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun

open Packet3

/-- Undoing the common positive source rescaling preserves the plane
multiplier, with the two external source slots restored. -/
theorem p180Item5Plane_routeBScale {K : KernelChart} (X : Item5PrescribedExpansion K)
    {ℓ : ℝ} (hℓ : 0 < ℓ) :
    p180Item5Plane (((ℓ : ℂ)^2)⁻¹) (X.routeBScale ℓ) = p180Item5Plane 1 X := by
  funext j i t k
  unfold p180Item5Plane
  congr 1
  funext z
  have hWord : List.ofFn (![(0, i), (-z, t)] : Fin 2 → CoefficientRgEdge) =
      [(0, i), (-z, t)] := by simp [List.ofFn_succ]
  simp only [p180Item5Kernel, p180Item5Pair, Matrix.cons_val_zero, Matrix.cons_val_one,
    hWord, one_mul, X.routeBScale_restore_pair hℓ]

/-- The signed plane identity transports to the expansion at the marked
budget's shared source scale. -/
theorem packet8F54PlaneIdentity_routeBScale_of_planeIdentity
    {D : AdaptedInfraredCutoffData} {g r : ℝ} {c : Fin 3 → Bool → ℂ}
    {K : KernelChart} {X : Item5PrescribedExpansion K} {ℓ : ℝ} (hℓ : 0 < ℓ)
    (h : Packet8F54PlaneIdentity D g r c 1 X) :
    Packet8F54PlaneIdentity D g r c (((ℓ : ℂ)^2)⁻¹) (X.routeBScale ℓ) := by
  intro j i t ψ J₁ J₂ hTest
  rw [p180Item5Plane_routeBScale X hℓ]
  exact h j i t ψ J₁ J₂ hTest

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun
