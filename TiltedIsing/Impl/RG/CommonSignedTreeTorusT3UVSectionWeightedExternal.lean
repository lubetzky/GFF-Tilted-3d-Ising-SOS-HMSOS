-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorUVLiftMass
import Mathlib.Tactic

/-! # Weighted mass of the actual external quotient profile

The external profile used by the physical torus lift is the twisted periodization of the plane
first integration kernel. This lemma transfers any available plane spatially weighted mass to the
actual quotient profile, with the same rate and constant.
-/

public section

namespace TiltedIsing.Impl.RG.Packet3.PhysicalT3Successor

open Lozenge Transfer

local notation "Γ[" T "]" => torusFirstStepModePeriodLattice T
local notation "Q[" T "]" => HexCoord ⧸ Γ[T]

/-- The actual external Fourier profile has no increase in spatially weighted mass under torus
periodization. The plane weighted summability hypothesis is the first integration external-kernel
bound at the requested rate. -/
theorem uvActualExternalQuotient_weightedMass_le_of_planeMass {T : RGTorusShape}
    (D : TorusFirstStepCutoff) (y : Fin 3 → ℂ) {ρ : ℝ} (hρ : 0 ≤ ρ)
    (hf : Summable (fun x : ℤ × ℤ => firstIntegrationSpatialWeight ρ x *
      ‖firstIntegrationExternalKernel D.cutoff.weights D.profile.toFun
        (2 * D.cutoff.d.1) 0 x‖)) :
    firstStepTorusWeightedNorm Γ[T] ρ
        (torusFirstStepActualExternalQuotientValue (T := T) D y 0) ≤
      firstStepPlanarWeightedNorm ρ
        (firstIntegrationExternalKernel D.cutoff.weights D.profile.toFun
          (2 * D.cutoff.d.1) 0) := by
  let τ := (torusFirstStepOrientationCharacter y)⁻¹
  have hτ (γ : Γ[T]) : ‖(τ.compAddMonoidHom Γ[T].subtype) γ‖ = 1 := by
    simp only [AddChar.compAddMonoidHom_apply, AddSubgroup.subtype_apply, τ,
      AddChar.inv_apply', norm_inv, torusFirstStepOrientationCharacter_norm, inv_one]
  have hperiod := torusFirstStep_twistedKernel_weightedNorms Γ[T]
    (τ.compAddMonoidHom Γ[T].subtype) hτ ρ hρ
    (firstIntegrationExternalKernel D.cutoff.weights D.profile.toFun
      (2 * D.cutoff.d.1) 0) hf
  unfold firstStepTorusWeightedNorm
  calc
    _ = ∑ q : Q[T], Real.exp (ρ * Real.sqrt (infraredTorusDistance Γ[T] q)) *
        ‖infraredTwistedPeriodization Γ[T] (τ.compAddMonoidHom Γ[T].subtype)
          (firstIntegrationExternalKernel D.cutoff.weights D.profile.toFun
            (2 * D.cutoff.d.1) 0) q‖ := by
      apply Finset.sum_congr rfl
      intro q hq
      rw [torusFirstStep_actualExternalQuotient_norm_eq]
    _ ≤ firstStepPlanarWeightedNorm ρ
        (firstIntegrationExternalKernel D.cutoff.weights D.profile.toFun
          (2 * D.cutoff.d.1) 0) := hperiod

end TiltedIsing.Impl.RG.Packet3.PhysicalT3Successor
