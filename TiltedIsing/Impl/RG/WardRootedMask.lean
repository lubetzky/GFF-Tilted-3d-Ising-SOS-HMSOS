-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.WardRootedDecomposition
import all TiltedIsing.Impl.RG.WardRootedDecomposition
import all TiltedIsing.Impl.Reference.PositionTargetSupport
import all TiltedIsing.Impl.Reference.SelectedCenteredProjectedInput
import all TiltedIsing.Impl.Reference.SelectedCenteredConnected
import Mathlib.Tactic

public section

open scoped ENNReal

namespace TiltedIsing.Impl.RG.Weak51.WardMerger

open TiltedIsing.Impl.Reference TiltedIsing.Impl.Grassmann Packet7R1 GMT20Parameters TwoBlock

/-- A scalar-free insertion with the same native mask uses the same
rooted coefficient family and mass. -/
theorem rootedWardRepresented_congr_mask
    (D : AdaptedInfraredCutoffData) (L : ℝ) (hT : 0 < (packet7InitialRadius D/2)*L)
    (κ ρ : ℝ) (j : ℕ) (x y : Field D L) (a : ℝ≥0∞)
    (hx : RootedWardRepresented D L hT κ ρ j x a) (hy : scalarPart y = 0)
    (hEq : nativeReceivingLowModeProjection (packet7InitialRadius D) L j x =
      nativeReceivingLowModeProjection (packet7InitialRadius D) L j y) :
    RootedWardRepresented D L hT κ ρ j y a := by
  obtain ⟨_, I, U, hI, hRead, hMass⟩ := hx
  refine ⟨hy, I, U, hI, fun u => ?_, hMass⟩
  rw [← hEq]
  exact hRead u

/-- Projecting a represented insertion to the receiving mask yields an
even representative with the same coefficient family and mass. -/
theorem rootedWardRepresented_mask_even
    (D : AdaptedInfraredCutoffData) (L : ℝ) (hT : 0 < (packet7InitialRadius D/2)*L)
    (κ ρ : ℝ) (j : ℕ) (x : Field D L) (a : ℝ≥0∞)
    (hx : RootedWardRepresented D L hT κ ρ j x a) :
    let Q := nativeReceivingLowModeProjection (packet7InitialRadius D) L j
    RootedWardRepresented D L hT κ ρ j (Q x) a ∧ parityMap _ (Q x) = Q x := by
  intro Q
  have hS : scalarPart (Q x) = scalarPart x := by
    simpa only [Q, nativeReceivingLowModeProjection_eq] using
      (scalarPart_torus (fun i => if blockMode i ∈ lowShellModes (packet7InitialRadius D) L j
        then 1 else 0) x)
  refine ⟨rootedWardRepresented_congr_mask D L hT κ ρ j x (Q x) a hx
    (hS.trans hx.1) (receivingMask_idempotent _ _ _ x).symm, ?_⟩
  apply (basis _).ext_elem
  intro u
  rw [← Module.Basis.coord_apply, ← Module.Basis.coord_apply, coord_parityMap]
  by_cases hu : Even u.card
  · rw [hu.neg_one_pow, one_mul]
  · have h := rootedWardRepresented_repr_odd_zero D L hT κ ρ j x a hx u hu
    change (basis _).coord u (Q x) = 0 at h
    rw [h, mul_zero]

end TiltedIsing.Impl.RG.Weak51.WardMerger
