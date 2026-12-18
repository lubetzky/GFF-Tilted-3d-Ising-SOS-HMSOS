-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.NativeUVInputC3LatticePhysicalRow
import Mathlib.Tactic

/-! # Field and translation factors for the canonical ordinary seed -/

public section

namespace TiltedIsing.Impl.Reference

open TiltedIsing.Impl.RG

/-- The physical initial momentum scale is the compact-width radius times
the square root of the oriented dispersion determinant. -/
theorem packet7C3SeedScale_eq (G : AdaptedInfraredCutoffData) :
    infraredScale G.shell 0 = (packet7InitialRadius G / 2) * (packet7C3Parameters G).sqrtDisc := by
  have hΔ : (packet7C3Parameters G).discriminant = (referenceLatticeOrientedMatrix G).det :=
    packet7C3_discriminant_eq G
  have hroot := Real.sqrt_ne_zero'.mpr (referenceLatticeOriented_det_pos G)
  simp only [GMT20Parameters.sqrtDisc, hΔ, packet7InitialRadius, infraredScale, pow_zero, div_one]
  field_simp

/-- In physical position units a pinned coefficient carries s² from
the translation integral and √σ / s per field. The width in the
unit-cutoff coordinates is s and the initial physical scale is σ = s √Δ. -/
@[expose] noncomputable def packet7C3SeedPhysicalFactor (G : AdaptedInfraredCutoffData) (f : ℕ) : ℝ :=
  let s := packet7InitialRadius G / 2
  s^2 * (Real.sqrt (infraredScale G.shell 0) / s)^f

/-- The zero-momentum four-leg factor restores the physical ordered
quartic coupling g = Δ u. -/
theorem packet7C3SeedPhysicalFactor_four (G : AdaptedInfraredCutoffData) :
    packet7C3SeedPhysicalFactor G 4 = (packet7C3Parameters G).discriminant := by
  let s := packet7InitialRadius G / 2
  have hs : 0 < s := packet7C3PositionScale_pos G
  have hσ : 0 < infraredScale G.shell 0 := div_pos G.shell.dStar.property (by positivity)
  have h₂ : (Real.sqrt (infraredScale G.shell 0) / s)^2 = infraredScale G.shell 0 / s^2 := by
    rw [div_pow, Real.sq_sqrt hσ.le]
  change s^2 * (Real.sqrt (infraredScale G.shell 0) / s)^4 = _
  rw [show (Real.sqrt (infraredScale G.shell 0) / s)^4 =
    ((Real.sqrt (infraredScale G.shell 0) / s)^2)^2 from pow_mul _ 2 2, h₂]
  have hScale : infraredScale G.shell 0 = s * (packet7C3Parameters G).sqrtDisc :=
    packet7C3SeedScale_eq G
  rw [hScale, ← (packet7C3Parameters G).sqrtDisc_sq]
  field_simp [hs.ne']

/-- The two-leg factor, before differentiating in momentum, is
s √Δ. The momentum transport in the kinetic jet supplies
one inverse width. -/
theorem packet7C3SeedPhysicalFactor_two (G : AdaptedInfraredCutoffData) :
    packet7C3SeedPhysicalFactor G 2 = (packet7InitialRadius G / 2) * (packet7C3Parameters G).sqrtDisc := by
  let s := packet7InitialRadius G / 2
  have hs : 0 < s := packet7C3PositionScale_pos G
  have hσ : 0 < infraredScale G.shell 0 := div_pos G.shell.dStar.property (by positivity)
  have h₂ : (Real.sqrt (infraredScale G.shell 0) / s)^2 = infraredScale G.shell 0 / s^2 := by
    rw [div_pow, Real.sq_sqrt hσ.le]
  change s^2 * (Real.sqrt (infraredScale G.shell 0) / s)^2 = _
  rw [h₂, ← mul_div_assoc, mul_div_cancel_left₀ _ (pow_ne_zero _ hs.ne')]
  exact packet7C3SeedScale_eq G

end TiltedIsing.Impl.Reference
