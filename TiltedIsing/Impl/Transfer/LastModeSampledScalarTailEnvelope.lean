-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.FirstStepFamilyData
import Mathlib.Tactic

/-! # Numerical envelope for a scalar ultraviolet tail -/

public section

namespace TiltedIsing.Impl.Transfer

open RG

/-- Adjust the numerical scale and exterior mass of a first-step envelope
so their product still bounds the same exterior interior row. The scalar
tail estimate only reads the fast covariance from this envelope. -/
@[expose] noncomputable def lastModeScalarTailConstants (C : FirstStepFamilyConstants)
    (d : {r : ℝ // 0 < r}) (hd : d.val ≤ C.scale) : FirstStepFamilyConstants :=
  { C with
    scale := d.val
    scale_pos := d.property
    scale_le_half := hd.trans C.scale_le_half
    externalMass := C.externalMass * C.scale / d.val
    externalMass_pos := div_pos (mul_pos C.externalMass_pos C.scale_pos) d.property }

/-- Regard the same first-step data under the adjusted numerical envelope.
In particular the covariance, envelope and weights are definitionally
those of the input (the proof of Lemma 5.36 [`lem:finite-size-source-kernels`], scalar part). -/
@[expose] noncomputable def lastModeScalarTailFamily {ι : Type*} {C : FirstStepFamilyConstants}
    (D : FirstStepFamilyData ι C) (d : {r : ℝ // 0 < r}) (hd : d.val ≤ C.scale) :
    FirstStepFamilyData ι (lastModeScalarTailConstants C d hd) where
  weights := D.weights
  covariance := D.covariance
  symbol_eq := D.symbol_eq
  externalMultiplier := D.externalMultiplier
  external_plateau := D.external_plateau
  externalKernel := D.externalKernel
  external_fourier := D.external_fourier
  externalInterior := D.externalInterior
  external_interior_fourier := D.external_interior_fourier
  external_neighbor := D.external_neighbor
  external_summable := D.external_summable
  external_mass := fun y => (D.external_mass y).trans ((le_div_iff₀ d.property).2
    (mul_le_mul_of_nonneg_left hd C.externalMass_pos.le))
  external_interior_summable := D.external_interior_summable
  external_interior_mass := fun y => (D.external_interior_mass y).trans_eq
    (div_mul_cancel₀ _ d.property.ne').symm
  envelope := D.envelope
  envelope_nonneg := D.envelope_nonneg
  envelope_summable := D.envelope_summable
  envelope_mass := D.envelope_mass
  ordinary_le := D.ordinary_le
  restricted_le := D.restricted_le

end TiltedIsing.Impl.Transfer
