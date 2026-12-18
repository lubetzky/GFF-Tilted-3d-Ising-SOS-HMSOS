-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.PositionShellAssembly
public import TiltedIsing.Impl.Reference.NativeField
public import TiltedIsing.Impl.Reference.C3NativeSampledOrdinary

/-! # Torus and plane instances of the graded rows -/

public section

open TiltedIsing.Impl.RG

namespace TiltedIsing.Impl.Reference.Packet7R1

variable {I C : Fin 2 → Type*}
variable (labels : NativePositionWordLabels I) (contacts : NativePositionWordLabels C)

/-- The native graded rows with finite-period contacts in receiving
units. The ordinary rows use the successor field divisor and the
marked rows use the incoming field divisor. -/
@[expose] noncomputable def nativePositionShellRowsT
    (D : AdaptedInfraredCutoffData) (g : ℂ) (j : ℕ) (L : ℝ)
    [Fact (0 < (packet7InitialRadius D / 2) * L)]
    [Fact (0 < ((2 : ℝ)^j)⁻¹ * ((packet7InitialRadius D / 2) * L))]
    (U : NativePositionWords labels) (finiteContacts : ∀ m, C m → ℂ) :
    NativePositionWords (nativePositionShellWordLabels labels contacts) :=
  nativePositionShellCoefficients labels contacts
    (nativePositionShellGeometryT D g j L)
    (nativePositionTrimGeometryT ((packet7InitialRadius D / 2) * L) ((2 : ℝ)^j)⁻¹
      (inv_pos.mpr (pow_pos zero_lt_two _)))
    (nativeDivisor D g j) (nativeDivisor D g (j+1)) U (nativePositionContactAtoms contacts finiteContacts)

/-- The plane graded rows with prescribed local contacts in receiving
units. The coefficients and their translation measure are independent
of the torus period. -/
@[expose] noncomputable def nativePositionShellRowsP
    (D : AdaptedInfraredCutoffData) (g : ℂ) (j : ℕ)
    (W : NativePositionWords labels) (prescribedContacts : ∀ m, C m → ℂ) :
    NativePositionWords (nativePositionShellWordLabels labels contacts) :=
  nativePositionShellCoefficients labels contacts
    (nativePositionShellGeometryP D g j) nativePositionTrimGeometryP
    (nativeDivisor D g j) ((packet7C3NativeOrdinaryHistory D g).normalization j) W
    (nativePositionContactAtoms contacts prescribedContacts)

/-- Both instances use the same normalization of the outgoing ordinary fields. -/
theorem nativePositionPlaneOutputDivisor_eq (D : AdaptedInfraredCutoffData) (g : ℂ) (j : ℕ) :
    (packet7C3NativeOrdinaryHistory D g).normalization j = nativeDivisor D g (j+1) := rfl

end TiltedIsing.Impl.Reference.Packet7R1
