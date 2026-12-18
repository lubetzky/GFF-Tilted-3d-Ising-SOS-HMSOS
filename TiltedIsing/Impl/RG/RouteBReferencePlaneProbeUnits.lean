-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBReferencePlaneContactSign
public import TiltedIsing.Impl.Reference.RouteBRetainedProbeLimit
public import TiltedIsing.Impl.Reference.NativeRemainderRepresentation
import all TiltedIsing.Impl.Reference.W4PositiveNativeProbeUnits

/-! # Conversion from the retained plane probe to the lattice symbol -/

public section

open MeasureTheory

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG

/-- The signed two-field symbol in physical field units reads the outgoing
unit probe with the outgoing divisor. The order of the lattice pair supplies
the orientation sign in this dictionary. -/
theorem routeB_planeOutputTerm_diagonal_units_of_contactRead
    (D : AdaptedInfraredCutoffData) (g : ℂ) (j : ℕ) (i : Fin 2)
    (β : Fin 2 → Bool × Bool) (dirs : Fin 2 → List (Fin 2))
    (U : VectorMeasure ((Fin 2 ⊕ Fin 1) → ℝ × ℝ) ℂ)
    [IsFiniteMeasure (U.map (fermionRestrict 2 1)).variation]
    (trim : NativePositionTrim 2 1 dirs) (hdiv : nativeDivisor D g j ≠ 0) :
    let w := packet7C3Chirality (referenceLatticeOrientedFlavor D i)
    let s := packet7InitialRadius D / 2
    let a : ℂ := (Real.sqrt (s^3 * (packet7C3Parameters D).sqrtDisc) : ℂ)⁻¹
    let probe := routeBPlaneOutgoingProbe D g w j a β dirs U
    probe = nativePositionContactAmplitude (m := 1) trim nativePositionTrimGeometryP β 1 U
        (nativePositionLocalPairColors (decide (w = 1))) / nativeSourceUnitAtomAmplitude D g j →
    (packet7C3SeedPhysicalFactor D 2 : ℂ) *
        planeOutputTerm D β (U.map (fermionRestrict 2 1)) dirs ![jetBlackLabel i, jetWhiteLabel i] 0 =
      -(nativeDivisor D g j * probe) := by
  intro w s a probe hProbe
  have hUnits := nativeSourceUnitAtomAmplitude_mul_seedPhysicalFactor D g j
  have hAtom : nativeSourceUnitAtomAmplitude D g j ≠ 0 := by
    intro h0
    rw [h0, zero_mul] at hUnits
    exact hdiv hUnits.symm
  rw [routeB_planeOutputTerm_diagonal_zero_eq_neg_contact D i β dirs U trim, hProbe, ← hUnits]
  field_simp [hAtom] <;> ring

end TiltedIsing.Impl.Reference.Packet7R1
