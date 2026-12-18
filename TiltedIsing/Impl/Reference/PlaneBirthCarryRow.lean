-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.PlaneMarkedContactRows
public import TiltedIsing.Impl.Reference.PlaneBirthCarry
import TiltedIsing.Impl.Reference.NativeSeedProbeMass
import Mathlib.Tactic

/-! # Removing the zero-lag carried atom before taking absolute values -/

public section

open MeasureTheory

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG

/-- In the aligned birth grading at lag zero, the unique carried row
divided by the physical outgoing unit is the physical carry. -/
theorem nativePositionPlaneBirthTrackOn_carryRow_div_eq
    (L : ℕ → Σ I : Fin 2 → Type, NativePositionWordLabels I)
    (D : AdaptedInfraredCutoffData) (g : ℂ) (w : ℤˣ) (t physical : ℕ)
    (U : ∀ j, NativePositionWords (L j).2) (z : ℕ → ℂ)
    (G : NativePositionShellGeometry)
    (hd : nativeDivisor D g physical ≠ 0)
    (hd' : nativeDivisor D g (physical+1) ≠ 0) :
    let χ := decide (w = 1)
    let B := (nativePositionPlaneBirthLabelsOn L χ t 0).2
    let Y := nativePositionPlaneBirthTrackOn L D χ t U z (nativeSourceUnitAtomAmplitude D g physical) 0
    let l := nativePositionLocalPairColors χ
    nativePositionPlaneMarkedContactRow B G (nativeDivisor D g physical) Y l
      (.inl (.inl PUnit.unit)) / nativeSourceUnitAtomAmplitude D g (physical+1) =
      nativeCarry D physical g := by
  intro χ B Y l
  let carry (p : PUnit) :=
    nativePositionPlaneMarkedContactRow B G (nativeDivisor D g physical) Y l (.inl (.inl p))
  have h := nativeSeedLabels_planeActiveCarryContact_eq (L t).2 D g w physical hd hd' (U t 0)
  change (∑' p, carry p) = nativeCarry D physical g * nativeSourceUnitAtomAmplitude D g (physical+1) at h
  rw [(hasSum_unique carry).tsum_eq] at h
  change carry PUnit.unit / _ = _
  exact (div_eq_iff (nativeSourceUnitAtomAmplitude_ne_zero D g (physical+1) hd')).mpr h

end TiltedIsing.Impl.Reference.Packet7R1
