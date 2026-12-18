-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBReferenceReceivingTrackNormalize
public import TiltedIsing.Impl.RG.RouteBReferenceReceivingMarkedBase
import TiltedIsing.Impl.RG.RouteBReferenceSelectedMixedPositive

/-! # The common incoming marked symbol for the signed receiving probes and Wick step -/

public section

open MeasureTheory

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Packet3 TiltedIsing.Impl.RG.Weak51

/-- On the common ordinary track, the two weights from the native probe comparison
give the same marked carry as the signed restored track. -/
theorem routeB_receivingTrack_carry_eq_calibrated
    (D : AdaptedInfraredCutoffData) (g : ℝ) (c : Fin 2 → ℂ) (j : ℕ)
    (V : NativePositionWords nativePositionOrdinaryTrackSeedLabels.2)
    (hq : ∀ w : ℤˣ, packet7C3ComplexOutgoingDensity D g 0 w ≠ 0) :
    let L (w : ℤˣ) := (routeB_nativeRestoredTrackLabels D w j).2
    let W (w : ℤˣ) := routeB_nativeRestoredPlaneTrack D g w V j
    let A := nativePositionSumWordLabels (L (-1)) (L 1)
    let a (w : ℤˣ) := -c (referenceLatticeOrientedFlavor D (if w = 1 then 0 else 1))
    let W₁ (w : ℤˣ) := packet7C3ComplexOutgoingDensity D g 0 w • W w
    let T := nativePositionSumWords (W₁ (-1)) (W₁ 1)
    let U := nativePositionSumWords (a (-1) • W (-1)) (a 1 • W 1)
    let x (w : ℤˣ) := a w / packet9InitialDensity D g w
    let r (l : _) := l.elim (fun _ => x (-1)) (fun _ => x 1)
    (fun l => (r l * (nativeDivisor D g j)⁻¹ ^ (A.degree 1 l / 2)) •
      markedPush (A.degree 1) (T 1) l) =
    (fun l => (nativeDivisor D g j)⁻¹ ^ (A.degree 1 l / 2) • markedPush (A.degree 1) (U 1) l) := by
  intro L W A a W₁ T U x r
  have hScalar (w : ℤˣ) (d : ℂ) :
      (x w * d) * packet7C3ComplexOutgoingDensity D g 0 w = d * a w := by
    rw [mul_comm (x w) d, mul_assoc]
    dsimp only [x]
    rw [packet9InitialDensity, ← packet7C3ComplexOutgoingDensity_real, div_mul_cancel₀ _ (hq w)]
  funext l
  rcases l with l | l
  · let d := (nativeDivisor D g j)⁻¹ ^ ((L (-1)).degree 1 l / 2)
    let f := fermionRestrict ((L (-1)).degree 1 l) 1
    let μ := W (-1) 1 l
    change (x (-1) * d) • (packet7C3ComplexOutgoingDensity D g 0 (-1) • μ).map f =
      d • (a (-1) • μ).map f
    rw [VectorMeasure.map_smul, VectorMeasure.map_smul, smul_smul, smul_smul, hScalar]
  · let d := (nativeDivisor D g j)⁻¹ ^ ((L 1).degree 1 l / 2)
    let f := fermionRestrict ((L 1).degree 1 l) 1
    let μ := W 1 1 l
    change (x 1 * d) • (packet7C3ComplexOutgoingDensity D g 0 1 • μ).map f =
      d • (a 1 • μ).map f
    rw [VectorMeasure.map_smul, VectorMeasure.map_smul, smul_smul, smul_smul, hScalar]

end TiltedIsing.Impl.Reference.Packet7R1
