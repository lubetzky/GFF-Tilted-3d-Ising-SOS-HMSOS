-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBReferenceCanonicalMarkedSeedSymbol
public import TiltedIsing.Impl.RG.RouteBReferenceNativeRestoredTrack
import TiltedIsing.Impl.Reference.PlaneShiftBoundaryLabels
import TiltedIsing.Impl.Reference.NativeComplexDisc

/-! # The compact marked seed in the receiving induction's two native columns -/

public section

open MeasureTheory

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Weak51

private theorem calibratedMarkedMeasure_eq
    {n : ℕ} (μ : VectorMeasure ((Fin n ⊕ Fin 1) → ℝ × ℝ) ℂ)
    (x q z : ℂ) (h : x * q = z) :
    x • (q • μ).map (fermionRestrict n 1) = (z • μ).map (fermionRestrict n 1) := by
  calc
    _ = x • (q • μ.map (fermionRestrict n 1)) :=
      congrArg (x • ·) (VectorMeasure.map_smul (v := μ) (f := fermionRestrict n 1) q)
    _ = z • μ.map (fermionRestrict n 1) := by rw [smul_smul, h]
    _ = _ := (VectorMeasure.map_smul (v := μ) (f := fermionRestrict n 1) z).symm

/-- The compact shell-zero marginal has the tested invariant on the
same restored tracks used at the subsequent receiving shells. -/
theorem routeB_nativeRestoredTrack_zero_symbol_of_compactMarginal
    (D : AdaptedInfraredCutoffData) (g : ℝ) (a : Bool → ℂ) (J : JetKernel D.shell.p)
    (V : NativePositionWords nativePositionOrdinaryTrackSeedLabels.2)
    (hq : ∀ w : ℤˣ, packet7C3ComplexOutgoingDensity D g 0 w ≠ 0) :
    let w (χ : Bool) : ℤˣ := if χ then 1 else -1
    let I := Bool × MarkedUVPositionIndex 1
    let d := (nativeDivisor D g 0)⁻¹
    let c (f : ℕ) := (packet7C3SeedPhysicalFactor D f : ℂ)
    let deg (l : I) := (markedUVPositionLabels D (w l.1)).degree 1 l.2
    let col (l : I) := (markedUVPositionLabels D (w l.1)).colors 1 l.2
    let dirs (l : I) := (markedUVPositionLabels D (w l.1)).directions 1 l.2
    let U (l : I) := (a l.1 / packet9InitialDensity D g (w l.1) * d^(deg l/2)) •
      (markedUVPositionSeed D g (w l.1) 1 l.2).map (fermionRestrict (deg l) 1)
    let L (χ : Bool) := (routeB_nativeRestoredTrackLabels D (w χ) 0).2
    let T (χ : Bool) := packet7C3ComplexOutgoingDensity D g 0 (w χ) •
      routeB_nativeRestoredPlaneTrack D g (w χ) V 0
    let H := nativePositionSumWordLabels (L false) (L true)
    let F := nativePositionSumWords (T false) (T true)
    let weight (l : MarkedUVPositionIndex 1 ⊕ MarkedUVPositionIndex 1) :=
      l.elim (fun _ => a false / packet9InitialDensity D g (w false))
        (fun _ => a true / packet9InitialDensity D g (w true))
    PlaneLeafSymbolInv D deg col dirs U 0 c J →
    PlaneLeafSymbolInv D (H.degree 1) (H.colors 1) (H.directions 1)
      (fun l => (weight l * d^(H.degree 1 l / 2)) • markedPush (H.degree 1) (F 1) l) 0 c J := by
  intro w I d c deg col dirs U L T H F weight h
  have hScalar (χ : Bool) (n : ℕ) :
      (a χ / packet9InitialDensity D g (w χ) * d^(n/2)) *
        packet7C3ComplexOutgoingDensity D g 0 (w χ) = a χ * d^(n/2) := by
    rw [packet9InitialDensity, ← packet7C3ComplexOutgoingDensity_real]
    rw [mul_right_comm, div_mul_cancel₀ _ (hq (w χ))]
  have hBase := routeB_canonicalMarkedSeed_symbol_of_compactMarginal D g a J h
  convert hBase using 1 <;> try rfl
  apply heq_of_eq
  funext l
  cases l with
  | inl l =>
    let n := H.degree 1 (.inl l)
    let μ := routeB_nativeRestoredPlaneTrack D g (w false) V 0 1 l
    let f := fermionRestrict n 1
    let q := packet7C3ComplexOutgoingDensity D g 0 (w false)
    change (a false / packet9InitialDensity D g (w false) * d^(n/2)) • (q • μ).map f =
      ((a false * d^(n/2)) • μ).map f
    exact calibratedMarkedMeasure_eq μ _ q _ (hScalar false n)
  | inr l =>
    let n := H.degree 1 (.inr l)
    let μ := routeB_nativeRestoredPlaneTrack D g (w true) V 0 1 l
    let f := fermionRestrict n 1
    let q := packet7C3ComplexOutgoingDensity D g 0 (w true)
    change (a true / packet9InitialDensity D g (w true) * d^(n/2)) • (q • μ).map f =
      ((a true * d^(n/2)) • μ).map f
    exact calibratedMarkedMeasure_eq μ _ q _ (hScalar true n)

end TiltedIsing.Impl.Reference.Packet7R1
