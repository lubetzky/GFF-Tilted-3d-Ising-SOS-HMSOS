-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBReferenceReceivingTrackCarry
public import TiltedIsing.Impl.RG.RouteBReferenceRestoredSingleton

/-! # The compact marked marginal and its all-depth diagonal consumer -/

public section

open MeasureTheory

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Packet3 TiltedIsing.Impl.RG.Weak51

/-- The marked marginal tested on both restored native columns at the current
shell, with the incoming divisor applied to every field degree. -/
@[expose] def RouteBRestoredMarkedTrackSymbol (D : AdaptedInfraredCutoffData) (g : ℝ)
    (c : Fin 2 → ℂ) (V : NativePositionWords nativePositionOrdinaryTrackSeedLabels.2)
    (j : ℕ) (J : JetKernel D.shell.p) : Prop :=
  let L := nativePositionSumWordLabels (routeB_nativeRestoredTrackLabels D (-1) j).2
    (routeB_nativeRestoredTrackLabels D 1 j).2
  let a (w : ℤˣ) := -c (referenceLatticeOrientedFlavor D (if w = 1 then 0 else 1))
  let Y (w : ℤˣ) := a w • routeB_nativeRestoredPlaneTrack D g w V j
  let U := markedPush (L.degree 1) (nativePositionSumWords (Y (-1)) (Y 1) 1)
  PlaneLeafSymbolInv D (L.degree 1) (L.colors 1) (L.directions 1)
    (fun l => (nativeDivisor D g j)⁻¹ ^ (L.degree 1 l / 2) • U l)
    j (fun n => (packet7C3SeedPhysicalFactor D n : ℂ)) J

/-- The compact sampled seed supplies the invariant on exactly the columns
used in the receiving induction. -/
theorem routeB_receivingTrack_symbol_zero_of_compactSeed
    (D : AdaptedInfraredCutoffData) (g : ℝ) (c : Fin 2 → ℂ) (J : JetKernel D.shell.p)
    (V : NativePositionWords nativePositionOrdinaryTrackSeedLabels.2)
    (hq : ∀ w : ℤˣ, packet7C3ComplexOutgoingDensity D g 0 w ≠ 0) :
    let w (χ : Bool) : ℤˣ := if χ then 1 else -1
    let I := Bool × MarkedUVPositionIndex 1
    let deg (l : I) := (markedUVPositionLabels D (w l.1)).degree 1 l.2
    let col (l : I) := (markedUVPositionLabels D (w l.1)).colors 1 l.2
    let dirs (l : I) := (markedUVPositionLabels D (w l.1)).directions 1 l.2
    let a (χ : Bool) := -c (referenceLatticeOrientedFlavor D (if χ then 0 else 1))
    let U (l : I) := (a l.1 / packet9InitialDensity D g (w l.1) *
      (nativeDivisor D g 0)⁻¹^(deg l/2)) •
      (markedUVPositionSeed D g (w l.1) 1 l.2).map (fermionRestrict (deg l) 1)
    PlaneLeafSymbolInv D deg col dirs U 0 (fun n => (packet7C3SeedPhysicalFactor D n : ℂ)) J →
    RouteBRestoredMarkedTrackSymbol D g c V 0 J := by
  intro w I deg col dirs a U h
  have hSeed := routeB_nativeRestoredTrack_zero_symbol_of_compactMarginal D g a J V hq h
  have hCarry := routeB_receivingTrack_carry_eq_calibrated D g c 0 V hq
  dsimp only [RouteBRestoredMarkedTrackSymbol]
  rw [← hCarry]
  exact hSeed

end TiltedIsing.Impl.Reference.Packet7R1
