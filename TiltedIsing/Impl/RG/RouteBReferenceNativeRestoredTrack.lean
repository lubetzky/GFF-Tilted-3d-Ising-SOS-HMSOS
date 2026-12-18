-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBReferenceNativeRestoredStep
public import TiltedIsing.Impl.Reference.MarkedUVPositionBridge
public import TiltedIsing.Impl.Reference.PositionPlaneTrack
import TiltedIsing.Impl.Reference.PlanePureScalarReadout
import all TiltedIsing.Impl.Reference.PositionShellFinite

/-! # The native marked history with the restored source at each depth -/

public section

namespace TiltedIsing.Impl.Reference.Packet7R1

open MeasureTheory TiltedIsing.Impl.RG

/-- The marked occurrence labels of the calibrated native column. Each
successor retains the centered histories and the outgoing local atom. -/
@[expose] noncomputable def routeB_nativeRestoredTrackLabels (D : AdaptedInfraredCutoffData) (w : ℤˣ) :
    ℕ → Σ I : Fin 2 → Type, NativePositionWordLabels I
  | 0 => ⟨_, markedUVPositionLabels D w⟩
  | j+1 =>
    let O := (nativePositionTrackLabels nativePositionOrdinaryTrackSeedLabels j).2
    let M := (routeB_nativeRestoredTrackLabels D w j).2
    let A := nativePositionShellWordLabels (nativeColumnLabels O M) nativePositionLocalWordLabels
    ⟨_, nativePositionSumWordLabels A (nativeSeedLabels A (decide (w = 1)))⟩

/-- The exact native plane rows used by the marked induction. At each
step the ordinary sector comes from the one supplied ordinary prefix. -/
@[expose] noncomputable def routeB_nativeRestoredPlaneTrack
    (D : AdaptedInfraredCutoffData) (g : ℂ) (w : ℤˣ)
    (V : NativePositionWords nativePositionOrdinaryTrackSeedLabels.2) :
    (j : ℕ) → NativePositionWords (routeB_nativeRestoredTrackLabels D w j).2
  | 0 => selectedMarkedUVPositionSeed D g w
  | j+1 =>
    let base := nativePositionOrdinaryTrackSeedLabels
    let O := (nativePositionTrackLabels base j).2
    let M := (routeB_nativeRestoredTrackLabels D w j).2
    let L := nativeColumnLabels O M
    let U := nativeColumnWords O M (nativePositionPlaneTrack base D g 1 0 V j 0)
      (routeB_nativeRestoredPlaneTrack D g w V j 1)
    let A := nativePositionShellWordLabels L nativePositionLocalWordLabels
    let centered := nativePositionShellRowsP L nativePositionLocalWordLabels D g j U (fun _ _ => 0)
    let a := packet7C3ComplexDensity D g (j+1) w * nativeSourceUnitAtomAmplitude D g (j+1)
    nativePositionSumWords centered (nativeSeedWords A (decide (w = 1)) 0 a)

/-- Every depth uses countably many signed occurrence labels. -/
theorem routeB_nativeRestoredTrackLabels_countable (D : AdaptedInfraredCutoffData) (w : ℤˣ)
    (j : ℕ) (m : Fin 2) : Countable ((routeB_nativeRestoredTrackLabels D w j).1 m) := by
  induction j generalizing m with
  | zero =>
    change Countable (MarkedUVPositionIndex m)
    fin_cases m <;> infer_instance
  | succ j ih =>
    let O := nativePositionTrackLabels nativePositionOrdinaryTrackSeedLabels j
    let M := routeB_nativeRestoredTrackLabels D w j
    let L := nativeColumnLabels O.2 M.2
    letI (n : Fin 2) : Countable (nativeColumnSectorIndex (O.1 0) (M.1 1) n) := by
      fin_cases n
      · exact nativePositionOrdinaryTrackLabels_countable j 0
      · exact ih 1
    let N (n : Fin 2) := NativePositionShellLabel L (C := NativePositionLocalLabel) n
    letI (n : Fin 2) : Countable (N n) := Countable.of_equiv _
      (positionShellLabelEquiv L (C := NativePositionLocalLabel) n)
    change Countable (N m ⊕ nativeSeedIndex (N 0) m)
    let : Countable (nativeSeedIndex (N 0) m) := by
      fin_cases m
      · change Countable (N 0)
        infer_instance
      · change Countable PUnit
        infer_instance
    infer_instance

end TiltedIsing.Impl.Reference.Packet7R1
