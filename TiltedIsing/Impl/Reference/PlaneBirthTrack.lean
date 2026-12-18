-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.SelectedInitialColumn
public import TiltedIsing.Impl.Reference.PlaneColumnSuccessor
import TiltedIsing.Impl.Reference.NativeColumnSeedLabels
import Mathlib.Tactic

/-! # The plane track of a native birth column by lag -/

public section

open Filter MeasureTheory Metric
open scoped ENNReal Topology

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Packet3 TiltedIsing.Impl.RG.Weak51
open TiltedIsing.Impl.Grassmann GMT20Parameters TwoBlock

/-- The marked birth labels are those of the unit at lag zero and of each
successive centered marked shell thereafter. -/
@[expose] noncomputable def nativePositionPlaneBirthMarkedLabels (χ : Bool) (t : ℕ) :
    ℕ → Σ I : Fin 2 → Type, NativePositionWordLabels I
  | 0 => ⟨_, nativeSeedLabels (nativePositionTrackLabels nativePositionOrdinaryTrackSeedLabels t).2 χ⟩
  | n+1 =>
    let current := nativeColumnLabels
      (nativePositionTrackLabels nativePositionOrdinaryTrackSeedLabels (t+n)).2
      (nativePositionPlaneBirthMarkedLabels χ t n).2
    ⟨_, nativePositionShellWordLabels current nativePositionLocalWordLabels⟩

/-- Each lag uses the ordinary prefix labels at its physical depth and the
marked birth labels from the centered succession. -/
@[expose] noncomputable def nativePositionPlaneBirthLabels (χ : Bool) (t n : ℕ) :
    Σ I : Fin 2 → Type, NativePositionWordLabels I :=
  ⟨_, nativeColumnLabels (nativePositionTrackLabels nativePositionOrdinaryTrackSeedLabels (t+n)).2
    (nativePositionPlaneBirthMarkedLabels χ t n).2⟩

/-- The selected ordinary plane words drive the marked succession from its
unit birth. The centered marked shell restores zero contact coefficients. -/
@[expose] noncomputable def nativePositionPlaneBirthTrack
    (D : AdaptedInfraredCutoffData) (g : ℂ) (w : ℤˣ) (t : ℕ)
    (seed : NativePositionWords nativePositionOrdinaryTrackSeedLabels.2) :
    ∀ n, NativePositionWords (nativePositionPlaneBirthLabels (decide (w = 1)) t n).2
  | 0 =>
    let ord := (nativePositionTrackLabels nativePositionOrdinaryTrackSeedLabels t).2
    let U₀ := nativePositionPlaneTrack nativePositionOrdinaryTrackSeedLabels D g 1 0 seed t 0
    let atom := nativeSeedWords ord (decide (w = 1)) U₀ (nativeSourceUnitAtomAmplitude D g t)
    nativeColumnWords ord (nativeSeedLabels ord (decide (w = 1))) U₀ (atom 1)
  | n+1 => nativeColumnWords
      (nativePositionTrackLabels nativePositionOrdinaryTrackSeedLabels (t+(n+1))).2
      (nativePositionShellWordLabels (nativePositionPlaneBirthLabels (decide (w = 1)) t n).2
        nativePositionLocalWordLabels)
      (nativePositionPlaneTrack nativePositionOrdinaryTrackSeedLabels D g 1 0 seed (t+(n+1)) 0)
      (nativePositionShellRowsP _ nativePositionLocalWordLabels D g (t+n)
        (nativePositionPlaneBirthTrack D g w t seed n) (fun _ _ => 0) 1)

/-- The ordinary input of the birth track is the ordinary prefix at the
physical depth corresponding to this lag. -/
theorem nativePositionPlaneBirthTrack_ordinary
    (D : AdaptedInfraredCutoffData) (g : ℂ) (w : ℤˣ) (t n : ℕ)
    (seed : NativePositionWords nativePositionOrdinaryTrackSeedLabels.2) :
    nativePositionPlaneBirthTrack D g w t seed n 0 =
      nativePositionPlaneTrack nativePositionOrdinaryTrackSeedLabels D g 1 0 seed (t+n) 0 := by
  cases n <;> rfl

/-- The incoming marked words at a positive lag are the centered output
of the previous native plane shell. -/
theorem nativePositionPlaneBirthTrack_marked_succ
    (D : AdaptedInfraredCutoffData) (g : ℂ) (w : ℤˣ) (t n : ℕ)
    (seed : NativePositionWords nativePositionOrdinaryTrackSeedLabels.2) :
    nativePositionPlaneBirthTrack D g w t seed (n+1) 1 =
      nativePositionShellRowsP (nativePositionPlaneBirthLabels (decide (w = 1)) t n).2
        nativePositionLocalWordLabels D g (t+n) (nativePositionPlaneBirthTrack D g w t seed n)
        (fun _ _ => 0) 1 := by
  rw [nativePositionPlaneBirthTrack]
  rfl

end TiltedIsing.Impl.Reference.Packet7R1
