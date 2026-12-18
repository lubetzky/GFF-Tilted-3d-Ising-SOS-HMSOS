-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.PlaneBirthTrack
public import TiltedIsing.Impl.Reference.PlanePrescribedTrack
import Mathlib.Tactic

/-! # A chronological replacement on the deterministic centered birth track -/

public section

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG

/-- Run the actual centered marked shell with prescribed ratios and the
ordinary prefix at the matching physical depth. The birth atom is the
only marked input at lag zero. Positive lags restore zero local contacts. -/
@[expose] noncomputable def nativePositionPlanePrescribedBirthTrack
    (D : AdaptedInfraredCutoffData) (χ : Bool) (t : ℕ)
    (ord : ∀ j, NativePositionWords (nativePositionTrackLabels nativePositionOrdinaryTrackSeedLabels j).2)
    (z : ℕ → ℂ) (amplitude : ℂ) :
    ∀ n, NativePositionWords (nativePositionPlaneBirthLabels χ t n).2
  | 0 =>
    let labels := (nativePositionTrackLabels nativePositionOrdinaryTrackSeedLabels t).2
    let atom := nativeSeedWords labels χ (ord t 0) amplitude
    nativeColumnWords labels (nativeSeedLabels labels χ) (ord t 0) (atom 1)
  | n+1 => nativeColumnWords
      (nativePositionTrackLabels nativePositionOrdinaryTrackSeedLabels (t+(n+1))).2
      (nativePositionShellWordLabels (nativePositionPlaneBirthLabels χ t n).2
        nativePositionLocalWordLabels)
      (ord (t+(n+1)) 0)
      (nativePositionShellCoefficients (nativePositionPlaneBirthLabels χ t n).2 nativePositionLocalWordLabels
        (nativePositionShellGeometryPAtRatio D (t+n) (z (t+n))) nativePositionTrimGeometryP
        (1 + z (t+n)) 1 (nativePositionPlanePrescribedBirthTrack D χ t ord z amplitude n)
        (nativePositionContactAtoms nativePositionLocalWordLabels (fun _ _ => 0)) 1)

/-- The deterministic centered birth track is recovered by substituting
its generated ordinary prefix and incoming ratios. The marked output
in the shell coefficients has outgoing field factor one. -/
theorem nativePositionPlanePrescribedBirthTrack_eq_native
    (D : AdaptedInfraredCutoffData) (g : ℂ) (w : ℤˣ) (t : ℕ)
    (seed : NativePositionWords nativePositionOrdinaryTrackSeedLabels.2) (n : ℕ) :
    nativePositionPlanePrescribedBirthTrack D (decide (w = 1)) t
      (nativePositionPlaneTrack nativePositionOrdinaryTrackSeedLabels D g 1 0 seed)
      (nativeStepRatio D g) (nativeSourceUnitAtomAmplitude D g t) n =
        nativePositionPlaneBirthTrack D g w t seed n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [nativePositionPlanePrescribedBirthTrack, nativePositionPlaneBirthTrack, ih]
    rfl

/-- Up to a given lag, the centered birth track uses just the ordinary
prefix from birth to receiving depth and the ratios strictly before the
receiving depth. Each statement refers to the fixed birth label set. -/
theorem nativePositionPlanePrescribedBirthTrack_congr_prefix
    (D : AdaptedInfraredCutoffData) (χ : Bool) (t : ℕ)
    (ord ord' : ∀ j, NativePositionWords (nativePositionTrackLabels nativePositionOrdinaryTrackSeedLabels j).2)
    (z z' : ℕ → ℂ) (amplitude : ℂ) (n : ℕ)
    (hOrd : ∀ k ≤ n, ord (t+k) 0 = ord' (t+k) 0)
    (hRatio : ∀ k < n, z (t+k) = z' (t+k)) :
    nativePositionPlanePrescribedBirthTrack D χ t ord z amplitude n =
      nativePositionPlanePrescribedBirthTrack D χ t ord' z' amplitude n := by
  induction n with
  | zero =>
    have h := hOrd 0 (Nat.le_refl _)
    simp only [Nat.add_zero] at h
    simp only [nativePositionPlanePrescribedBirthTrack, h]
    rfl
  | succ n ih =>
    rw [nativePositionPlanePrescribedBirthTrack, nativePositionPlanePrescribedBirthTrack,
      hRatio n (Nat.lt_succ_self _), hOrd (n+1) (Nat.le_refl _),
      ih (fun k hk => hOrd k (hk.trans (Nat.le_succ _)))
        (fun k hk => hRatio k (hk.trans (Nat.lt_succ_self _)))]

end TiltedIsing.Impl.Reference.Packet7R1
