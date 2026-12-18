-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.PlaneBirthTrackOn
import TiltedIsing.Impl.Reference.PositionTorusTrack
import TiltedIsing.Impl.Reference.NativeSeedTrimmedMass
import TiltedIsing.Impl.Reference.PositionPlaneTrack

/-! # Grading and ordinary projection of the common birth track -/

public section

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG

/-- The marked recursion uses the prescribed ordinary sector at every lag. -/
theorem nativePositionPlaneBirthTrackOn_ordinaryMass
    (L : ℕ → Σ I : Fin 2 → Type, NativePositionWordLabels I)
    (D : AdaptedInfraredCutoffData) (χ : Bool) (t n : ℕ)
    (U : ∀ j, NativePositionWords (L j).2) (z : ℕ → ℂ) (a : ℂ) (κ ρ R : ℝ) :
    let B := (nativePositionPlaneBirthLabelsOn L χ t n).2
    let Y := nativePositionPlaneBirthTrackOn L D χ t U z a n
    nativeJetPlaneFamilyMass (B.degree 0) κ ρ R R (B.directions 0) (Y 0) =
      nativeJetPlaneFamilyMass ((L (t+n)).2.degree 0) κ ρ R R
        ((L (t+n)).2.directions 0) (U (t+n) 0) := by
  cases n <;> rfl

/-- Changing the initial atom changes only the marked sector. -/
theorem nativePositionPlaneBirthTrackOn_initialOrdinary_eq
    (L : ℕ → Σ I : Fin 2 → Type, NativePositionWordLabels I)
    (D : AdaptedInfraredCutoffData) (χ : Bool) (t : ℕ)
    (U : ∀ j, NativePositionWords (L j).2) (z : ℕ → ℂ) (a a' : ℂ) :
    nativePositionPlaneBirthTrackOn L D χ t U z a 0 0 =
      nativePositionPlaneBirthTrackOn L D χ t U z a' 0 0 := rfl

/-- The ordinary difference on the birth grading is the difference of the
two actual ordinary inputs. -/
theorem nativePositionPlaneBirthTrackOn_ordinaryDifferenceMass
    (L : ℕ → Σ I : Fin 2 → Type, NativePositionWordLabels I)
    (D : AdaptedInfraredCutoffData) (χ : Bool) (t n : ℕ)
    (U V : ∀ j, NativePositionWords (L j).2) (z z' : ℕ → ℂ) (a a' : ℂ) (κ ρ R : ℝ) :
    let B := (nativePositionPlaneBirthLabelsOn L χ t n).2
    let X := nativePositionPlaneBirthTrackOn L D χ t U z a n
    let Y := nativePositionPlaneBirthTrackOn L D χ t V z' a' n
    nativeJetPlaneFamilyMass (B.degree 0) κ ρ R R (B.directions 0) (X 0-Y 0) =
      nativeJetPlaneFamilyMass ((L (t+n)).2.degree 0) κ ρ R R
        ((L (t+n)).2.directions 0) (U (t+n) 0-V (t+n) 0) := by
  cases n <;> rfl

/-- The common birth grading inherits the derivative order cap from
the ordinary grading and the shell trimming labels. -/
theorem nativePositionPlaneBirthLabelsOn_directions_length_le_two
    (L : ℕ → Σ I : Fin 2 → Type, NativePositionWordLabels I)
    (hL : ∀ j m l p, ((L j).2.directions m l p).length ≤ 2) (χ : Bool) (t n : ℕ) :
    ∀ m l p, ((nativePositionPlaneBirthLabelsOn L χ t n).2.directions m l p).length ≤ 2 := by
  induction n with
  | zero =>
    exact nativeSeedLabels_directions_length_le _ _ (hL t 0)
  | succ n ih =>
    refine Fin.cases ?_ (fun m => ?_)
    · exact hL (t+(n+1)) 0
    · obtain rfl : m = 0 := Fin.eq_zero m
      exact nativePositionShellWordLabels_directions_length_le_two _ _ ih
        nativePositionLocalWordLabels_directions_length_le_two 1

end TiltedIsing.Impl.Reference.Packet7R1
