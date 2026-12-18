-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.PlanePrescribedBirthTrack

/-! # Centered birth track on graded ordinary labels -/

public section

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG

/-- Grade the centered birth labels over the ordinary labels at each
physical depth. This grading allows a common boundary label set at a cut. -/
@[expose] noncomputable def nativePositionPlaneBirthLabelsOn
    (ordinary : ℕ → Σ I : Fin 2 → Type, NativePositionWordLabels I)
    (χ : Bool) (t : ℕ) : ℕ → Σ I : Fin 2 → Type, NativePositionWordLabels I
  | 0 => ⟨_, nativeColumnLabels (ordinary t).2 (nativeSeedLabels (ordinary t).2 χ)⟩
  | n+1 => ⟨_, nativeColumnLabels (ordinary (t+(n+1))).2
      (nativePositionShellWordLabels (nativePositionPlaneBirthLabelsOn ordinary χ t n).2
        nativePositionLocalWordLabels)⟩

/-- Propagate the prescribed birth atom through exactly the signed
centered shell, replacing the ordinary sector by its receiving words
after each shell. -/
@[expose] noncomputable def nativePositionPlaneBirthTrackOn
    (ordinary : ℕ → Σ I : Fin 2 → Type, NativePositionWordLabels I)
    (D : AdaptedInfraredCutoffData) (χ : Bool) (t : ℕ)
    (ord : ∀ j, NativePositionWords (ordinary j).2)
    (z : ℕ → ℂ) (amplitude : ℂ) :
    ∀ n, NativePositionWords (nativePositionPlaneBirthLabelsOn ordinary χ t n).2
  | 0 => nativeColumnWords (ordinary t).2 (nativeSeedLabels (ordinary t).2 χ)
      (ord t 0) ((nativeSeedWords (ordinary t).2 χ (ord t 0) amplitude) 1)
  | n+1 =>
    let labels := (nativePositionPlaneBirthLabelsOn ordinary χ t n).2
    nativeColumnWords (ordinary (t+(n+1))).2
      (nativePositionShellWordLabels labels nativePositionLocalWordLabels)
      (ord (t+(n+1)) 0)
      (nativePositionShellCoefficients labels nativePositionLocalWordLabels
        (nativePositionShellGeometryPAtRatio D (t+n) (z (t+n))) nativePositionTrimGeometryP
        (1 + z (t+n)) 1 (nativePositionPlaneBirthTrackOn ordinary D χ t ord z amplitude n)
        (nativePositionContactAtoms nativePositionLocalWordLabels (fun _ _ => 0)) 1)

/-- With the native ordinary grading the centered recursion has the
original birth labels and signed coefficients at every lag. -/
theorem nativePositionPlaneBirthTrackOn_eq_prescribed
    (D : AdaptedInfraredCutoffData) (χ : Bool) (t : ℕ)
    (ord : ∀ j, NativePositionWords (nativePositionTrackLabels nativePositionOrdinaryTrackSeedLabels j).2)
    (z : ℕ → ℂ) (amplitude : ℂ) (n : ℕ) :
    let carrier := Σ labels : (Σ I : Fin 2 → Type, NativePositionWordLabels I),
      NativePositionWords labels.2
    let ordinary := nativePositionTrackLabels nativePositionOrdinaryTrackSeedLabels
    (⟨nativePositionPlaneBirthLabelsOn ordinary χ t n,
      nativePositionPlaneBirthTrackOn ordinary D χ t ord z amplitude n⟩ : carrier) =
      ⟨nativePositionPlaneBirthLabels χ t n,
        nativePositionPlanePrescribedBirthTrack D χ t ord z amplitude n⟩ := by
  intro carrier ordinary
  induction n with
  | zero => rfl
  | succ n ih =>
    let step (p : carrier) : carrier :=
      let labels := p.1.2
      ⟨⟨_, nativeColumnLabels (ordinary (t+(n+1))).2
          (nativePositionShellWordLabels labels nativePositionLocalWordLabels)⟩,
        nativeColumnWords (ordinary (t+(n+1))).2
          (nativePositionShellWordLabels labels nativePositionLocalWordLabels) (ord (t+(n+1)) 0)
          (nativePositionShellCoefficients labels nativePositionLocalWordLabels
            (nativePositionShellGeometryPAtRatio D (t+n) (z (t+n))) nativePositionTrimGeometryP
            (1 + z (t+n)) 1 p.2
            (nativePositionContactAtoms nativePositionLocalWordLabels (fun _ _ => 0)) 1)⟩
    exact congrArg step ih

end TiltedIsing.Impl.Reference.Packet7R1
