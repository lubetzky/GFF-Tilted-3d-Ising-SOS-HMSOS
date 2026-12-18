-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.PlaneTrackEmbedding
public import TiltedIsing.Impl.Reference.PlanePrescribedTrackRestart

/-! # Common labels for the two native ordinary histories at the cut -/

public section

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG

/-- The generated ordinary track inherits the zero extension of its
seed at every receiving depth. -/
noncomputable def NativePositionWordExtension.nativeTrack
    {base wide : Σ I : Fin 2 → Type, NativePositionWordLabels I}
    {U : NativePositionWords base.2} {V : NativePositionWords wide.2}
    (ext : NativePositionWordExtension U V)
    (D : AdaptedInfraredCutoffData) (g : ℂ) (w : ℤˣ) (j₀ n : ℕ) :
    NativePositionWordExtension (nativePositionPlaneTrack base D g w j₀ U n)
      (nativePositionPlaneTrack wide D g w j₀ V n) := by
  let entry k := (nativeStepRatio D g (j₀+k), nativeDivisor D g (j₀+k+1),
    nativePositionPrescribedContacts D g w (j₀+k+1))
  have h := ext.prescribedTrack D j₀ entry n
  rwa [nativePositionPlanePrescribedTrack_eq_native base D g w j₀ U n,
    nativePositionPlanePrescribedTrack_eq_native wide D g w j₀ V n] at h

/-- The earlier ordinary track and the restarted later ordinary track
each embed in the common shell grading, with their actual signed
coefficients in their respective physical units. -/
noncomputable def nativePositionPlaneShiftOrdinaryExtensions
    (base : Σ I : Fin 2 → Type, NativePositionWordLabels I)
    (D : AdaptedInfraredCutoffData) (g : ℂ) (w : ℤˣ)
    (seed : NativePositionWords base.2) (n : ℕ) :
    let cut := nativePositionTrackLabels base 1
    let atCut := nativePositionPlaneTrack base D g w 0 seed 1
    let common : Σ I : Fin 2 → Type, NativePositionWordLabels I :=
      ⟨_, nativePositionSumWordLabels base.2 cut.2⟩
    NativePositionWordExtension (nativePositionPlaneTrack base D g w 0 seed n)
      (nativePositionPlaneTrack common D g w 0
        (nativePositionSumWords seed (0 : NativePositionWords cut.2)) n) ×
    NativePositionWordExtension (nativePositionPlaneTrack cut D g w 1 atCut n)
      (nativePositionPlaneTrack common D g w 1
        (nativePositionSumWords (0 : NativePositionWords base.2) atCut) n) := by
  intro cut atCut common
  exact ⟨(NativePositionWordExtension.left (B := cut.2) seed).nativeTrack D g w 0 n,
    (NativePositionWordExtension.right (A := base.2) atCut).nativeTrack D g w 1 n⟩

end TiltedIsing.Impl.Reference.Packet7R1
