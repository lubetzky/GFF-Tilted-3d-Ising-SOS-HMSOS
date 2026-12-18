-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.PlanePrescribedTrack

/-! # Restarting the signed plane recursion at a cut -/

public section

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG

/-- Cutting the prescribed history at depth `k` and taking its actual
receiving rows as the new seed preserves the labels and signed coefficients
of every later depth. The restarted shell entries use the original
physical depths. -/
theorem nativePositionPlanePrescribedTrack_restart
    (base : Σ I : Fin 2 → Type, NativePositionWordLabels I)
    (D : AdaptedInfraredCutoffData) (j₀ : ℕ) (seed : NativePositionWords base.2)
    (entry : ℕ → ℂ × ℂ × (∀ m, NativePositionLocalLabel m → ℂ))
    (k n : ℕ) :
    let carrier := Σ labels : (Σ I : Fin 2 → Type, NativePositionWordLabels I),
      NativePositionWords labels.2
    let cut := nativePositionTrackLabels base k
    let atCut := nativePositionPlanePrescribedTrack base D j₀ seed entry k
    (⟨nativePositionTrackLabels cut n,
      nativePositionPlanePrescribedTrack cut D (j₀+k) atCut (fun h => entry (k+h)) n⟩ : carrier) =
      ⟨nativePositionTrackLabels base (k+n),
        nativePositionPlanePrescribedTrack base D j₀ seed entry (k+n)⟩ := by
  intro carrier cut atCut
  induction n with
  | zero =>
    simp only [Nat.add_zero, nativePositionTrackLabels, nativePositionPlanePrescribedTrack, cut, atCut]
  | succ n ih =>
    let step (depth : ℕ) (p : carrier) : carrier :=
      ⟨⟨_, nativePositionShellWordLabels p.1.2 nativePositionLocalWordLabels⟩,
        nativePositionShellCoefficients p.1.2 nativePositionLocalWordLabels
          (nativePositionShellGeometryPAtRatio D depth (entry (k+n)).1)
          nativePositionTrimGeometryP (1 + (entry (k+n)).1) (entry (k+n)).2.1 p.2
          (nativePositionContactAtoms nativePositionLocalWordLabels (entry (k+n)).2.2)⟩
    rw [Nat.add_succ]
    change step (j₀+k+n) ⟨_, nativePositionPlanePrescribedTrack cut D (j₀+k) atCut
      (fun h => entry (k+h)) n⟩ =
        step (j₀+(k+n)) ⟨_, nativePositionPlanePrescribedTrack base D j₀ seed entry (k+n)⟩
    rw [Nat.add_assoc j₀ k n, ih]

/-- In the native ordinary history the aligned later run can start from
its actual depth-one plane coefficients. Restarting there preserves all
later labels and signed coefficients. -/
theorem nativePositionPlaneTrack_restart_one
    (base : Σ I : Fin 2 → Type, NativePositionWordLabels I)
    (D : AdaptedInfraredCutoffData) (g : ℂ) (w : ℤˣ)
    (seed : NativePositionWords base.2) (n : ℕ) :
    let carrier := Σ labels : (Σ I : Fin 2 → Type, NativePositionWordLabels I),
      NativePositionWords labels.2
    let cut := nativePositionTrackLabels base 1
    let atCut := nativePositionPlaneTrack base D g w 0 seed 1
    (⟨nativePositionTrackLabels cut n,
      nativePositionPlaneTrack cut D g w 1 atCut n⟩ : carrier) =
      ⟨nativePositionTrackLabels base (1+n), nativePositionPlaneTrack base D g w 0 seed (1+n)⟩ := by
  intro carrier cut atCut
  let entry (k : ℕ) := (nativeStepRatio D g k, nativeDivisor D g (k+1),
    nativePositionPrescribedContacts D g w (k+1))
  let prescribedCut := nativePositionPlanePrescribedTrack base D 0 seed entry 1
  have hCut : prescribedCut = atCut := by
    simpa only [Nat.zero_add] using nativePositionPlanePrescribedTrack_eq_native base D g w 0 seed 1
  have hFull : nativePositionPlanePrescribedTrack base D 0 seed entry (1+n) =
      nativePositionPlaneTrack base D g w 0 seed (1+n) := by
    simpa only [Nat.zero_add] using
      nativePositionPlanePrescribedTrack_eq_native base D g w 0 seed (1+n)
  have hRestart :
      nativePositionPlanePrescribedTrack cut D 1 atCut (fun k => entry (1+k)) n =
        nativePositionPlaneTrack cut D g w 1 atCut n :=
    nativePositionPlanePrescribedTrack_eq_native cut D g w 1 atCut n
  have h := nativePositionPlanePrescribedTrack_restart base D 0 seed entry 1 n
  change (⟨nativePositionTrackLabels cut n,
    nativePositionPlanePrescribedTrack cut D 1 prescribedCut (fun k => entry (1+k)) n⟩ : carrier) =
      ⟨nativePositionTrackLabels base (1+n),
        nativePositionPlanePrescribedTrack base D 0 seed entry (1+n)⟩ at h
  rw [hCut, hRestart, hFull] at h
  exact h

end TiltedIsing.Impl.Reference.Packet7R1
