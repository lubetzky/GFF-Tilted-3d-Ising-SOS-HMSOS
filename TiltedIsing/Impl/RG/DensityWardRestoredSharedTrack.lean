-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.WardOrdinaryGrowingHorizon
public import TiltedIsing.Impl.Reference.NativeColumnSeedLabels
public import TiltedIsing.Impl.Reference.NativeMarkedRestoredPeriodLimit

/-! # Shared ordinary and restored marked Ward rows -/

public section

namespace TiltedIsing.Impl.RG.Weak51.WardMerger

open MeasureTheory TiltedIsing.Impl.Reference Packet7R1 GMT20Parameters

/-- The ordinary labels are inherited from the centered ordinary track. The
marked labels come from the shell on the joint incoming sectors. -/
@[expose] noncomputable def wardRestoredSharedLabels
    (ordinary marked : Σ I : Fin 2 → Type, NativePositionWordLabels I) :
    ℕ → Σ I : Fin 2 → Type, NativePositionWordLabels I
  | 0 => ⟨_, nativeColumnLabels ordinary.2 marked.2⟩
  | j+1 =>
    ⟨_, nativeColumnLabels (nativePositionTrackLabels ordinary (j+1)).2
      (nativePositionShellWordLabels (wardRestoredSharedLabels ordinary marked j).2
        nativePositionLocalWordLabels)⟩

/-- Retain the signed finite Taylor contacts of the marked shell. At each
depth the ordinary input is the actual centered torus row. -/
@[expose] noncomputable def wardRestoredSharedTorusTrack
    (ordinary marked : Σ I : Fin 2 → Type, NativePositionWordLabels I)
    (D : AdaptedInfraredCutoffData) (g : ℂ)
    (u : ℝ → NativePositionWords ordinary.2) (x : ℝ → NativePositionWords marked.2) :
    ∀ j, ℝ → NativePositionWords (wardRestoredSharedLabels ordinary marked j).2
  | 0, L => nativeColumnWords ordinary.2 marked.2 (u L 0) (x L 1)
  | j+1, L =>
    let prev := wardRestoredSharedLabels ordinary marked j
    let rows := if hT : 0 < packet7InitialRadius D / 2 * L then
      haveI : Fact (0 < packet7InitialRadius D / 2 * L) := ⟨hT⟩
      haveI : Fact (0 < ((2 : ℝ)^j)⁻¹ * (packet7InitialRadius D / 2 * L)) :=
        ⟨mul_pos (by positivity) hT⟩
      nativePositionShellRowsT_withContacts prev.2 D g j L
        (wardRestoredSharedTorusTrack ordinary marked D g u x j L)
      else 0
    nativeColumnWords (nativePositionTrackLabels ordinary (j+1)).2
      (nativePositionShellWordLabels prev.2 nativePositionLocalWordLabels)
      (nativePositionTorusTrack ordinary D g 0 u (j+1) L 0) (rows 1)

/-- Restore the plane marked contacts of the same incoming joint rows, using
the signed centered plane track for the ordinary sector. -/
@[expose] noncomputable def wardRestoredSharedPlaneTrack
    (ordinary marked : Σ I : Fin 2 → Type, NativePositionWordLabels I)
    (D : AdaptedInfraredCutoffData) (g : ℂ)
    (v : NativePositionWords ordinary.2) (y : NativePositionWords marked.2) :
    ∀ j, NativePositionWords (wardRestoredSharedLabels ordinary marked j).2
  | 0 => nativeColumnWords ordinary.2 marked.2 (v 0) (y 1)
  | j+1 =>
    let prev := (wardRestoredSharedLabels ordinary marked j).2
    let V := wardRestoredSharedPlaneTrack ordinary marked D g v y j
    let contacts : ∀ m, NativePositionLocalLabel m → ℂ :=
      Fin.cases (fun _ => 0) (fun _ => nativePositionPlaneMarkedTaylorContact prev D g j V)
    nativeColumnWords (nativePositionTrackLabels ordinary (j+1)).2
      (nativePositionShellWordLabels prev nativePositionLocalWordLabels)
      (wardOrdinarySignedPlaneTrack ordinary D g v (j+1) 0)
      (nativePositionShellRowsP prev nativePositionLocalWordLabels D g j V contacts 1)

end TiltedIsing.Impl.RG.Weak51.WardMerger
