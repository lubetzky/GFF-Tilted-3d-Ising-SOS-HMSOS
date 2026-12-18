-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.PlanePrescribedDilation
public import TiltedIsing.Impl.Reference.PositionPlaneTrack
import Mathlib.Tactic

/-! # The common labelled plane recursion at prescribed shell entries -/

public section

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG

/-- The actual plane placement and pin at a supplied incoming ratio.
The ratio enters only through the shell covariance. -/
@[expose] noncomputable def nativePositionShellGeometryPAtRatio
    (D : AdaptedInfraredCutoffData) (j : ℕ) (z : ℂ) : NativePositionShellGeometry :=
  { nativePositionShellGeometryP D 0 j with
    covariance := nativeSquarePlanarPlacementCovarianceAtRatio D z j }

/-- A shell entry supplies the incoming ratio, outgoing divisor and local
contact amplitudes. All receiving coefficients use the same labelled
carry, Wick and trim operations as the generated plane run. -/
@[expose] noncomputable def nativePositionPlanePrescribedTrack
    (base : Σ I : Fin 2 → Type, NativePositionWordLabels I)
    (D : AdaptedInfraredCutoffData) (j₀ : ℕ) (seed : NativePositionWords base.2)
    (entry : ℕ → ℂ × ℂ × (∀ m, NativePositionLocalLabel m → ℂ)) :
    ∀ j, NativePositionWords (nativePositionTrackLabels base j).2
  | 0 => seed
  | j+1 => nativePositionShellCoefficients (nativePositionTrackLabels base j).2 nativePositionLocalWordLabels
      (nativePositionShellGeometryPAtRatio D (j₀+j) (entry j).1) nativePositionTrimGeometryP
      (1 + (entry j).1) (entry j).2.1 (nativePositionPlanePrescribedTrack base D j₀ seed entry j)
      (nativePositionContactAtoms nativePositionLocalWordLabels (entry j).2.2)

/-- The generated ratios, outgoing divisors and prescribed contacts
specialize the common recursion to the actual plane track. -/
theorem nativePositionPlanePrescribedTrack_eq_native
    (base : Σ I : Fin 2 → Type, NativePositionWordLabels I)
    (D : AdaptedInfraredCutoffData) (g : ℂ) (w : ℤˣ) (j₀ : ℕ)
    (seed : NativePositionWords base.2) (j : ℕ) :
    nativePositionPlanePrescribedTrack base D j₀ seed
        (fun k => (nativeStepRatio D g (j₀+k), nativeDivisor D g (j₀+k+1),
          nativePositionPrescribedContacts D g w (j₀+k+1))) j =
      nativePositionPlaneTrack base D g w j₀ seed j := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [nativePositionPlanePrescribedTrack, nativePositionPlaneTrack, ih]
    rfl

/-- A fixed output coefficient through depth `n` uses only its first
`n` shell entries. This identifies the portion before a changed shell
in a chronological replacement. -/
theorem nativePositionPlanePrescribedTrack_congr_prefix
    (base : Σ I : Fin 2 → Type, NativePositionWordLabels I)
    (D : AdaptedInfraredCutoffData) (j₀ : ℕ) (seed : NativePositionWords base.2)
    (entry entry' : ℕ → ℂ × ℂ × (∀ m, NativePositionLocalLabel m → ℂ))
    (n : ℕ) (h : ∀ k < n, entry k = entry' k) :
    nativePositionPlanePrescribedTrack base D j₀ seed entry n =
      nativePositionPlanePrescribedTrack base D j₀ seed entry' n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [nativePositionPlanePrescribedTrack, nativePositionPlanePrescribedTrack,
      h n (Nat.lt_succ_self _), ih (fun k hk => h k (hk.trans (Nat.lt_succ_self _)))]

/-- On the common labelled recursion, first replace the boundary and then
each shell entry in chronological order. The signed identity holds for
every scalar test of the fixed output rows. -/
theorem nativePositionPlanePrescribedTrack_sub_eq_telescope
    (base : Σ I : Fin 2 → Type, NativePositionWordLabels I)
    (D : AdaptedInfraredCutoffData) (j₀ : ℕ) (U V : NativePositionWords base.2)
    (entry entry' : ℕ → ℂ × ℂ × (∀ m, NativePositionLocalLabel m → ℂ))
    (n : ℕ) (observe : NativePositionWords (nativePositionTrackLabels base n).2 → ℂ) :
    let old := observe (nativePositionPlanePrescribedTrack base D j₀ U entry n)
    let new := observe (nativePositionPlanePrescribedTrack base D j₀ V entry' n)
    let mixed (h : ℕ) := observe (nativePositionPlanePrescribedTrack base D j₀ V
      (fun k => if k < h then entry' k else entry k) n)
    new - old = (mixed 0 - old) +
      ∑ h ∈ Finset.range n, (mixed (h+1) - mixed h) := by
  intro old new mixed
  have hEnd : mixed n = new := by
    apply congrArg observe
    apply nativePositionPlanePrescribedTrack_congr_prefix
    intro k hk
    exact if_pos hk
  rw [Finset.sum_range_sub mixed, hEnd]
  ring

end TiltedIsing.Impl.Reference.Packet7R1
