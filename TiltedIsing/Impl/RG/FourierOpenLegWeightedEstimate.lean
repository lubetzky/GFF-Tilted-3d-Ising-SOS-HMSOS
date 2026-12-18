-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.FourierDensityVertexPilot
public import TiltedIsing.Impl.RG.ScalarMarked
import Mathlib.Tactic

/-! # Fourier pilot: weighted open-leg multiplier estimate

The adapted Fourier pilot supplies the actual periodized density-vertex coefficients. supplies
the shell multiplier difference. This module proves the finite Fourier pairing estimate under the
corresponding weighted Fourier-mass bound. It does not identify this pairing with the full
Grassmann `(2,1)` contraction; that Wick-to-pilot dictionary remains a separate proof obligation.
-/

@[expose] public section

open TiltedIsing.Impl.Reference
open TiltedIsing.Impl.RG.Weak51
open scoped Topology FourierTransform SchwartzMap

namespace TiltedIsing.Impl.RG.Weak51

local notation "P" => ReferenceSamplingPlane

/-- The finite Fourier pairing of one open density leg against a two-source shell multiplier,
with its zero-momentum term subtracted. -/
noncomputable def packet9FourierPilotOpenLegPairing {ι : Type*}
    (S : Finset ι) (coefficient : ι → ℂ) (transfer : ι → P) (K : P → ℂ) : ℂ :=
  ∑ i ∈ S, coefficient i * (K (transfer i) - K 0)

/-- Weighted decay of the open-leg Fourier pairing from a pointwise multiplier estimate and
the weighted Fourier mass of the periodized density profile. -/
theorem packet9FourierPilotOpenLegPairing_bound_of_weightedFourierMass
    {ι : Type*} (S : Finset ι) (coefficient : ι → ℂ) (transfer : ι → P)
    (K : P → ℂ) (j : ℕ) (s A W : ℝ)
    (hA : 0 ≤ A)
    (hK : ∀ i ∈ S, ‖K (transfer i) - K 0‖ ≤
      A * (2 : ℝ) ^ (-(j : ℝ) / 128) * min 1 (‖transfer i‖ / s))
    (hmass : ∑ i ∈ S, ‖coefficient i‖ * min 1 (‖transfer i‖ / s) ≤ W) :
    ‖packet9FourierPilotOpenLegPairing S coefficient transfer K‖ ≤
      A * W * (2 : ℝ) ^ (-(j : ℝ) / 128) := by
  unfold packet9FourierPilotOpenLegPairing
  calc
    ‖∑ i ∈ S, coefficient i * (K (transfer i) - K 0)‖ ≤
        ∑ i ∈ S, ‖coefficient i * (K (transfer i) - K 0)‖ := norm_sum_le _ _
    _ ≤ ∑ i ∈ S, ‖coefficient i‖ *
        (A * (2 : ℝ) ^ (-(j : ℝ) / 128) * min 1 (‖transfer i‖ / s)) := by
      apply Finset.sum_le_sum
      intro i hi
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left (hK i hi) (norm_nonneg _)
    _ = A * (2 : ℝ) ^ (-(j : ℝ) / 128) *
        (∑ i ∈ S, ‖coefficient i‖ * min 1 (‖transfer i‖ / s)) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i hi
      ring
    _ ≤ A * (2 : ℝ) ^ (-(j : ℝ) / 128) * W := by
      exact mul_le_mul_of_nonneg_left hmass (mul_nonneg hA (by positivity))
    _ = A * W * (2 : ℝ) ^ (-(j : ℝ) / 128) := by ring

/-- The `(2,1)` pilot's actual adapted-periodized Fourier coefficients can be rewritten as the
bare profile data at every selected torus momentum transfer. -/
theorem packet9AdaptedOpenLegPairing_eq_bare
    (D : AdaptedInfraredCutoffData) {L : ℝ} (hL : 0 < L) {m : ℕ}
    (J : Fin m → Bool → 𝓢(ReferenceSamplingPlane, ℂ)) (source : Fin m) (w : ℤˣ)
    {ι : Type*} (S : Finset ι) (a d : ι → ℤ × ℤ) (K : P → ℂ) :
    packet9FourierPilotOpenLegPairing S
      (fun i => packet9AdaptedSpatialFourierAt D L J source w (a i) (d i))
      (fun i => let q := (packet7C3Parameters D).modeMomentum L (d i) -
        (packet7C3Parameters D).modeMomentum L (a i)
        (WithLp.toLp 2 ![q.1, q.2] : P)) K =
    packet9FourierPilotOpenLegPairing S
      (fun i => packet9BareProfileFourier J (fun _ => 1) source w
        ((packet7C3Parameters D).modeMomentum L (d i) -
          (packet7C3Parameters D).modeMomentum L (a i)))
      (fun i => let q := (packet7C3Parameters D).modeMomentum L (d i) -
        (packet7C3Parameters D).modeMomentum L (a i)
        (WithLp.toLp 2 ![q.1, q.2] : P)) K := by
  unfold packet9FourierPilotOpenLegPairing
  apply Finset.sum_congr rfl
  intro i hi
  change packet9AdaptedSpatialFourierAt D L J source w (a i) (d i) *
      (K (WithLp.toLp 2 ![((packet7C3Parameters D).modeMomentum L (d i) -
        (packet7C3Parameters D).modeMomentum L (a i)).1,
          ((packet7C3Parameters D).modeMomentum L (d i) -
        (packet7C3Parameters D).modeMomentum L (a i)).2] : P) - K 0) =
    packet9BareProfileFourier J (fun _ => 1) source w
        ((packet7C3Parameters D).modeMomentum L (d i) -
          (packet7C3Parameters D).modeMomentum L (a i)) *
      (K (WithLp.toLp 2 ![((packet7C3Parameters D).modeMomentum L (d i) -
        (packet7C3Parameters D).modeMomentum L (a i)).1,
          ((packet7C3Parameters D).modeMomentum L (d i) -
        (packet7C3Parameters D).modeMomentum L (a i)).2] : P) - K 0)
  rw [packet9AdaptedSpatialFourierAt_eq_bare D hL J source w (a i) (d i)]

/-- Conditional open-leg estimate for the two-source scalar multiplier. The remaining input
`hmass` is the profile's weighted Fourier-mass estimate for the finite adapted mode list. -/
theorem packet9ScalarMarkedOpenLegPairing_bound_of_weightedFourierMass
    {ι : Type*} (S : Finset ι) (coefficient : ι → ℂ) (transfer : ι → P)
    (L : Packet9ScalarGroups 1 (ℤ × ℤ)) (V : Packet9ScalarGroups 1 P)
    (j : ℕ) (s A W : ℝ) (hA : 0 ≤ A)
    (hK : ∀ i ∈ S, ‖packet9ScalarMarkedGroupsMultiplier L V (transfer i) -
      packet9ScalarMarkedGroupsMultiplier L V 0‖ ≤
        A * (2 : ℝ) ^ (-(j : ℝ) / 128) * min 1 (‖transfer i‖ / s))
    (hmass : ∑ i ∈ S, ‖coefficient i‖ * min 1 (‖transfer i‖ / s) ≤ W) :
    ‖packet9FourierPilotOpenLegPairing S coefficient transfer
      (packet9ScalarMarkedGroupsMultiplier L V)‖ ≤
        A * W * (2 : ℝ) ^ (-(j : ℝ) / 128) :=
  packet9FourierPilotOpenLegPairing_bound_of_weightedFourierMass
    S coefficient transfer (packet9ScalarMarkedGroupsMultiplier L V) j s A W hA hK hmass

end TiltedIsing.Impl.RG.Weak51
