-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.C3WardLabelledWeight
public import TiltedIsing.Impl.RG.SignedReferenceShells
import Mathlib.Tactic

/-! # The normalized tested density is a signed-reference source insertion -/

@[expose] public section

namespace TiltedIsing.Impl.Reference

open TiltedIsing.Impl.RG GMT20Parameters TwoBlock

/-- At every finite UV cutoff, the tested C.3 density with a periodized
Fourier profile is exactly the corresponding source insertion of the
signed-reference recursion, divided by that chirality's initial
outgoing density. -/
theorem packet7C3WardTestedDensity_eq_normalizedProfileInsertion
    (G : AdaptedInfraredCutoffData) (g : ℂ) (L : ℝ) (hL : 0 < L)
    (N : ℤ) (ω : ℤˣ) (Jhat : ℝ × ℝ → ℂ) :
    packet7C3WardTestedDensity G g L N ω
        (packet7C3WardPeriodizedFourier G L Jhat) =
      (packet7C3WardInitialDensity G g ω)⁻¹ •
        gmt20NativeProfileInsertion (packet7C3Parameters G) packet7C3UVProfile L N
          (fun w q => if w = ω then Jhat q else 0) := by
  classical
  let P := packet7C3Parameters G
  let b := gmt20NativeUVRadius N
  let A := irModes b L
  let χ := packet7C3UVProfile.cutoff P L N
  have hZ : P.Z = 1 := by
    dsimp [P]
    exact packet7C3_bareField_eq_one G
  have hmomentum (a d : ℤ × ℤ) :
      P.modeMomentum L d - P.modeMomentum L a = P.chart (packet7C3WardPeriodicMode L (d-a)) := by
    apply Prod.ext
    · simp [GMT20Parameters.modeMomentum, GMT20Parameters.chart, GMT20Parameters.adaptedMode,
        packet7C3WardPeriodicMode]
      push_cast
      ring
    · simp [GMT20Parameters.modeMomentum, GMT20Parameters.chart, GMT20Parameters.adaptedMode,
        packet7C3WardPeriodicMode]
      push_cast
      ring
  rw [packet7C3WardTestedDensity_periodizedFourier G g L hL N ω Jhat]
  unfold gmt20NativeProfileInsertion
  have hZ' : (packet7C3Parameters G).Z = 1 := hZ
  rw [hZ']
  refine congrArg (fun z : Alg (irDim b L) =>
    (packet7C3WardInitialDensity G g ω)⁻¹ • z) ?_
  unfold packet7C3WardDensityMode packet7C3WardTransferSet
  simp only [Finset.smul_sum, Finset.sum_smul]
  rw [Finset.sum_comm (s := (A.product A).image
    (fun p : (ℤ × ℤ) × (ℤ × ℤ) => p.2 - p.1)) (t := A)]
  refine Finset.sum_congr rfl fun a ha => ?_
  rw [Finset.sum_comm (s := (A.product A).image
    (fun p : (ℤ × ℤ) × (ℤ × ℤ) => p.2 - p.1)) (t := A)]
  refine Finset.sum_congr rfl fun d hd => ?_
  have hmem : d - a ∈ (A.product A).image (fun p : (ℤ × ℤ) × (ℤ × ℤ) => p.2 - p.1) :=
    Finset.mem_image.mpr ⟨(a,d), Finset.mem_product.mpr ⟨ha,hd⟩, rfl⟩
  rw [Finset.sum_eq_single_of_mem (d-a) hmem]
  · simp only [ite_true, if_pos rfl, one_smul]
    rw [hmomentum]
    rw [Finset.sum_eq_single_of_mem ω (Finset.mem_univ ω)]
    · simp only [Finset.mem_univ, if_pos rfl]
      by_cases haχ : packet7C3UVProfile.cutoff (packet7C3Parameters G) L N a = 0
      · by_cases hdχ : packet7C3UVProfile.cutoff (packet7C3Parameters G) L N d = 0
        · simp [haχ, hdχ]
        · simp [haχ, hdχ]
      · by_cases hdχ : packet7C3UVProfile.cutoff (packet7C3Parameters G) L N d = 0
        · simp [haχ, hdχ]
        · simp [haχ, hdχ]
          rw [smul_comm]
    · intro w hw hwω
      simp [hwω]
  · intro k hk hne
    have hkdiff : d - a ≠ k := fun heq => hne heq.symm
    simp [hkdiff]

end TiltedIsing.Impl.Reference
