-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CoefficientRgPhysicalSourceSelectedRootMoment
import TiltedIsing.Impl.RG.CoefficientRgPhysicalSourceHistoryRootMoment
import Mathlib.Tactic

/-! # The common marked mass for the contracted and sampled differences -/

public section

namespace TiltedIsing.Impl.RG

/-- The retained sampling row consumes only the spatial reserve of the
same marked endpoint used for the contracted difference. Its charge uses
the lattice displacement in the cutoff kernel (the proof of Lemma 5.30 [`lem:source-endpoints-localization`]). -/
theorem sourceRGRetainedHistory_sampleMoment_of_rootMass
    {Y : Type*} {n : ℕ} (y : Y → Fin n → ℤ × ℤ) (slot : Fin n)
    (source : ℤ × ℤ) (κ : ℝ) {s b M : ℝ} (hs : 0 < s) (hb : 0 < b)
    (E : Y → ℂ) :
    let mass (t : Y) := ‖E t‖ * jetPositionWeight (κ + b * Real.sqrt (Real.sqrt 2))
      s (Fin.cons source (y t))
    let sample (t : Y) := (‖E t‖ * jetPositionWeight κ s (Fin.cons source (y t))) *
      (s * ‖rgIntegerDisplacement (y t slot - source)‖)
    Summable mass → (∑' t, mass t) ≤ M →
    Summable sample ∧ (∑' t, sample t) ≤ (2 / b ^ 2) * M := by
  intro mass sample hMass hM
  obtain ⟨hSum, hBound⟩ := jetPositionWeight_markedRootMoment_tsum_le
    y slot source κ hs hb hs.le zero_le_one (by rw [one_mul]) (fun t => ‖E t‖)
    (fun _ => norm_nonneg _) hMass hM
  have hp (t : Y) :
      sample t ≤ (‖E t‖ * jetPositionWeight κ s (Fin.cons source (y t))) *
        (s * ‖jetShellSite (y t slot) - jetShellSite source‖) :=
    mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (norm_rgIntegerDisplacement_sub_le_jetShellSite _ _) hs.le)
      (mul_nonneg (norm_nonneg _) (Real.exp_nonneg _))
  have hSample := hSum.of_nonneg_of_le
    (fun t => mul_nonneg (mul_nonneg (norm_nonneg (E t)) (Real.exp_nonneg _))
      (mul_nonneg hs.le (norm_nonneg _))) hp
  refine ⟨hSample, (hSample.tsum_le_tsum hp hSum).trans ?_⟩
  simpa only [one_mul] using hBound

end TiltedIsing.Impl.RG
