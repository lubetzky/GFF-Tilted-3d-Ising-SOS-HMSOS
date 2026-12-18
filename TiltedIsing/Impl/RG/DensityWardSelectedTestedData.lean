-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.DensityWardPuncturedAnalytic
public import TiltedIsing.Impl.RG.DensityWardSelectedPrefactor
public import TiltedIsing.Impl.Reference.ContinuumSelectedParameters
import TiltedIsing.Impl.Reference.Geometric

/-! # Tested Ward continuation on the selected chart disc -/

public section

open Filter MeasureTheory Metric
open scoped Topology
open scoped ContDiff

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Packet3 TiltedIsing.Impl.RG.Weak51 GMT20Parameters

/-- A common finite-period bound on the tested shells passes to their
plane limits and supplies the absolute half-rate tail on the disc. -/
theorem testedWardTail_of_shellConvolutionLimits
    {r C : ℝ} (hC : 0 ≤ C) (shell : ℕ → ℂ → ℂ) (shellL : ℝ → ℕ → ℂ → ℂ)
    (hLimit : ∀ g ∈ ball (0 : ℂ) r, ∀ j, Tendsto (fun L => shellL L j g) atTop (𝓝 (shell j g)))
    (hPrice : ∀ g ∈ ball (0 : ℂ) r, ∀ j, ∀ᶠ L in atTop,
      ‖shellL L j g‖ ≤ C * ∑ k ∈ Finset.range (j+1), decay (1/2) ^ (j-k) * decay (1/2) ^ (2*k)) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ g ∈ ball (0 : ℂ) r,
      Summable (fun j => ‖shell j g‖) ∧
      ∀ H : ℕ, (∑' k : ℕ, ‖shell (H+k) g‖) ≤ B * decay (1/2) ^ H := by
  let a := decay (1/2)
  have ha : 0 < a := decay_pos _
  have ha₁ : a < 1 := decay_lt_one (by norm_num)
  let K := C * (1 / (1-a))
  have hK : 0 ≤ K := mul_nonneg hC (div_nonneg zero_le_one (sub_nonneg.mpr ha₁.le))
  refine ⟨K * (1-a)⁻¹, mul_nonneg hK (inv_nonneg.mpr (sub_nonneg.mpr ha₁.le)), ?_⟩
  intro g hg
  have hGeom := summable_geometric_of_lt_one ha.le ha₁
  have hBound (j : ℕ) : ‖shell j g‖ ≤ K * a^j := by
    have hPrice' := le_of_tendsto (hLimit g hg j).norm (hPrice g hg j)
    refine hPrice'.trans ?_
    change C * (∑ k ∈ Finset.range (j+1), a^(j-k) * a^(2*k)) ≤ K * a^j
    have hFactor : (∑ k ∈ Finset.range (j+1), a^(j-k) * a^(2*k)) =
        a^j * ∑ k ∈ Finset.range (j+1), a^k := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro k hk
      rw [← pow_add, ← pow_add]
      congr 1
      have hk' := Nat.le_of_lt_succ (Finset.mem_range.mp hk)
      omega
    rw [hFactor]
    calc
      _ ≤ C * (a^j * (1 / (1-a))) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left (sum_range_pow_le ha.le ha₁ _) (pow_nonneg ha.le _)) hC
      _ = _ := by dsimp [K]; ring
  have hSummable := (hGeom.mul_left K).of_nonneg_of_le (fun j => norm_nonneg (shell j g)) hBound
  refine ⟨hSummable, fun H => ?_⟩
  have hShift : Summable (fun k => ‖shell (H+k) g‖) := by
    simpa only [add_comm] using (summable_nat_add_iff H).mpr hSummable
  refine (hShift.tsum_le_tsum
    (fun k => by simpa only [pow_add, mul_assoc] using hBound (H+k))
    (hGeom.mul_left (K * a^H))).trans_eq ?_
  rw [tsum_mul_left, tsum_geometric_of_lt_one ha.le ha₁]
  ring

/-- On the common selected disc, the two profile estimates supply the
holomorphic tests for the scalar-column Ward closure. The right-hand
side is the calibrated equal-label Ward multiplier. -/
theorem selectedWardTestedData_of_pairedProfiles
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {x : ℝ // 0 < x}}
    (P : VacuumPacketOneMember W support s b) :
    ∃ d > (0 : ℝ), ∀ (i : W.weights × DressedSourceParameter s.val b)
      (Q : GMT20WardTorusParameters) (w : ℤˣ),
    let D := packet7C3SelectedChart P i
    ∃ A : ℂ → (ℝ × ℝ) → ℂ,
      (∀ g ∈ ball (0 : ℂ) d, Continuous (A g) ∧ A g 0 ≠ 0) ∧
      ∀ {r R : ℝ}, r ≤ d →
        ∀ (uv : ℂ → (ℝ × ℝ) → ℂ) (S : ℂ → ℕ → (ℝ × ℝ) → ℂ),
        (∀ (J₁ J₂ : (ℝ × ℝ) → ℂ), ContDiff ℝ ∞ J₁ → ContDiff ℝ ∞ J₂ →
          HasCompactSupport J₁ → HasCompactSupport J₂ →
          tsupport J₂ ⊆ ball (0 : ℝ × ℝ) R \ {0} →
          let uvTest g := ∫ p, (J₁ (-p) * J₂ p) * uv g p
          let shellTest j g := ∫ p, (J₁ (-p) * J₂ p) * S g j p
          AnalyticOnNhd ℂ uvTest (ball 0 r) ∧
          (∀ j, AnalyticOnNhd ℂ (shellTest j) (ball 0 r)) ∧
          ∃ B : ℝ, 0 ≤ B ∧ ∀ g ∈ ball (0 : ℂ) r,
            Summable (fun j => ‖shellTest j g‖) ∧
            ∀ H : ℕ, (∑' k : ℕ, ‖shellTest (H+k) g‖) ≤ B * decay (1/2) ^ H) →
        ∀ (φ : (ℝ × ℝ) → ℝ), ContDiff ℝ ∞ φ → HasCompactSupport φ →
          tsupport φ ⊆ ball (0 : ℝ × ℝ) R \ {0} →
          let χ : ℝ := ((w : ℤˣ) : ℤ)
          let ward g := ∫ p, φ p • (A g p * (star (canonicalWardSymbol χ p) / canonicalWardSymbol χ p))
          (∀ g, ward g = packet7C3WardTestedPlaneValue D Q w w (fun p => (φ p : ℂ)) g) ∧
          ∃ total : ℂ → ℂ, AnalyticOnNhd ℂ total (ball 0 r) ∧
            (∀ g ∈ ball (0 : ℂ) r, HasSum (fun j => ∫ p, φ p • S g j p)
              (total g - ∫ p, φ p • uv g p)) ∧
            AnalyticOnNhd ℂ ward (ball 0 r) := by
  obtain ⟨d, hd, hPrefactor⟩ := selectedTestedWardCanonicalPrefactor P
  refine ⟨d, hd, fun i Q w => ?_⟩
  obtain ⟨A, hA, hWard⟩ := hPrefactor i Q w
  refine ⟨A, hA, ?_⟩
  intro r R hr uv S hPair φ hφ hCompact hSupport
  obtain ⟨hEq, hAnalytic⟩ := hWard φ hφ.continuous hCompact
  obtain ⟨total, hTotal, hSum⟩ :=
    testedShellWardTotal_analytic_of_pairedProfiles uv S hPair φ hφ hCompact hSupport
  exact ⟨hEq, total, hTotal, hSum, hAnalytic.mono (ball_subset_ball hr)⟩

end TiltedIsing.Impl.Reference.Packet7R1
