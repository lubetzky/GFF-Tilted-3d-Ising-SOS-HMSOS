-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.DensityWardSelectedTestedData
public import TiltedIsing.Impl.Reference.C3WardDressedStep
import TiltedIsing.Impl.Reference.C3WardEven

public section

open Filter Metric Set
open scoped BigOperators Topology

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG GMT20Parameters TwoBlock

/-- A common complex half-rate terminal estimate supplies the finite-period
shell convolution bound. The shell limit and its analytic dependence
come from the same two adjacent guarded terminal reads. -/
theorem testedWardComplexShell_of_adjacentHalfRateTerminals
    (D : AdaptedInfraredCutoffData) (w₁ w₂ : ℤˣ)
    (J₁ J₂ : (ℝ × ℝ) → ℂ) (r M : ℝ) (hM : 0 ≤ M)
    (terminal : ℕ → ℂ → ℂ) :
    let P := packet7C3Parameters D
    let c := packet7InitialRadius D
    let V g := gmt20NativePotential P packet7C3UVProfile c packet7Gaussian g
    let a₁ L := packet7C3WardPeriodizedFourier D L J₁
    let a₂ L := packet7C3WardPeriodizedFourier D L J₂
    let A g L := packet7C3WardAbsorbedMarks D g L w₁ w₂ (a₁ L) (a₂ L)
    let S L j g := packet7C3WardTestedShellScalar D g L w₁ w₂ (a₁ L) (a₂ L) j
    let U L j g := packet7C3WardTestedTerminalScalar D g L w₁ w₂ (a₁ L) (a₂ L) j
    let shell j g := terminal j g - terminal (j+1) g
    (∀ g ∈ ball (0 : ℂ) r, ∀ j, ∀ᶠ L : ℝ in atTop,
      ‖P.scalarRatio (limitLocalValues c (V g j))‖ < 1 ∧
      scalarPart (V g j L) = 0 ∧
      scalarPart (packet7C3WardAbsorbedWeight D g L j (A g L j)).ordinary ≠ 0 ∧
      scalarPart (packet7C3IntegrateMarks (packet7C3RetainedCovariance D L j)
        (V g j L) (A g L j)).ordinary ≠ 0) →
    (∀ g ∈ ball (0 : ℂ) r, ∀ j,
      Tendsto (fun L => U L j g) atTop (𝓝 (terminal j g))) →
    (∀ g ∈ ball (0 : ℂ) r, ∀ j, ∀ᶠ L in atTop, ‖U L j g‖ ≤ M * decay (1/2)^j) →
    (∀ j, AnalyticOnNhd ℂ (terminal j) (ball 0 r)) →
    (∀ g ∈ ball (0 : ℂ) r, ∀ j, Tendsto (fun L => S L j g) atTop (𝓝 (shell j g))) ∧
    (∀ g ∈ ball (0 : ℂ) r, ∀ j, ∀ᶠ L in atTop,
      ‖S L j g‖ ≤ (2*M) * ∑ k ∈ Finset.range (j+1), decay (1/2)^(j-k) * decay (1/2)^(2*k)) ∧
    (∀ j, AnalyticOnNhd ℂ (shell j) (ball 0 r)) := by
  intro P c V a₁ a₂ A S U shell hGuard hLimit hBound hAnalytic
  have hDiff g (hg : g ∈ ball (0 : ℂ) r) (j : ℕ) :
      ∀ᶠ L in atTop, S L j g = U L j g - U L (j+1) g := by
    filter_upwards [hGuard g hg j, hGuard g hg (j+1), eventually_gt_atTop (0 : ℝ)] with L hj hj' hL
    have hStep : U L j g = S L j g + U L (j+1) g :=
      packet7C3WardTestedTerminal_step_of_even_and_guards D g L hL w₁ w₂ (a₁ L) (a₂ L) j
        hj.1 hj.2.1 (packet7C3WardEvenIncomings D g L w₁ w₂ (a₁ L) (a₂ L) j)
        hj.2.2.1 hj.2.2.2 hj'.2.2.2
    rw [hStep, add_sub_cancel_right]
  refine ⟨fun g hg j => ((hLimit g hg j).sub (hLimit g hg (j+1))).congr'
    ((hDiff g hg j).mono fun _ h => h.symm), ?_, fun j => (hAnalytic j).sub (hAnalytic (j+1))⟩
  intro g hg j
  filter_upwards [hDiff g hg j, hBound g hg j, hBound g hg (j+1)] with L hS hj hj'
  let q := decay (1/2)
  have hq : 0 ≤ q := (decay_pos _).le
  have hq₁ : q ≤ 1 := (decay_lt_one (by norm_num)).le
  have hPow : q^(j+1) ≤ q^j := by
    rw [pow_succ]
    exact mul_le_of_le_one_right (pow_nonneg hq _) hq₁
  have hSum : q^j ≤ ∑ k ∈ Finset.range (j+1), q^(j-k) * q^(2*k) := by
    have h := Finset.single_le_sum
      (f := fun k : ℕ => q^(j-k) * q^(2*k))
      (fun k _ => mul_nonneg (pow_nonneg hq _) (pow_nonneg hq _))
      (Finset.mem_range.mpr (Nat.zero_lt_succ j))
    simpa only [Nat.sub_zero, Nat.mul_zero, pow_zero, mul_one] using h
  rw [hS]
  calc
    _ ≤ ‖U L j g‖ + ‖U L (j+1) g‖ := norm_sub_le _ _
    _ ≤ M * q^j + M * q^(j+1) := add_le_add hj hj'
    _ ≤ M * q^j + M * q^j := add_le_add le_rfl (mul_le_mul_of_nonneg_left hPow hM)
    _ = (2*M) * q^j := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hSum (by positivity)

/-- The analytic complex tested shell limits have the absolute half-rate
tail and telescope to the initial tested terminal limit. -/
theorem testedWardComplexShellSum_of_adjacentHalfRateTerminals
    (D : AdaptedInfraredCutoffData) (w₁ w₂ : ℤˣ)
    (J₁ J₂ : (ℝ × ℝ) → ℂ) (r M : ℝ) (hM : 0 ≤ M)
    (terminal : ℕ → ℂ → ℂ) :
    let P := packet7C3Parameters D
    let c := packet7InitialRadius D
    let V g := gmt20NativePotential P packet7C3UVProfile c packet7Gaussian g
    let a₁ L := packet7C3WardPeriodizedFourier D L J₁
    let a₂ L := packet7C3WardPeriodizedFourier D L J₂
    let A g L := packet7C3WardAbsorbedMarks D g L w₁ w₂ (a₁ L) (a₂ L)
    let S L j g := packet7C3WardTestedShellScalar D g L w₁ w₂ (a₁ L) (a₂ L) j
    let U L j g := packet7C3WardTestedTerminalScalar D g L w₁ w₂ (a₁ L) (a₂ L) j
    let shell j g := terminal j g - terminal (j+1) g
    (∀ g ∈ ball (0 : ℂ) r, ∀ j, ∀ᶠ L : ℝ in atTop,
      ‖P.scalarRatio (limitLocalValues c (V g j))‖ < 1 ∧
      scalarPart (V g j L) = 0 ∧
      scalarPart (packet7C3WardAbsorbedWeight D g L j (A g L j)).ordinary ≠ 0 ∧
      scalarPart (packet7C3IntegrateMarks (packet7C3RetainedCovariance D L j)
        (V g j L) (A g L j)).ordinary ≠ 0) →
    (∀ g ∈ ball (0 : ℂ) r, ∀ j,
      Tendsto (fun L => U L j g) atTop (𝓝 (terminal j g))) →
    (∀ g ∈ ball (0 : ℂ) r, ∀ j, ∀ᶠ L in atTop, ‖U L j g‖ ≤ M * decay (1/2)^j) →
    (∀ j, AnalyticOnNhd ℂ (terminal j) (ball 0 r)) →
    (∀ g ∈ ball (0 : ℂ) r, ∀ j, Tendsto (fun L => S L j g) atTop (𝓝 (shell j g))) ∧
    (∀ j, AnalyticOnNhd ℂ (shell j) (ball 0 r)) ∧
    ∃ B : ℝ, 0 ≤ B ∧ ∀ g ∈ ball (0 : ℂ) r,
      Summable (fun j => ‖shell j g‖) ∧
      (∀ H : ℕ, (∑' k : ℕ, ‖shell (H+k) g‖) ≤ B * decay (1/2)^H) ∧
      HasSum (fun j => shell j g) (terminal 0 g) := by
  intro P c V a₁ a₂ A S U shell hGuard hLimit hBound hAnalytic
  obtain ⟨hShell, hPrice, hShellAnalytic⟩ :=
    testedWardComplexShell_of_adjacentHalfRateTerminals
      D w₁ w₂ J₁ J₂ r M hM terminal hGuard hLimit hBound hAnalytic
  obtain ⟨B, hB, hTail⟩ :=
    testedWardTail_of_shellConvolutionLimits (mul_nonneg (by norm_num) hM) shell S hShell hPrice
  refine ⟨hShell, hShellAnalytic, B, hB, fun g hg => ?_⟩
  obtain ⟨hSum, hAbsTail⟩ := hTail g hg
  refine ⟨hSum, hAbsTail, (hasSum_iff_tendsto_nat_of_summable_norm hSum).2 ?_⟩
  have hFinite (H : ℕ) : (∑ j ∈ Finset.range H, shell j g) =
      terminal 0 g - terminal H g := by
    induction H with
    | zero => simp
    | succ H ih =>
      rw [Finset.sum_range_succ, ih]
      dsimp only [shell]
      abel
  have hDecay : Tendsto (fun H : ℕ => M * decay (1/2)^H) atTop (𝓝 0) := by
    simpa only [mul_zero] using (tendsto_pow_atTop_nhds_zero_of_lt_one
      (decay_pos (1/2)).le (decay_lt_one (by norm_num : 0 < (1/2 : ℝ)))).const_mul M
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  refine squeeze_zero (fun _ => norm_nonneg _) (fun H => ?_) hDecay
  rw [hFinite, sub_sub_cancel_left, norm_neg]
  exact le_of_tendsto (hLimit g hg H).norm (hBound g hg H)

end TiltedIsing.Impl.Reference.Packet7R1
