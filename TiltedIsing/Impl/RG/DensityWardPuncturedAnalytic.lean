-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.DensityWardClosure
import TiltedIsing.Impl.Reference.C3WardPuncturedTest
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Normed.Group.FunctionSeries

/-! # Normal convergence of the punctured Ward test -/

public section

open Filter MeasureTheory Metric Set
open scoped ContDiff

namespace TiltedIsing.Impl.Reference.Packet7R1

/-- The complex tail bound for two ordered Fourier profiles gives an
analytic tested UV term plus shell sum, with a convergent shell read on
the whole common disc. The profiles are fixed before the coupling. -/
theorem testedShellWardTotal_analytic_of_pairedProfiles
    {r R : ℝ} (uv : ℂ → (ℝ × ℝ) → ℂ) (S : ℂ → ℕ → (ℝ × ℝ) → ℂ)
    (hPair : ∀ (J₁ J₂ : (ℝ × ℝ) → ℂ), ContDiff ℝ ∞ J₁ → ContDiff ℝ ∞ J₂ →
      HasCompactSupport J₁ → HasCompactSupport J₂ →
      tsupport J₂ ⊆ ball (0 : ℝ × ℝ) R \ {0} →
      let uvTest g := ∫ p, (J₁ (-p) * J₂ p) * uv g p
      let shellTest j g := ∫ p, (J₁ (-p) * J₂ p) * S g j p
      AnalyticOnNhd ℂ uvTest (ball 0 r) ∧
      (∀ j, AnalyticOnNhd ℂ (shellTest j) (ball 0 r)) ∧
      ∃ B : ℝ, 0 ≤ B ∧ ∀ g ∈ ball (0 : ℂ) r,
        Summable (fun j => ‖shellTest j g‖) ∧
        ∀ H : ℕ, (∑' k : ℕ, ‖shellTest (H+k) g‖) ≤ B * decay (1/2) ^ H)
    (φ : (ℝ × ℝ) → ℝ) (hφ : ContDiff ℝ ∞ φ) (hcφ : HasCompactSupport φ)
    (hsupp : tsupport φ ⊆ ball (0 : ℝ × ℝ) R \ {0}) :
    ∃ total : ℂ → ℂ, AnalyticOnNhd ℂ total (ball 0 r) ∧
      ∀ g ∈ ball (0 : ℂ) r, HasSum (fun j => ∫ p, φ p • S g j p)
        (total g - ∫ p, φ p • uv g p) := by
  let ψ : (ℝ × ℝ) → ℂ := fun p => φ p
  have hSupport : Function.support ψ = Function.support φ := by
    ext p
    simp [ψ, Function.mem_support]
  have hTop : tsupport ψ = tsupport φ := congrArg closure hSupport
  obtain ⟨J₁, J₂, hJ₁, hJ₂, hC₁, hC₂, hSupp₂, _, _, hRead⟩ :=
    packet7C3WardFourierProfiles_of_puncturedTest isOpen_ball ψ
      (Complex.ofRealCLM.contDiff.comp hφ) (by simpa only [HasCompactSupport, hTop] using hcφ)
      (hTop.symm ▸ hsupp)
  obtain ⟨hUV, hShell, B, _, hTail⟩ := hPair J₁ J₂ hJ₁ hJ₂ hC₁ hC₂ hSupp₂
  simp only [hRead, ψ, ← Complex.real_smul] at hUV hShell hTail
  let uvTest (g : ℂ) := ∫ p, φ p • uv g p
  let shellTest (j : ℕ) (g : ℂ) := ∫ p, φ p • S g j p
  have hBoundSum : Summable (fun j : ℕ => B * decay (1/2) ^ j) :=
    (summable_geometric_of_lt_one (decay_pos _).le
      (decay_lt_one (by norm_num : (0 : ℝ) < 1/2))).mul_left B
  have hBound (j : ℕ) (g : ℂ) (hg : g ∈ ball (0 : ℂ) r) :
      ‖shellTest j g‖ ≤ B * decay (1/2) ^ j := by
    obtain ⟨hs, htail⟩ := hTail g hg
    have hj : Summable (fun k : ℕ => ‖shellTest (j+k) g‖) := by
      simpa only [add_comm j] using (summable_nat_add_iff j).mpr hs
    have hFirst : ‖shellTest j g‖ ≤ ∑' k : ℕ, ‖shellTest (j+k) g‖ := by
      simpa only [Nat.add_zero] using hj.le_tsum 0 (fun _ _ => norm_nonneg _)
    exact hFirst.trans (htail j)
  have hD : ∀ᶠ n : ℕ in atTop, DifferentiableOn ℂ
      (fun g => ∑ j ∈ Finset.range n, shellTest j g) (ball 0 r) :=
    Eventually.of_forall fun n =>
      ((Finset.range n).analyticOnNhd_fun_sum fun j _ => hShell j).differentiableOn
  have hUniform := (tendstoUniformlyOn_tsum_nat hBoundSum hBound).tendstoLocallyUniformlyOn
  have hSum := (hUniform.differentiableOn hD isOpen_ball).analyticOnNhd isOpen_ball
  refine ⟨fun g => uvTest g + ∑' j, shellTest j g, hUV.add hSum, fun g hg => ?_⟩
  rw [add_sub_cancel_left]
  exact (hTail g hg).1.of_norm.hasSum

end TiltedIsing.Impl.Reference.Packet7R1
