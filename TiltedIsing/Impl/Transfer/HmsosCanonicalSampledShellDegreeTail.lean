-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.HmsosCanonicalSampledShellPeriodizedRunning
import Mathlib.Tactic

/-! # Degree reserve for the planar inputs of the sampled shell -/

public section

namespace TiltedIsing.Impl.Transfer

open RG Lozenge

set_option backward.isDefEq.respectTransparency false in
/-- Changing the degree weight of the actual running child multiplies
the complete signed word by the corresponding degree power. This
identity also holds for the signed periodization: every lift in a
fibre has the same complete degree. -/
theorem hmsosSampledShell_periodizedRunning_reweight
    [LinearOrder FieldOccurrence]
    (D : AdaptedInfraredCutoffData) (shells : SourceRGNormalizedShells)
    (H : JetKernelPrescribedHistory) (V₀ : JetKernel D.shell.p)
    (kernel : Finset FieldOccurrence → CoefficientRgFirstStepPlanarMultiIndex → ℂ)
    (j : ℕ) {E : Finset CoefficientRgEdge} (A : CoefficientRgFiniteSource E)
    (Γ : AddSubgroup (ℤ × ℤ)) (ρ η : ℝ)
    (χ : (Σ f : {n : ℕ // 2 ≤ n}, Fin f.val → JetLeg × (ℤ × ℤ)) → ℂ) :
    let project := hmsosSampledShell_projectRunningWord Γ
    let P (r : ℝ) (q : Σ f : {n : ℕ // 2 ≤ n}, Fin f.val → JetLeg × ((ℤ × ℤ) ⧸ Γ)) :=
      ∑' z : project ⁻¹' {q}, χ z.val *
        hmsosSampledShell_runningChild D shells H V₀ kernel j z.val.1.val r A z.val.2
    ∀ q, P (η * ρ) q = (η : ℂ) ^ q.1.val * P ρ q := by
  intro project P q
  rw [show P (η * ρ) q = ∑' z : project ⁻¹' {q}, χ z.val *
      hmsosSampledShell_runningChild D shells H V₀ kernel j z.val.1.val (η * ρ) A z.val.2 from rfl,
    show P ρ q = ∑' z : project ⁻¹' {q}, χ z.val *
      hmsosSampledShell_runningChild D shells H V₀ kernel j z.val.1.val ρ A z.val.2 from rfl,
    ← tsum_mul_left]
  apply tsum_congr
  intro z
  have hq : project z.val = q := z.property
  have hf : z.val.1.val = q.1.val := congrArg (fun w => w.1.val) hq
  rw [← hf]
  simp only [hmsosSampledShell_runningChild, mul_pow, mul_div_assoc, Complex.ofReal_mul,
    Complex.ofReal_pow]
  ring

/-- The degree above the finite Fourier input cutoff costs the degree
reserve before the next contraction, even when an internal line could
contract some of those legs. The complete signed lift sum is weighted
at the smaller degree weight (the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]). -/
theorem hmsosSampledShell_periodizedRunning_degreeTail_le
    [LinearOrder FieldOccurrence]
    (D : AdaptedInfraredCutoffData) (shells : SourceRGNormalizedShells)
    (H : JetKernelPrescribedHistory) (V₀ : JetKernel D.shell.p)
    (kernel : Finset FieldOccurrence → CoefficientRgFirstStepPlanarMultiIndex → ℂ)
    (j : ℕ) {E : Finset CoefficientRgEdge} (A : CoefficientRgFiniteSource E)
    (Γ : AddSubgroup (ℤ × ℤ)) (ρ κ : ℝ) {η : ℝ} (hη : 0 ≤ η) (hη₁ : η ≤ 1)
    (χ : (Σ f : {n : ℕ // 2 ≤ n}, Fin f.val → JetLeg × (ℤ × ℤ)) → ℂ) (d : ℕ) :
    let Y := Σ f : {n : ℕ // 2 ≤ n}, Fin f.val → JetLeg × ((ℤ × ℤ) ⧸ Γ)
    let project := hmsosSampledShell_projectRunningWord Γ
    let P (r : ℝ) (q : Y) := ∑' z : project ⁻¹' {q}, χ z.val *
      hmsosSampledShell_runningChild D shells H V₀ kernel j z.val.1.val r A z.val.2
    let W (q : Y) := finiteVolumeJetBBFPositionWeight Γ κ (infraredScale D.shell j)
      (fun i => (q.2 i).2)
    let tail (q : Y) := if 2 * d < q.1.val then W q * ‖P (η * ρ) q‖ else 0
    Summable (fun q => W q * ‖P ρ q‖) →
    Summable tail ∧ (∑' q, tail q) ≤ η ^ (2 * d + 1) * ∑' q, W q * ‖P ρ q‖ := by
  intro Y project P W tail hP
  have hW (q : Y) : 0 ≤ W q := (Real.exp_pos _).le
  have htail (q : Y) : 0 ≤ tail q := by
    dsimp only [tail]
    split_ifs
    · exact mul_nonneg (hW q) (norm_nonneg _)
    · exact le_rfl
  have hle (q : Y) : tail q ≤ η ^ (2 * d + 1) * (W q * ‖P ρ q‖) := by
    dsimp only [tail]
    split_ifs with hq
    · have he : P (η * ρ) q = (η : ℂ) ^ q.1.val * P ρ q :=
        hmsosSampledShell_periodizedRunning_reweight D shells H V₀ kernel j A Γ ρ η χ q
      rw [he, norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hη, mul_left_comm]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one hη hη₁ (by omega))
        (mul_nonneg (hW q) (norm_nonneg _))
    · exact mul_nonneg (pow_nonneg hη _) (mul_nonneg (hW q) (norm_nonneg _))
  have hmajor := hP.mul_left (η ^ (2 * d + 1))
  have hs := hmajor.of_nonneg_of_le htail hle
  exact ⟨hs, (hs.tsum_le_tsum hle hmajor).trans_eq (tsum_mul_left)⟩

end TiltedIsing.Impl.Transfer

end
