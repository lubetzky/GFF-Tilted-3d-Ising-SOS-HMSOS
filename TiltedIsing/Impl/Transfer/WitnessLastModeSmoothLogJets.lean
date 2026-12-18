-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic

/-! # The smooth quadratic-normalization logarithm -/

public section

namespace TiltedIsing.Impl.Transfer

open Set Topology
open scoped ContDiff

private theorem logReal_contDiffOn :
    ContDiffOn ℝ 3 (fun w : ℂ => (Complex.log w).re) Complex.slitPlane := by
  have heq : (fun w : ℂ => (Complex.log w).re) =
      fun w => Real.log (Complex.normSq w) / 2 := by
    funext w
    rw [Complex.log_re, Complex.normSq_eq_norm_sq, Real.log_pow]
    ring
  rw [heq]
  have hre : ContDiff ℝ 3 (fun w : ℂ => w.re) := Complex.reCLM.contDiff
  have him : ContDiff ℝ 3 (fun w : ℂ => w.im) := Complex.imCLM.contDiff
  have hnorm : ContDiff ℝ 3 (fun w => Complex.normSq w) := by
    simpa only [Complex.normSq_apply] using (hre.mul hre).add (him.mul him)
  exact (hnorm.contDiffOn.log (fun w hw => (Complex.normSq_pos.mpr
    (fun he => Complex.zero_notMem_slitPlane (he ▸ hw))).ne')).div_const _

private theorem logReal_thirdJets_bounded :
    ∃ C : ℝ, 0 < C ∧ ∀ w ∈ Metric.closedBall (1 : ℂ) (1/2 : ℝ),
      ∀ i : ℕ, i ≤ 3 →
        ‖iteratedFDerivWithin ℝ i (fun z : ℂ => (Complex.log z).re) Complex.slitPlane w‖ ≤ C := by
  let S := Metric.closedBall (1 : ℂ) (1/2 : ℝ)
  have hS : S ⊆ Complex.slitPlane := by
    intro w hw
    have hh : ‖w - 1‖ ≤ 1/2 := by simpa [S, Metric.mem_closedBall, dist_eq_norm] using hw
    have hh' := Complex.mem_slitPlane_of_norm_lt_one (z := w-1) (by linarith)
    rwa [add_comm 1, sub_add_cancel] at hh'
  let A (i : ℕ) (w : ℂ) :=
    ‖iteratedFDerivWithin ℝ i (fun z : ℂ => (Complex.log z).re) Complex.slitPlane w‖
  have hA (i : Fin 4) : ∃ M : ℝ, 0 ≤ M ∧ ∀ w ∈ S, A i w ≤ M := by
    have hi : (i.val : ℕ∞ω) ≤ 3 := by exact_mod_cast (show i.val ≤ 3 by omega)
    have hc := (logReal_contDiffOn.continuousOn_iteratedFDerivWithin hi
      Complex.isOpen_slitPlane.uniqueDiffOn).norm
    obtain ⟨M, hM⟩ := (isCompact_closedBall (1 : ℂ) (1/2 : ℝ)).bddAbove_image (hc.mono hS)
    exact ⟨max 0 M, le_max_left _ _, fun w hw => (hM ⟨w, hw, rfl⟩).trans (le_max_right _ _)⟩
  choose M hM hbound using hA
  refine ⟨(∑ i, M i) + 1,
    add_pos_of_nonneg_of_pos (Finset.sum_nonneg fun i _ => hM i) zero_lt_one,
    fun w hw i hi => ?_⟩
  let j : Fin 4 := ⟨i, by omega⟩
  exact (hbound j w hw).trans ((Finset.single_le_sum (fun k _ => hM k) (Finset.mem_univ j)).trans
    (le_add_of_nonneg_right zero_le_one))

/-- The real part of the smooth logarithm in the proof of Proposition 5.37 [`prop:last-mode-source-formula`] has
third-derivative bound proportional to the running coefficient. The input
cutoff jets may scale as `(B/s)^i`; the output bound scales as
`‖z‖ * (B/s)^3`. This is the derivative bound used with centered cells. -/
theorem witnessLastMode_smoothLog_thirdDerivative_le :
    ∃ C : ℝ, 0 < C ∧ ∀ (χ : ℝ × ℝ → ℂ), ContDiff ℝ 3 χ →
      (∀ x, ‖χ x‖ ≤ 1) → ∀ (z : ℂ), ‖z‖ ≤ 1/2 →
      ∀ B : ℝ, 0 < B →
      (∀ (i : ℕ), 1 ≤ i → i ≤ 3 → ∀ x, ‖iteratedFDeriv ℝ i χ x‖ ≤ B^i) →
      let f := fun x => (Complex.log (1 + z * χ x)).re
      ContDiff ℝ 3 f ∧ ∀ x, ‖iteratedFDeriv ℝ 3 f x‖ ≤ C * ‖z‖ * B^3 := by
  obtain ⟨C,hC,hlog⟩ := logReal_thirdJets_bounded
  refine ⟨6*C, by positivity, ?_⟩
  intro χ hχ hχ₀ z hz B hB hχjet f
  let u := fun x => (1 : ℂ) + z * χ x
  have hu : ContDiff ℝ 3 u := contDiff_const.add (contDiff_const.mul hχ)
  have hball x : u x ∈ Metric.closedBall (1 : ℂ) (1/2 : ℝ) := by
    rw [Metric.mem_closedBall, dist_eq_norm]
    change ‖1 + z * χ x - 1‖ ≤ _
    rw [add_sub_cancel_left, norm_mul]
    exact (mul_le_of_le_one_right (norm_nonneg z) (hχ₀ x)).trans hz
  have hrange : Set.range u ⊆ Complex.slitPlane := by
    rintro _ ⟨x, rfl⟩
    have hh : ‖z * χ x‖ < 1 := by
      rw [norm_mul]
      linarith [(mul_le_of_le_one_right (norm_nonneg z) (hχ₀ x)).trans hz]
    exact Complex.mem_slitPlane_of_norm_lt_one hh
  refine ⟨contDiffOn_univ.mp (logReal_contDiffOn.comp hu.contDiffOn
    (fun x _ => hrange ⟨x,rfl⟩)), fun x => ?_⟩
  let D := B * ‖z‖^(1/3 : ℝ)
  have hD (i : ℕ) (hi : 1 ≤ i) (hi' : i ≤ 3) :
      ‖iteratedFDeriv ℝ i u x‖ ≤ D^i := by
    have hχi : ContDiffAt ℝ i χ x := (hχ.of_le (by exact_mod_cast hi')).contDiffAt
    have hprod : ContDiffAt ℝ i (fun x => z * χ x) x := contDiffAt_const.mul hχi
    have hderiv : iteratedFDeriv ℝ i u x = z • iteratedFDeriv ℝ i χ x := by
      change iteratedFDeriv ℝ i ((fun _ : ℝ × ℝ => (1 : ℂ)) + (fun x => z * χ x)) x = _
      rw [iteratedFDeriv_add_apply contDiffAt_const hprod,
        iteratedFDeriv_const_of_ne (by omega : i ≠ 0)]
      simp only [Pi.zero_apply, zero_add]
      exact iteratedFDeriv_const_smul_apply' (a := z) hχi
    have hpow : ‖z‖ ≤ (‖z‖^(1/3 : ℝ))^i := by
      rw [← Real.rpow_mul_natCast (norm_nonneg z)]
      nth_rw 1 [← Real.rpow_one ‖z‖]
      exact Real.rpow_le_rpow_of_exponent_ge' (norm_nonneg z) (by linarith)
        (by positivity) (by
          have hh : (i : ℝ) ≤ 3 := by exact_mod_cast hi'
          linarith)
    dsimp only [D]
    rw [hderiv, norm_smul, mul_pow, mul_comm (B^i)]
    exact mul_le_mul hpow (hχjet i hi hi' x) (norm_nonneg _) (by positivity)
  have hh := norm_iteratedFDeriv_comp_le' hrange Complex.isOpen_slitPlane.uniqueDiffOn
    logReal_contDiffOn hu (n := 3) (by norm_num) x (hlog (u x) (hball x)) hD
  change ‖iteratedFDeriv ℝ 3 ((fun w : ℂ => (Complex.log w).re) ∘ u) x‖ ≤ _
  refine hh.trans_eq ?_
  have hp : (‖z‖^(1/3 : ℝ))^3 = ‖z‖ := by
    rw [← Real.rpow_mul_natCast (norm_nonneg z)]
    norm_num
  dsimp only [D]
  rw [mul_pow, hp]
  norm_num <;> ring

end TiltedIsing.Impl.Transfer
