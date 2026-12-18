-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv

import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Tactic

/-! # Logarithmic Taylor remainder from relative derivative bounds -/

@[expose] public section

namespace TiltedIsing.Impl.RG

open Set Filter
open scoped Topology

noncomputable section

private theorem log_jet {f : ℝ → ℝ} (hf : ContDiff ℝ 3 f) {t : ℝ} (ht : f t ≠ 0) :
    let g := Real.log ∘ f
    let R := fun j s => iteratedDeriv j f s / f s
    deriv g t = R 1 t ∧
    iteratedDeriv 2 g t = R 2 t - (R 1 t) ^ 2 ∧
    iteratedDeriv 3 g t = R 3 t - 3 * (R 2 t * R 1 t) + 2 * (R 1 t) ^ 3 := by
  let g := Real.log ∘ f
  let R := fun j s => iteratedDeriv j f s / f s
  have hnear : ∀ᶠ s in 𝓝 t, f s ≠ 0 := hf.continuous.continuousAt.eventually_ne ht
  have hg (s : ℝ) (hs : f s ≠ 0) : deriv g s = R 1 s := by
    simpa only [g, R, Function.comp_def, iteratedDeriv_one] using
      (deriv.log (hf.differentiable (by norm_num) s) hs)
  have hR (j : ℕ) (hj : j < 3) (s : ℝ) (hs : f s ≠ 0) :
      HasDerivAt (R j) (R (j + 1) s - R j s * R 1 s) s := by
    have hd : HasDerivAt (iteratedDeriv j f) (iteratedDeriv (j + 1) f s) s := by
      rw [iteratedDeriv_succ]
      exact (hf.differentiable_iteratedDeriv j (by exact_mod_cast hj) s).hasDerivAt
    convert hd.div (hf.differentiable (by norm_num) s).hasDerivAt hs using 1
    simp only [R, iteratedDeriv_one]
    field_simp [hs]
  have h₂ (s : ℝ) (hs : f s ≠ 0) :
      iteratedDeriv 2 g s = R 2 s - (R 1 s) ^ 2 := by
    have hns : ∀ᶠ u in 𝓝 s, f u ≠ 0 := hf.continuous.continuousAt.eventually_ne hs
    have he : deriv g =ᶠ[𝓝 s] R 1 := hns.mono hg
    rw [show iteratedDeriv 2 g = deriv (iteratedDeriv 1 g) from iteratedDeriv_succ,
      iteratedDeriv_one]
    simpa only [Nat.reduceAdd, pow_two] using ((hR 1 (by decide) s hs).congr_of_eventuallyEq he).deriv
  refine ⟨hg t ht, h₂ t ht, ?_⟩
  have he : iteratedDeriv 2 g =ᶠ[𝓝 t] fun s => R 2 s - (R 1 s) ^ 2 := hnear.mono h₂
  have hd := (hR 2 (by decide) t ht).sub ((hR 1 (by decide) t ht).pow 2)
  rw [show iteratedDeriv 3 g = deriv (iteratedDeriv 2 g) from iteratedDeriv_succ,
    (hd.congr_of_eventuallyEq he).deriv]
  simp only [R, Nat.reduceAdd, Nat.reduceSub, iteratedDeriv_one, Nat.cast_ofNat, pow_one]
  ring

/-- A positive scalar symbol on a line segment has a cubic logarithmic remainder
if its first three relative derivatives are bounded by powers of the same scale.
The polynomial is explicit so its coefficients can be used by the cell stencil. -/
theorem freeSector_positive_logTaylor_le {f : ℝ → ℝ} (hf : ContDiff ℝ 3 f)
    (hpos : ∀ t ∈ Icc (0 : ℝ) 1, 0 < f t) {L : ℝ} (hL : 0 ≤ L)
    (h₁ : ∀ t ∈ Icc (0 : ℝ) 1, |iteratedDeriv 1 f t / f t| ≤ L)
    (h₂ : ∀ t ∈ Icc (0 : ℝ) 1, |iteratedDeriv 2 f t / f t| ≤ L ^ 2)
    (h₃ : ∀ t ∈ Icc (0 : ℝ) 1, |iteratedDeriv 3 f t / f t| ≤ L ^ 3) :
    |Real.log (f 1) - (Real.log (f 0) + deriv f 0 / f 0 +
        (iteratedDeriv 2 f 0 / f 0 - (deriv f 0 / f 0) ^ 2) / 2)| ≤ L ^ 3 := by
  let g := Real.log ∘ f
  let R := fun j t => iteratedDeriv j f t / f t
  have hg (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : ContDiffAt ℝ 3 g t :=
    hf.contDiffAt.log (hpos t ht).ne'
  have hI : uIcc (0 : ℝ) 1 = Icc 0 1 := uIcc_of_le zero_le_one
  obtain ⟨t, ht, hTaylor⟩ := taylor_mean_remainder_lagrange_iteratedDeriv
    (f := g) (n := 2) (by norm_num : (0 : ℝ) ≠ 1)
    (hI ▸ (fun t ht => (hg t ht).contDiffWithinAt : ContDiffOn ℝ 3 g (Icc 0 1)))
  have ht' : t ∈ Icc (0 : ℝ) 1 := by
    rw [← hI]
    exact uIoo_subset_uIcc_self ht
  have h₀ : (0 : ℝ) ∈ Icc 0 1 := ⟨le_rfl, zero_le_one⟩
  have hwithin (j : ℕ) (hj : j ≤ 3) :
      iteratedDerivWithin j g (uIcc 0 1) 0 = iteratedDeriv j g 0 := by
    rw [hI]
    apply iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc zero_lt_one)
    · exact (hg 0 h₀).of_le (by exact_mod_cast hj)
    · exact h₀
  obtain ⟨hd₁, hd₂, _⟩ := log_jet hf (hpos 0 h₀).ne'
  have hpoly : taylorWithinEval g 2 (uIcc 0 1) 0 1 =
      Real.log (f 0) + deriv f 0 / f 0 +
        (iteratedDeriv 2 f 0 / f 0 - (deriv f 0 / f 0) ^ 2) / 2 := by
    rw [taylorWithinEval_succ (n := 1), taylorWithinEval_succ (n := 0)]
    simp only [Nat.reduceAdd, hwithin 1 (by decide), hwithin 2 (by decide), iteratedDeriv_one]
    rw [hd₁, hd₂]
    simp [taylorWithinEval, taylorWithin, taylorCoeffWithin, g, smul_eq_mul, iteratedDeriv_one]
    ring
  rw [hpoly] at hTaylor
  change |g 1 - _| ≤ L ^ 3
  rw [hTaylor]
  norm_num
  rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 6)]
  have hthird : |iteratedDeriv 3 g t| ≤ 6 * L ^ 3 := by
    rw [(log_jet hf (hpos t ht').ne').2.2]
    change |R 3 t - 3 * (R 2 t * R 1 t) + 2 * (R 1 t) ^ 3| ≤ _
    calc
      _ ≤ |R 3 t| + |3 * (R 2 t * R 1 t)| + |2 * (R 1 t) ^ 3| :=
        (abs_add_le _ _).trans (add_le_add_left (abs_sub _ _) _)
      _ = |R 3 t| + 3 * (|R 2 t| * |R 1 t|) + 2 * |R 1 t| ^ 3 := by
        rw [abs_mul, abs_mul, abs_mul, abs_pow]
        norm_num
      _ ≤ L ^ 3 + 3 * (L ^ 2 * L) + 2 * L ^ 3 := by
        have ha : |R 2 t| * |R 1 t| ≤ L ^ 2 * L :=
          mul_le_mul (h₂ t ht') (h₁ t ht') (abs_nonneg _) (sq_nonneg _)
        have hb : |R 1 t| ^ 3 ≤ L ^ 3 :=
          pow_le_pow_left₀ (abs_nonneg _) (h₁ t ht') _
        linarith only [ha, hb, show |R 3 t| ≤ L ^ 3 from h₃ t ht']
      _ = _ := by ring
  exact (div_le_iff₀ (by norm_num : (0 : ℝ) < 6)).mpr (by linarith only [hthird])

end

end TiltedIsing.Impl.RG

end
