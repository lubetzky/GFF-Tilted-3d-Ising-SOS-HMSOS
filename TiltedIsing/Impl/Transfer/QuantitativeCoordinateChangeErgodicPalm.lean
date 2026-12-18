-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Ergodic.Correction
import Mathlib.Tactic

/-!
# Ergodic decorrelation for the Palm-conditioning step

The coboundary-density part of the proof of Proposition 6.6 [`prop:physical-height-transfer`],
§6.1 [`sec:quantitative-coordinate-change`]. The field-specific translation estimate is supplied by
the microscopic-height-shift helper; this module proves the abstract Hilbert-space decoupling
step it feeds.
-/

@[expose] public section

namespace TiltedIsing.Impl.Transfer

open Filter Topology

private theorem inner_shift_coboundary_tendsto_zero
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] (A : TiltedIsing.Impl.ErgodicShiftSystem H)
    (y : ℕ → H) (v : ℤ × ℤ) (g : H)
    (hshift : Tendsto (fun n => ‖A.shift v (y n) - y n‖) atTop (𝓝 0)) :
    Tendsto (fun n => inner ℝ (A.shift v g - g) (y n)) atTop (𝓝 0) := by
  have hinv : Tendsto (fun n => ‖(A.shift v).symm (y n) - y n‖) atTop (𝓝 0) := by
    have hnorm : ∀ n, ‖(A.shift v).symm (y n) - y n‖ =
        ‖A.shift v (y n) - y n‖ := by
      intro n
      calc
        ‖(A.shift v).symm (y n) - y n‖ =
            ‖(A.shift v).symm (y n - A.shift v (y n))‖ := by
              congr 1
              exact (A.shift v).injective (by simp)
        _ = ‖y n - A.shift v (y n)‖ := (A.shift v).symm.norm_map _
        _ = ‖A.shift v (y n) - y n‖ := norm_sub_rev _ _
    simpa only [hnorm] using hshift
  apply (tendsto_zero_iff_norm_tendsto_zero).2
  have hnorm : ∀ n,
      ‖inner ℝ (A.shift v g - g) (y n)‖ ≤
        ‖g‖ * ‖(A.shift v).symm (y n) - y n‖ := by
    intro n
    have hinner : inner ℝ (A.shift v g - g) (y n) =
        inner ℝ g ((A.shift v).symm (y n) - y n) := by
      rw [inner_sub_left]
      have hmap : inner ℝ (A.shift v g) (y n) =
          inner ℝ g ((A.shift v).symm (y n)) := by
        have h := (A.shift v).inner_map_map g ((A.shift v).symm (y n))
        simpa using h
      rw [hmap, inner_sub_right]
    rw [hinner]
    exact norm_inner_le_norm _ _
  have hproduct : Tendsto
      (fun n => ‖g‖ * ‖(A.shift v).symm (y n) - y n‖) atTop (𝓝 0) := by
    simpa using tendsto_const_nhds.mul hinv
  exact squeeze_zero (fun n => norm_nonneg _) hnorm hproduct

/-- A uniformly bounded sequence in an ergodic Hilbert representation becomes decorrelated
from each mean-zero vector if it is asymptotically invariant under the two coordinate shifts.
This is the Hilbert-space coboundary-averaging step in the proof of Proposition 6.6 [`prop:physical-height-transfer`],
§6.1 [`sec:quantitative-coordinate-change`]. -/
theorem meanZero_inner_tendsto_zero_of_asymptotically_invariant
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] (A : TiltedIsing.Impl.ErgodicShiftSystem H)
    (r : H) (hr : A.mean r = 0) (y : ℕ → H) (B : ℝ)
    (hB : 0 ≤ B) (hbounded : ∀ n, ‖y n‖ ≤ B)
    (hshift₁ : Tendsto
      (fun n => ‖A.shift (1, 0) (y n) - y n‖) atTop (𝓝 0))
    (hshift₂ : Tendsto
      (fun n => ‖A.shift (0, 1) (y n) - y n‖) atTop (𝓝 0)) :
    Tendsto (fun n => inner ℝ r (y n)) atTop (𝓝 0) := by
  have hrclose : r ∈ A.coboundarySubmodule.topologicalClosure :=
    A.meanZero_mem_closure_coboundary hr
  rw [Metric.tendsto_nhds]
  intro ε hε
  let δ := ε / (4 * (B + 1))
  have hden : 0 < 4 * (B + 1) := by positivity
  have hδ : 0 < δ := by dsimp [δ]; positivity
  obtain ⟨c, hc, hdist⟩ := (Metric.mem_closure_iff.mp hrclose) δ hδ
  have hnear : ‖r - c‖ < δ := by
    simpa [dist_eq_norm] using hdist
  rcases Submodule.mem_sup.mp hc with ⟨x, hx, z, hz, hcz⟩
  obtain ⟨g₁, hg₁⟩ := LinearMap.mem_range.mp hx
  obtain ⟨g₂, hg₂⟩ := LinearMap.mem_range.mp hz
  have hg₁' : A.shift (1, 0) g₁ - g₁ = x := by simpa using hg₁
  have hg₂' : A.shift (0, 1) g₂ - g₂ = z := by simpa using hg₂
  have hxc := inner_shift_coboundary_tendsto_zero A y (1, 0) g₁ hshift₁
  have hzc := inner_shift_coboundary_tendsto_zero A y (0, 1) g₂ hshift₂
  have hctend : Tendsto (fun n => inner ℝ c (y n)) atTop (𝓝 0) := by
    have hsum := hxc.add hzc
    have hfun : (fun n => inner ℝ c (y n)) = fun n =>
        inner ℝ (A.shift (1, 0) g₁ - g₁) (y n) +
          inner ℝ (A.shift (0, 1) g₂ - g₂) (y n) := by
      funext n
      change inner ℝ c (y n) = _
      rw [← hcz, ← hg₁', ← hg₂', inner_add_left]
    rw [hfun]
    simpa using hsum
  have hctail := (Metric.tendsto_nhds.mp hctend) (ε / 2) (by linarith)
  filter_upwards [hctail] with n hn
  have hdecomp : r = c + (r - c) := by abel
  have hsum : inner ℝ r (y n) =
      inner ℝ c (y n) + inner ℝ (r - c) (y n) := by
    calc
      inner ℝ r (y n) = inner ℝ (c + (r - c)) (y n) := by
        exact congrArg (fun q : H => inner ℝ q (y n)) hdecomp
      _ = inner ℝ c (y n) + inner ℝ (r - c) (y n) := inner_add_left _ _ _
  have hrem : ‖inner ℝ (r - c) (y n)‖ < ε / 2 := by
    calc
      ‖inner ℝ (r - c) (y n)‖ ≤ ‖r - c‖ * ‖y n‖ := norm_inner_le_norm _ _
      _ ≤ δ * B := by
        exact mul_le_mul (le_of_lt hnear) (hbounded n) (norm_nonneg _) (le_of_lt hδ)
      _ < ε / 2 := by
        have hfrac : B / (4 * (B + 1)) ≤ (1 / 4 : ℝ) := by
          apply (div_le_iff₀ hden).2
          nlinarith [hB]
        have hmul : ε * (B / (4 * (B + 1))) ≤ ε / 4 := by
          nlinarith [mul_le_mul_of_nonneg_left hfrac hε.le]
        have heq : δ * B = ε * (B / (4 * (B + 1))) := by
          dsimp [δ]
          ring
        rw [heq]
        nlinarith [hmul, hε]
  have hn' : ‖inner ℝ c (y n)‖ < ε / 2 := by
    simpa [dist_eq_norm] using hn
  have hnorm : ‖inner ℝ r (y n)‖ < ε := by
    calc
      _ ≤ ‖inner ℝ c (y n)‖ + ‖inner ℝ (r - c) (y n)‖ := by rw [hsum]; exact norm_add_le _ _
      _ < ε / 2 + ε / 2 := add_lt_add hn' hrem
      _ = ε := by ring
  simpa [dist_eq_norm] using hnorm

/-! ### HELPER Statement — ergodic decorrelation

`meanZero_inner_tendsto_zero_of_asymptotically_invariant` states, verbatim:

```lean
theorem meanZero_inner_tendsto_zero_of_asymptotically_invariant
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] (A : TiltedIsing.Impl.ErgodicShiftSystem H)
    (r : H) (hr : A.mean r = 0) (y : ℕ → H) (B : ℝ)
    (hB : 0 ≤ B) (hbounded : ∀ n, ‖y n‖ ≤ B)
    (hshift₁ : Tendsto
      (fun n => ‖A.shift (1, 0) (y n) - y n‖) atTop (𝓝 0))
    (hshift₂ : Tendsto
      (fun n => ‖A.shift (0, 1) (y n) - y n‖) atTop (𝓝 0)) :
    Tendsto (fun n => inner ℝ r (y n)) atTop (𝓝 0)
```

- Ergodic shift representation: `A`, including the fixed-vector characterization.
- Mean-zero local observable: `r` and `hr`.
- Bounded sequence of test observables: `y`, `B`, `hB`, and `hbounded`.
- Vanishing effect of the two unit shifts: `hshift₁` and `hshift₂`.
- Conclusion: the inner products with the fixed mean-zero observable tend to zero.
- Proof: approximate `r` by coordinate coboundaries using
  `ErgodicShiftSystem.meanZero_mem_closure_coboundary`; shift asymptotic invariance kills each
  coboundary, while the uniform norm bound controls the approximation error.
- Source: §6.1 [`sec:quantitative-coordinate-change`]. -/

end TiltedIsing.Impl.Transfer

end
