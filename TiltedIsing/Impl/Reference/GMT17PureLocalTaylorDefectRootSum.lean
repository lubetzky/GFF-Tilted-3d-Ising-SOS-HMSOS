-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PureLocalSiteCluster
import Mathlib.Tactic

/-! # Rooted summation of the finite-size BBF defect

A polynomial loss from the residual determinant and selected lines can
be paid by one exponential valence reserve per incoming vertex. This
leaves the grouped inverse-square size factor outside the rooted sum.
The lift argument follows manuscript the proof of Lemma 5.36 [`lem:finite-size-source-kernels`] and GMT20 Appendix B
(arXiv:1904.07526).
-/

public section

open scoped ENNReal

namespace TiltedIsing.Impl.Reference.SiteCluster

open TiltedIsing.Impl.RG

private theorem taylorDefect_valence_reserve {r n m : ℕ}
    (hm : r ≤ m) (hn : n ≤ m) {η : ℝ} (hη : 0 < η) :
    (r : ℝ) + (n : ℝ)^2 + 1 ≤ (1 + η⁻¹ + 2 / η^2) * Real.exp (η * m) := by
  let E := Real.exp (η * m)
  have hr : (r : ℝ) ≤ m := by exact_mod_cast hm
  have hn' : (n : ℝ) ≤ m := by exact_mod_cast hn
  have hn₂ := pow_le_pow_left₀ (Nat.cast_nonneg (α := ℝ) n) hn' 2
  have he₀ : 1 ≤ E := Real.one_le_exp (by positivity)
  have he₁ : η * m ≤ E := by
    simpa [E] using Real.pow_div_factorial_le_exp (x := η * m) (by positivity) 1
  have he₂ : (η * (m : ℝ))^2 / 2 ≤ E := by
    simpa [E] using Real.pow_div_factorial_le_exp (x := η * m) (by positivity) 2
  have hm₁ : (m : ℝ) ≤ η⁻¹ * E := by
    rw [← div_eq_inv_mul, le_div_iff₀ hη]
    simpa only [mul_comm] using he₁
  have hm₂ : (m : ℝ)^2 ≤ (2 / η^2) * E := by
    rw [div_mul_eq_mul_div, le_div_iff₀ (sq_pos_of_pos hη), ← mul_pow]
    linarith only [he₂]
  change _ ≤ (1 + η⁻¹ + 2 / η^2) * E
  rw [add_mul, add_mul, one_mul]
  linarith only [hr, hn₂, he₀, hm₁, hm₂]

/-- At fixed order, the rooted sum of absolute lift defects is bounded
by the usual rooted BBF majorant times the inverse-square size factor.
The input budget includes the valence reserve for the cofactor loss. -/
theorem rootedTaylorDefect_le_of_supportEnvelope {d r : ℕ}
    (line : Fin (2*d) → Fin (2*d) → ℝ≥0∞)
    (b : Finset (Fin (2*d)) → ℝ≥0∞) {G δ : ℝ≥0∞} {a : ℝ} (ha : 0 < a)
    (hrow : ∀ g, ∑' g', line g g' ≤ G)
    {η : ℝ} (hη : 0 < η)
    (hb : ∀ g, (∑' S : {S : Finset (Fin (2*d)) // g ∈ S},
      (b S.1 * ENNReal.ofReal (Real.exp (η * S.1.card))) *
        rootedTreeExpWeight (ENNReal.ofReal a) S.1) ≤ δ)
    (g : Fin (2*d)) (ℓ K : ℝ≥0∞)
    (D : (Fin (r+1) → Finset (Fin (2*d))) → ℝ≥0∞)
    (n : (Fin (r+1) → Finset (Fin (2*d))) → ℕ)
    (hsize : ∀ τ, g ∈ τ 0 → D τ ≠ 0 →
      r ≤ ∑ i, (τ i).card ∧ n τ ≤ ∑ i, (τ i).card)
    (hD : ∀ τ, g ∈ τ 0 → D τ ≤
      ENNReal.ofReal ((r : ℝ) + (n τ : ℝ)^2 + 1) * (K / ℓ^2) *
        (∏ i, b (τ i)) *
        ∑ T : {T : Finset (ForestPair (Fin (r + 1))) // T ∈ wickSpanningTrees},
          ∏ j : Fin r, firstTreeSupportEdge line (τ (firstTreeLabelledParent T j)) (τ j.succ)) :
    (∑ τ : Fin (r+1) → Finset (Fin (2*d)), if g ∈ τ 0 then D τ else 0) ≤
      (ENNReal.ofReal (1 + η⁻¹ + 2 / η^2) * (K / ℓ^2)) *
        ((r.factorial : ℝ≥0∞) * (δ * (4 * (G * δ / ENNReal.ofReal a)) ^ r)) := by
  classical
  let A := ENNReal.ofReal (1 + η⁻¹ + 2 / η^2)
  let B (S : Finset (Fin (2*d))) := b S * ENNReal.ofReal (Real.exp (η * S.card))
  let H (τ : Fin (r+1) → Finset (Fin (2*d))) :=
    ∑ T : {T : Finset (ForestPair (Fin (r + 1))) // T ∈ wickSpanningTrees},
      ∏ j : Fin r, firstTreeSupportEdge line (τ (firstTreeLabelledParent T j)) (τ j.succ)
  have hval (τ : Fin (r+1) → Finset (Fin (2*d))) (hg : g ∈ τ 0) (hτ : D τ ≠ 0) :
      ENNReal.ofReal ((r : ℝ) + (n τ : ℝ)^2 + 1) ≤
        A * ∏ i, ENNReal.ofReal (Real.exp (η * (τ i).card)) := by
    convert ENNReal.ofReal_le_ofReal (taylorDefect_valence_reserve
      (hsize τ hg hτ).1 (hsize τ hg hτ).2 hη) using 1
    rw [ENNReal.ofReal_mul (by positivity : 0 ≤ 1 + η⁻¹ + 2 / η^2), Nat.cast_sum, Finset.mul_sum, Real.exp_sum,
      ENNReal.ofReal_prod_of_nonneg (fun i _ => Real.exp_nonneg _)]
  calc
    _ ≤ ∑ τ : Fin (r+1) → Finset (Fin (2*d)),
        (A * (K / ℓ^2)) * ((if g ∈ τ 0 then ∏ i, B (τ i) else 0) * H τ) := by
      refine Finset.sum_le_sum fun τ _ => ?_
      split_ifs with hg
      · by_cases hτ : D τ = 0
        · rw [hτ]
          exact bot_le
        exact (hD τ hg).trans (by
          calc
            _ ≤ ((A * ∏ i, ENNReal.ofReal (Real.exp (η * (τ i).card))) * (K / ℓ^2)) *
                (∏ i, b (τ i)) * H τ :=
              mul_le_mul' (mul_le_mul' (mul_le_mul' (hval τ hg hτ) le_rfl) le_rfl) le_rfl
            _ = _ := by simp only [B, Finset.prod_mul_distrib]; ac_rfl)
      · simp
    _ ≤ _ := by
      rw [← Finset.mul_sum]
      exact mul_le_mul' le_rfl (rootSum_le line B ha hrow hb g)

end TiltedIsing.Impl.Reference.SiteCluster
