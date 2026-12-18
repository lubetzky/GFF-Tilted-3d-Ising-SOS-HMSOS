-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusFieldBareChoiceCount

public section

namespace TiltedIsing.Impl.RG.Packet3

open Classical

/-- Count the emitted slots in any receiving degree while retaining the
assignment factorial for cancellation against the receiving weight. -/
theorem physicalFieldBare_emittedChoiceMass_le_of_scaleReserve_with_factorial
    {N : ℕ} (colour : Fin N → Bool) (n : ℕ)
    {s η K : ℝ} (hs : 0 < s) (hs₁ : s ≤ 1) (hη : 0 < η)
    (hK₀ : 0 ≤ K) (hK₁ : K ≤ 2) :
    let I := {u : TorusFirstStepBBFChoice colour //
      firstTreeRoleCount (firstTreeChoiceRole colour u.val) .external = n}
    let C := max 5 (2 * Real.exp 1 / η)
    (n.factorial : ℝ) * K^n * Real.exp (n : ℝ) * (Fintype.card I : ℝ) ≤
      (n.factorial : ℝ) * C^n / (Real.sqrt s)^n * Real.exp (η*N) := by
  intro I C
  let t := η * Real.sqrt s
  have ht : 0 < t := mul_pos hη (Real.sqrt_pos.mpr hs)
  have htη : t ≤ η := by
    have h := Real.sqrt_le_sqrt hs₁
    rw [Real.sqrt_one] at h
    simpa only [mul_one] using mul_le_mul_of_nonneg_left h hη.le
  have hChoices : (Fintype.card I : ℝ) ≤ t⁻¹^n * (1+t)^N :=
    physicalFieldBare_choiceCount_le_of_reserve colour n ht
  have hE : (1+t)^N ≤ Real.exp (η*N) := by
    rw [mul_comm η (N : ℝ), Real.exp_nat_mul]
    exact pow_le_pow_left₀ (by positivity) (by
      have h := Real.add_one_le_exp t
      rw [add_comm] at h
      exact h.trans (Real.exp_le_exp.mpr htη)) _
  have hProd : K * Real.exp 1 / η ≤ C :=
    (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right hK₁ (Real.exp_nonneg _)) hη.le).trans (le_max_right _ _)
  have hPow : (K*Real.exp 1/η)^n ≤ C^n := pow_le_pow_left₀ (by positivity) hProd _
  calc
    _ ≤ (n.factorial : ℝ) * K^n * Real.exp (n : ℝ) * (t⁻¹^n * (1+t)^N) :=
      mul_le_mul_of_nonneg_left hChoices (by positivity)
    _ = (n.factorial : ℝ) * (K*Real.exp 1/η)^n / (Real.sqrt s)^n * (1+t)^N := by
      rw [show (n : ℝ) = (n : ℝ)*1 by rw [mul_one], Real.exp_nat_mul]
      unfold t
      simp only [div_pow, mul_pow, mul_inv_rev, div_eq_mul_inv, inv_pow]
      ring
    _ ≤ _ := by
      refine mul_le_mul (div_le_div_of_nonneg_right ?_ (by positivity)) hE (by positivity) (by positivity)
      exact mul_le_mul_of_nonneg_left hPow (by positivity)

end TiltedIsing.Impl.RG.Packet3

