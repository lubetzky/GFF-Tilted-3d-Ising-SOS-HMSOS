-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ShortMemorySpatialShell
public import TiltedIsing.Impl.RG.InfraredTorusDistance
import Mathlib.Tactic

/-! # Uniform localization moments on finite tori

See the proof of Theorem 5.17 [`thm:conditional-renormalized-trees`]. The first two spatial moments needed by localization
follow from the stretched-exponential shell bound. The constants
are independent of every finite quotient and of its shape.
-/

public section
open Classical
open scoped BigOperators
namespace TiltedIsing.Impl.RG

/-- The moment weight for both localization gains is paid by any positive
stretched-exponential weight, uniformly on the entire nonnegative axis.
-/
theorem shortMemory_polynomial_le_stretched_exp (a : ℝ) (ha : 0 < a) :
    ∃ K : ℝ, 0 < K ∧ ∀ t : ℝ, 0 ≤ t →
      (1 + t) ^ 2 ≤ K * Real.exp (a * Real.sqrt t) := by
  refine ⟨2 + 48 / a ^ 4, by positivity, ?_⟩
  intro t ht
  have hs : (Real.sqrt t) ^ 4 = t ^ 2 := by
    calc
      _ = ((Real.sqrt t) ^ 2) ^ 2 := by ring
      _ = _ := by rw [Real.sq_sqrt ht]
  have hp := Real.pow_div_factorial_le_exp (a * Real.sqrt t)
    (mul_nonneg ha.le (Real.sqrt_nonneg t)) 4
  norm_num only [Nat.factorial, Nat.cast_ofNat, mul_pow, hs] at hp
  have ha4 : 0 < a ^ 4 := pow_pos ha _
  have hsq : t ^ 2 ≤ (24 / a ^ 4) * Real.exp (a * Real.sqrt t) := by
    rw [div_mul_eq_mul_div]
    apply (le_div_iff₀ ha4).mpr
    nlinarith
  have he : 1 ≤ Real.exp (a * Real.sqrt t) :=
    Real.one_le_exp (mul_nonneg ha.le (Real.sqrt_nonneg t))
  have hconst : (2 + 48 / a ^ 4) * Real.exp (a * Real.sqrt t) =
      2 * Real.exp (a * Real.sqrt t) +
        2 * ((24 / a ^ 4) * Real.exp (a * Real.sqrt t)) := by ring
  rw [hconst]
  nlinarith [sq_nonneg (t - 1)]

/-- Every actual torus shell has its first two normalized spatial moments
in ℓ¹. C is chosen before the quotient, twist, scale, anchor and degree r.
-/
theorem shortMemoryTorusShellEdge_uniform_moment_bound (D : InfraredShellData) :
    ∃ C : ℝ, 0 < C ∧ ∀ (Γ : AddSubgroup (ℤ × ℤ))
      [Fintype ((ℤ × ℤ) ⧸ Γ)] (phase : Γ → ℂ),
      (∀ γ, ‖phase γ‖ = 1) → ∀ j flavor x (r : ℕ), r ≤ 2 →
      (∑ y, ‖shortMemoryTorusShellEdge D Γ phase j flavor x y‖ *
        (1 + infraredScale D j * infraredTorusDistance Γ (y - x)) ^ r) ≤
          C / infraredScale D j := by
  obtain ⟨C, c, hC, hc, hw⟩ := shellCovariance_uniform_weightedL1_zero D
  obtain ⟨K, hK, hpoly⟩ := shortMemory_polynomial_le_stretched_exp (c / 2) (by positivity)
  refine ⟨K * C, mul_pos hK hC, ?_⟩
  intro Γ _ phase hphase j flavor x r hr
  have hs : 0 < infraredScale D j := by simp [infraredScale, D.dStar.property]
  unfold shortMemoryTorusShellEdge
  rw [shortMemory_sum_sub_anchor (fun y =>
    ‖infraredTwistedPeriodization Γ phase (shellCovariance D j flavor) y‖ *
      (1 + infraredScale D j * infraredTorusDistance Γ y) ^ r) x]
  calc
    _ ≤ ∑ y : (ℤ × ℤ) ⧸ Γ,
        K * (Real.exp ((c / 2) * Real.sqrt
          (infraredScale D j * infraredTorusDistance Γ y)) *
            ‖infraredTwistedPeriodization Γ phase (shellCovariance D j flavor) y‖) := by
      apply Finset.sum_le_sum
      intro y _
      have ht : 0 ≤ infraredScale D j * infraredTorusDistance Γ y :=
        mul_nonneg hs.le (infraredTorusDistance_nonneg Γ y)
      calc
        _ ≤ ‖infraredTwistedPeriodization Γ phase (shellCovariance D j flavor) y‖ *
            (K * Real.exp ((c / 2) * Real.sqrt
              (infraredScale D j * infraredTorusDistance Γ y))) := by
          apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
          exact (pow_le_pow_right₀ (by linarith : 1 ≤ 1 +
            infraredScale D j * infraredTorusDistance Γ y) hr).trans (hpoly _ ht)
        _ = _ := by ring
    _ = K * ∑ y : (ℤ × ℤ) ⧸ Γ,
        Real.exp ((c / 2) * Real.sqrt
          (infraredScale D j * infraredTorusDistance Γ y)) *
            ‖infraredTwistedPeriodization Γ phase (shellCovariance D j flavor) y‖ := by
      rw [Finset.mul_sum]
    _ ≤ K * (C / infraredScale D j) := by
      apply mul_le_mul_of_nonneg_left _ hK.le
      exact (infraredTwistedPeriodization_distance_weighted_l1_le Γ phase hphase
        (infraredScale D j) c hs.le hc.le _ (hw j flavor).1).trans (hw j flavor).2
    _ = _ := by ring

end TiltedIsing.Impl.RG
