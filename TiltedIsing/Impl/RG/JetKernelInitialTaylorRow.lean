-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.JetKernelTaylorRow
import Mathlib.Tactic

/-!
# Same-scale Taylor rows for the initial endpoint

 Unlike the
scale-gap estimate, these rows retain the squared input diameter
moment. No change of scale or loss of the spatial exponent is used.
-/

public section
open Classical
open scoped BigOperators ENNReal
namespace TiltedIsing.Impl.RG

variable [JetSamplingKernel]

/-- The prescribed second moment pays every Taylor monomial of order
at most two at the initial scale, with constant one. -/
theorem jetTaylorMonomial_initial_moment {n : ℕ}
    (x : RGAnchoredPositionTuple n) (j : Fin (n + 1)) (m : JetMultiIndex)
    (s : ℝ) (hs : 0 ≤ s) :
    s ^ m.order * ‖jetTaylorMonomial (x.val j) m‖ ≤
      (1 + s * jetPositionDiameter x.val) ^ 2 := by
  have hd : 0 ≤ (jetPositionDiameter x.val : ℝ) := NNReal.coe_nonneg _
  have hz : 0 ≤ s * (jetPositionDiameter x.val : ℝ) := mul_nonneg hs hd
  calc
    _ ≤ s ^ m.order * (jetPositionDiameter x.val : ℝ) ^ m.order :=
      mul_le_mul_of_nonneg_left (jetTaylorMonomial_norm_le_diameter x j m) (pow_nonneg hs _)
    _ = (s * (jetPositionDiameter x.val : ℝ)) ^ m.order := (mul_pow _ _ _).symm
    _ ≤ _ := by
      have hm := m.property
      change m.order ≤ 2 at hm
      generalize s * (jetPositionDiameter x.val : ℝ) = t at *
      interval_cases h : m.order <;> norm_num only [pow_zero, pow_one] <;> nlinarith [sq_nonneg t]

/-- The complete same-scale sampled Taylor row has exactly the
sampling-row constant times the source's squared diameter moment.
The constant is uniform in degree, scale, input tuple and multi-index. -/
theorem jetTaylorSampling_initial_moment_mass_le :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ (D : InfraredShellData) (k : ℕ),
      JetSamplingKernel.Valid D k → ∀ κ : ℝ, 0 ≤ κ → κ ≤ c →
      ∀ (n : ℕ) (x : RGAnchoredPositionTuple n) (j : Fin (n + 1)) (m : JetMultiIndex),
        ENNReal.ofReal ((infraredScale D k) ^ m.order *
          ‖jetTaylorMonomial (x.val j) m‖) *
            (∑' y : ℤ × ℤ,
              ENNReal.ofReal (jetPositionWeight κ (infraredScale D k)
                (jetTaylorOutput x j y)) *
                ‖jetTaylorSampling D k m.order (x.val j) y‖ₑ) ≤
          ENNReal.ofReal (C * ((1 + infraredScale D k * jetPositionDiameter x.val) ^ 2 *
            jetPositionWeight κ (infraredScale D k) x.val)) := by
  obtain ⟨C, c, hC, hc, hb⟩ := jetTaylorSampling_output_mass_le
  refine ⟨C, c, hC, hc, ?_⟩
  intro D k hd κ hκ hκc n x j m
  have hs : 0 ≤ infraredScale D k := (div_pos D.dStar.property (by positivity)).le
  have ha : 0 ≤ (infraredScale D k) ^ m.order * ‖jetTaylorMonomial (x.val j) m‖ := by
    positivity
  calc
    _ ≤ ENNReal.ofReal ((infraredScale D k) ^ m.order *
        ‖jetTaylorMonomial (x.val j) m‖) * ENNReal.ofReal
          (C * jetPositionWeight κ (infraredScale D k) x.val) :=
      mul_le_mul_right (hb D k hd κ hκ hκc n x j m.order) _
    _ = ENNReal.ofReal (C * (((infraredScale D k) ^ m.order *
        ‖jetTaylorMonomial (x.val j) m‖) *
          jetPositionWeight κ (infraredScale D k) x.val)) := by
      rw [← ENNReal.ofReal_mul ha]
      congr 1
      ring
    _ ≤ _ := ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right (jetTaylorMonomial_initial_moment x j m _ hs)
        (Real.exp_pos _).le) hC.le)

end TiltedIsing.Impl.RG
