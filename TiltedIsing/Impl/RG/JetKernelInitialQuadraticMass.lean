-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.JetKernelInitialTaylorRow
public import TiltedIsing.Impl.RG.JetKernelQuadraticTaylorMass
import Mathlib.Tactic

/-! # Same-scale quadratic Taylor mass

The input squared diameter moment is retained rather than replaced by
a scale-gap constant. The Taylor factorial remains explicit.
-/

public section
open Classical
open scoped BigOperators ENNReal
namespace TiltedIsing.Impl.RG

variable [JetSamplingKernel]

/-- The actual quadratic series is bounded by its initial moment mass. -/
theorem jetQuadraticTaylorTerm_initial_mass_le :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ κ : ℝ, 0 ≤ κ → κ ≤ c →
      ∀ (D : InfraredShellData) (h : ℕ),
        JetSamplingKernel.Valid D h → ∀ (A : ℤ × ℤ → ℂ) (m : JetMultiIndex),
        (∑' y : ℤ × ℤ,
          ENNReal.ofReal ((infraredScale D h) ^ m.order *
            jetPositionWeight κ (infraredScale D h) ![0, y]) *
            ‖jetQuadraticTaylorTerm A D h m y‖ₑ) ≤
          ENNReal.ofReal (C * (Nat.factorial m.order : ℝ)) *
            ∑' z : ℤ × ℤ,
              ENNReal.ofReal (((1 + infraredScale D h * jetPositionDiameter ![0, z]) ^ 2 * jetPositionWeight κ (infraredScale D h) ![0, z])) *
                ‖A z‖ₑ := by
  obtain ⟨C, c, hC, hc, hb⟩ := jetTaylorSampling_initial_moment_mass_le
  refine ⟨C, c, hC, hc, ?_⟩
  intro κ hκ hκc
  intro D h hd A m
  let t := infraredScale D h
  have ht : 0 ≤ t :=
    (div_pos D.dStar.property (by positivity : (0 : ℝ) < 2 ^ h)).le
  let B := fun z y : ℤ × ℤ => jetTaylorMonomial z m *
    (Nat.factorial m.order : ℂ) * jetTaylorSampling D h m.order z y
  have hrow (z : ℤ × ℤ) :
      (∑' y : ℤ × ℤ,
        ENNReal.ofReal (t ^ m.order * jetPositionWeight κ t ![0, y]) * ‖B z y‖ₑ) ≤
        ENNReal.ofReal (C * (Nat.factorial m.order : ℝ)) *
          ENNReal.ofReal (((1 + infraredScale D h * jetPositionDiameter ![0, z]) ^ 2 * jetPositionWeight κ (infraredScale D h) ![0, z])) := by
    have hh := hb D h hd κ hκ hκc 1 (jetQuadraticRelativeEquiv.symm z) 1 m
    simp only [jetTaylorOutput_quadratic] at hh
    have hf : ‖(Nat.factorial m.order : ℂ)‖ₑ = (Nat.factorial m.order : ENNReal) := by
      simp [enorm]
    calc
      _ = (Nat.factorial m.order : ENNReal) *
          (ENNReal.ofReal (t ^ m.order * ‖jetTaylorMonomial z m‖) *
            ∑' y : ℤ × ℤ, ENNReal.ofReal (jetPositionWeight κ t ![0, y]) *
              ‖jetTaylorSampling D h m.order z y‖ₑ) := by
        rw [← ENNReal.tsum_mul_left, ← ENNReal.tsum_mul_left]
        apply tsum_congr
        intro y
        simp only [B, enorm_mul, hf, ENNReal.ofReal_mul (pow_nonneg ht _), ofReal_norm]
        ac_rfl
      _ ≤ (Nat.factorial m.order : ENNReal) *
          ENNReal.ofReal (C * ((1 + infraredScale D h * jetPositionDiameter ![0, z]) ^ 2 * jetPositionWeight κ (infraredScale D h) ![0, z])) :=
        mul_le_mul_right hh _
      _ = _ := by
        rw [ENNReal.ofReal_mul hC.le,
          ENNReal.ofReal_mul hC.le]
        simp only [ENNReal.ofReal_natCast]
        ac_rfl
  have hh := jetWeightedSeriesRow_bound A B
    (fun z => ENNReal.ofReal (((1 + infraredScale D h * jetPositionDiameter ![0, z]) ^ 2 * jetPositionWeight κ (infraredScale D h) ![0, z])))
    (fun y => ENNReal.ofReal (t ^ m.order * jetPositionWeight κ t ![0, y]))
    (ENNReal.ofReal (C * (Nat.factorial m.order : ℝ))) hrow
  convert hh using 1
  congr 1
  funext y
  congr 1
  congr 1
  unfold jetQuadraticTaylorTerm
  apply tsum_congr
  intro z
  dsimp [B]
  ring

end TiltedIsing.Impl.RG
