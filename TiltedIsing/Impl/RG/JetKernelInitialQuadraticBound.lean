-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.JetKernelInitialQuadraticMass
public import TiltedIsing.Impl.RG.JetKernelQuadraticTrimBound
import Mathlib.Tactic

/-! # Same-scale quadratic coefficient mass

 Every actual output coefficient and every
finite derivative word is included. The input diameter moment is retained.
-/

public section
open Classical
open scoped BigOperators ENNReal
namespace TiltedIsing.Impl.RG

variable [JetSamplingKernel]

/-- Complete initial-scale quadratic coefficient bound. -/
theorem JetKernel.quadraticTrimCoefficient_initial_mass_le :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ κ : ℝ, 0 ≤ κ → κ ≤ c →
      ∀ (D : InfraredShellData) (h : ℕ),
        JetSamplingKernel.Valid D h →
        ∀ (p : Fin 2 → ℝ × ℝ) (K : JetKernel p),
        (∑ a : Fin 2 → JetLeg, ∑' y : ℤ × ℤ,
          ‖K.quadraticTrimCoefficient D h a y‖ₑ *
            ENNReal.ofReal ((infraredScale D h) ^ jetWordOrder a *
              jetPositionWeight κ (infraredScale D h) ![0, y])) ≤
          ENNReal.ofReal (6 * C) * ∑ b : Fin 2 → JetMultiIndex,
            if (∑ i, (b i).order) < 2 then ∑ α : Fin 2 → Fin 4, ∑' z : ℤ × ℤ,
              ENNReal.ofReal ((infraredScale D h) ^ (∑ i, (b i).order) *
                ((1 + infraredScale D h * jetPositionDiameter ![0, z]) ^ 2 * jetPositionWeight κ (infraredScale D h) ![0, z])) *
                ‖K.value 2 (fun i => (α i, b i)) ![0, z]‖ₑ else 0 := by
  obtain ⟨C, c, hC, hc, hb⟩ := jetQuadraticTaylorTerm_initial_mass_le
  refine ⟨C, c, hC, hc, ?_⟩
  intro κ hκ hκc
  intro D h hd p K
  let t := infraredScale D h
  have ht : 0 ≤ t :=
    (div_pos D.dStar.property (by positivity : (0 : ℝ) < 2 ^ h)).le
  let F := fun (α : Fin 2 → Fin 4) (j : JetQuadraticTaylorIndex) =>
    jetQuadraticTaylorTerm (fun z => K.value 2
      (fun i => (α i, j.val.1 i)) ![0, z]) D h j.val.2
  let w := fun y : ℤ × ℤ => ENNReal.ofReal (t ^ 2 * jetPositionWeight κ t ![0, y])
  let B := fun (b : Fin 2 → JetMultiIndex) (α : Fin 2 → Fin 4) =>
    ∑' z : ℤ × ℤ, ENNReal.ofReal (t ^ (∑ i, (b i).order) *
      ((1 + infraredScale D h * jetPositionDiameter ![0, z]) ^ 2 * jetPositionWeight κ (infraredScale D h) ![0, z])) *
      ‖K.value 2 (fun i => (α i, b i)) ![0, z]‖ₑ
  have hrow (α : Fin 2 → Fin 4) (j : JetQuadraticTaylorIndex) :
      (∑' y : ℤ × ℤ, w y * ‖F α j y‖ₑ) ≤
        ENNReal.ofReal C * (Nat.factorial j.val.2.order : ENNReal) * B j.val.1 α := by
    have hpow : t ^ 2 = t ^ (∑ i, (j.val.1 i).order) * t ^ j.val.2.order := by
      rw [← pow_add]
      congr 1
      have hb := j.property.1
      have hm := j.property.2
      omega
    have hh := mul_le_mul_right (hb κ hκ hκc D h hd
      (fun z => K.value 2 (fun i => (α i, j.val.1 i)) ![0, z]) j.val.2)
      (ENNReal.ofReal (t ^ (∑ i, (j.val.1 i).order)))
    rw [ENNReal.ofReal_mul hC.le, ENNReal.ofReal_natCast] at hh
    dsimp only [t] at ht hpow
    convert hh using 1
    · simp only [w, t, hpow, mul_assoc, ENNReal.ofReal_mul (pow_nonneg ht _),
        ENNReal.tsum_mul_left, F]
    · simp only [B, t, ENNReal.ofReal_mul (pow_nonneg ht _), mul_assoc,
        ENNReal.tsum_mul_left, ENNReal.ofReal_mul hC.le,
        ENNReal.ofReal_natCast]
      simp only [mul_assoc, mul_comm, mul_left_comm]
  have hleft :
      (∑ a : Fin 2 → JetLeg, ∑' y : ℤ × ℤ,
        ‖K.quadraticTrimCoefficient D h a y‖ₑ *
          ENNReal.ofReal (t ^ jetWordOrder a * jetPositionWeight κ t ![0, y])) =
        ∑ a : Fin 2 → JetLeg, ∑' y : ℤ × ℤ, w y *
          ‖∑ j : JetQuadraticTaylorIndex,
            if (∀ i, (a i).2 = jetQuadraticTaylorWord j i)
              then F (fun i => (a i).1) j y else 0‖ₑ := by
    apply Finset.sum_congr rfl
    intro a _
    apply tsum_congr
    intro y
    rw [← K.quadraticTrimCoefficient_eq_valid_sum D h a y]
    by_cases ha : jetWordOrder a = 2
    · simp only [ha, w, mul_comm]
    · rw [K.quadraticTrimCoefficient_eq_zero_of_order_ne_two D h a ha y]
      simp
  rw [hleft]
  calc
    _ ≤ ∑ j : JetQuadraticTaylorIndex, ∑ α : Fin 2 → Fin 4,
        ∑' y : ℤ × ℤ, w y * ‖F α j y‖ₑ :=
      jetWord_prescribed_mass_le 2 jetQuadraticTaylorWord F w
    _ ≤ ∑ j : JetQuadraticTaylorIndex, ∑ α : Fin 2 → Fin 4,
        ENNReal.ofReal C * (Nat.factorial j.val.2.order : ENNReal) * B j.val.1 α :=
      Finset.sum_le_sum (fun j _ => Finset.sum_le_sum (fun α _ => hrow α j))
    _ = ENNReal.ofReal C * ∑ j : JetQuadraticTaylorIndex,
        (Nat.factorial j.val.2.order : ENNReal) * ∑ α : Fin 2 → Fin 4, B j.val.1 α := by
      simp only [← Finset.mul_sum, mul_assoc]
    _ ≤ ENNReal.ofReal C * (6 * ∑ b : Fin 2 → JetMultiIndex,
        if (∑ i, (b i).order) < 2 then ∑ α : Fin 2 → Fin 4, B b α else 0) :=
      mul_le_mul_right (jetQuadraticTaylorIndex_sum_le_six (fun b => ∑ α, B b α)) _
    _ = _ := by
      rw [ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 6)]
      norm_num only [ENNReal.ofReal_ofNat]
      rw [← mul_assoc]
      congr 1
      exact mul_comm _ _

end TiltedIsing.Impl.RG
