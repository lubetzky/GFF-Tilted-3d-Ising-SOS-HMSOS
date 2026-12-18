-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.WitnessMarkedFatRate
import Mathlib.Tactic

/-! # Geometric summation of marked node rates

The size sum in the proof of Proposition 5.46 [`prop:witness-first-integration`].
-/

@[expose] public section

namespace TiltedIsing.Impl.Transfer

open TiltedIsing.Impl.Lozenge TiltedIsing.Impl.RG
open scoped ENNReal BigOperators Classical

/-- One term of the geometric majorant. -/
theorem witnessMarked_sizeTerm_le (B a q : ℝ) (m : ℕ)
    (ha : 0 < a) (hq : 0 ≤ q) (hqa : q ≤ Real.exp (-2 * a))
    (hm : B ≤ (m : ℝ)) :
    q ^ m ≤ Real.exp (-a * B) * Real.exp (-a) ^ m := by
  calc
    q ^ m ≤ Real.exp (-2 * a) ^ m := pow_le_pow_left₀ hq hqa _
    _ = Real.exp ((-2 * a) * m) := by rw [mul_comm (-2 * a), Real.exp_nat_mul]
    _ ≤ _ := by
      rw [← Real.exp_nat_mul, ← Real.exp_add]
      apply Real.exp_le_exp.mpr
      nlinarith

/-- A finite size sum is bounded by an infinite geometric majorant. -/
theorem witnessMarked_sizeSum_le_series (sizes : Finset ℕ) (B a q : ℝ)
    (ha : 0 < a) (hq : 0 ≤ q) (hqa : q ≤ Real.exp (-2 * a)) :
    (∑ m ∈ sizes, if B ≤ (m : ℝ) then ENNReal.ofReal (q ^ m) else 0) ≤
      ∑' m : ℕ, ENNReal.ofReal (Real.exp (-a * B) * Real.exp (-a) ^ m) := by
  calc
    _ ≤ ∑ m ∈ sizes, ENNReal.ofReal (Real.exp (-a * B) * Real.exp (-a) ^ m) := by
      apply Finset.sum_le_sum
      intro m _
      split_ifs with hm
      · apply ENNReal.ofReal_le_ofReal
        exact witnessMarked_sizeTerm_le B a q m ha hq hqa hm
      · exact bot_le
    _ ≤ _ := ENNReal.sum_le_tsum _

/-- Evaluate the geometric majorant. -/
theorem witnessMarked_geometricSeries (B a : ℝ) (ha : 0 < a) :
    (∑' m : ℕ, ENNReal.ofReal (Real.exp (-a * B) * Real.exp (-a) ^ m)) =
      ENNReal.ofReal ((1 - Real.exp (-a))⁻¹ * Real.exp (-a * B)) := by
  let r := Real.exp (-a)
  have hr : 0 < r := Real.exp_pos _
  have hr1 : r < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr ha)
  have hrnorm : ‖r‖ < 1 := by simpa [Real.norm_eq_abs, abs_of_pos hr] using hr1
  have hseries : Summable (fun m : ℕ => Real.exp (-a * B) * r ^ m) :=
    (summable_geometric_of_norm_lt_one hrnorm).mul_left _
  have hn (m : ℕ) : 0 ≤ Real.exp (-a * B) * r ^ m :=
    mul_nonneg (Real.exp_pos _).le (pow_nonneg hr.le _)
  calc
    _ = ENNReal.ofReal (∑' m : ℕ, Real.exp (-a * B) * r ^ m) :=
      (ENNReal.ofReal_tsum_of_nonneg hn hseries).symm
    _ = _ := by rw [tsum_mul_left, tsum_geometric_of_lt_one hr.le hr1, mul_comm]

/-- Half of the negative size rate pays for the threshold and half for the series. -/
theorem witnessMarked_sizeSum_le_geometric (sizes : Finset ℕ) (B a q : ℝ)
    (ha : 0 < a) (hq : 0 ≤ q) (hqa : q ≤ Real.exp (-2 * a)) :
    (∑ m ∈ sizes, if B ≤ (m : ℝ) then ENNReal.ofReal (q ^ m) else 0) ≤
      ENNReal.ofReal ((1 - Real.exp (-a))⁻¹ * Real.exp (-a * B)) :=
  (witnessMarked_sizeSum_le_series sizes B a q ha hq hqa).trans_eq
    (witnessMarked_geometricSeries B a ha)

/-- The fat marked-node rate decays at the insertion threshold whenever the
activity rate beats the rooted entropy by a fixed margin. -/
theorem witnessMarkedFatRate_exp_le_of_pointwise {Ξ : Type} [TopologicalSpace Ξ]
    (D : RGAdmissible Ξ) (marked : RGMarkedEnvelopeBounds D)
    (β : ℝ) (hβ : β ∈ D.betaRange) (ξ : Ξ) (hξ : ξ ∈ D.parameterRange)
    (T : RGTorusShape) (hT : T ∈ D.tori)
    (x : QuotientHexVertex (rgPeriodLattice T.basis)) (s : ℕ) (hs : 1 ≤ s)
    (activity : RGTorusPattern T → ℝ≥0∞) (q a : ℝ) (hq : 0 ≤ q) (ha : 0 < a)
    (hpoint : ∀ P, activity P ≤ if marked.fatEnvelope β ξ T hT x s P.1 ≠ 0 then
      ENNReal.ofReal (q ^ rgTorusPatternSize P) else 0)
    (hgap : Real.exp (marked.epsilonMarked β + D.shapeConstant / (T.scale : ℝ)) * q ≤
      Real.exp (-2 * a)) :
    (∑' P, activity P) ≤
      ENNReal.ofReal ((1 - Real.exp (-a))⁻¹ *
        Real.exp (-a * max (s : ℝ) (D.fatSize β))) := by
  apply (witnessMarkedFatRate_le_of_pointwise D marked β hβ ξ hξ T hT x s hs activity q hq hpoint).trans
  apply witnessMarked_sizeSum_le_geometric _ _ a _ ha
  · exact mul_nonneg (Real.exp_pos _).le hq
  · exact hgap

end TiltedIsing.Impl.Transfer
