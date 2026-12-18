-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeBoundsSourceRemainder
import all TiltedIsing.Impl.RG.CommonSignedTreeBoundsSourceScaleGap
import Mathlib.Tactic

/-! # Source-relative spatial gain for a valid chart sampler -/

public section

open scoped ENNReal BigOperators

namespace TiltedIsing.Impl.RG.Packet3

/-- For a valid sampler the source-bilinear subtraction gains the full
dyadic scale ratio with a single anchored kernel norm at the input.
The constants are fixed before the two scales and the ordered sector. -/
theorem sourceBilinear_spatialGain [S : JetSamplingKernel] (D : InfraredShellData)
    (hValid : ∀ j, S.Valid D (j + 1)) :
    ∃ κ₀ : ℝ, 0 < κ₀ ∧ ∀ κ : ℝ, 0 < κ → κ ≤ κ₀ →
      ∃ C : ℝ, 0 < C ∧
      ∀ j d : ℕ, 1 ≤ d →
      ∀ (loc : Loc) (α : Fin 2 → Fin 4), (α 0).val % 2 ≠ (α 1).val % 2 →
      ∀ (K : (Fin 2 → JetMultiIndex) → (Fin 2 → ℤ × ℤ) → ℂ),
      let wt (s : ℝ) (x : Fin 2 → ℤ × ℤ) :=
        jetPositionWeight κ s (sourceBilinearAnchor x).val
      let s := infraredScale D j
      let t := infraredScale D (j + d)
      let M := ∑' z : (Fin 2 → JetMultiIndex) × (Fin 2 → ℤ × ℤ),
        ENNReal.ofReal (‖K z.1 z.2‖ * s ^ (∑ i, (z.1 i).order) * wt s z.2)
      M < ⊤ →
      let R := sourceBilinearSpatialRemainder D (j + d) K
      (∀ R₀ : ℝ, R₀ ≤ S.plateau D (j + d) → R₀ ≤ Real.pi →
        ∀ q : Fin 2 → ℝ × ℝ, (∀ i, momentumNorm (q i) ≤ R₀) →
        sourceBilinearSymbol α R q =
          loc.remainder (n := 2) (m := 1) α (sourceBilinearSymbol α K) q) ∧
      (∑' z : (Fin 2 → JetMultiIndex) × (Fin 2 → ℤ × ℤ),
        ENNReal.ofReal (‖R z.1 z.2‖ * t ^ (∑ i, (z.1 i).order) * wt t z.2)) ≤
        ENNReal.ofReal (C / (2 : ℝ) ^ d) * M := by
  obtain ⟨B, κ₀, hB, hκ₀, hb⟩ := sourceBilinear_spatialRemainder
  refine ⟨κ₀, hκ₀, ?_⟩
  intro κ hκ hκκ₀
  obtain ⟨A, hA, hm⟩ := sourceBilinear_moment_halfScale κ hκ
  refine ⟨2 * B * A, by positivity, ?_⟩
  intro j d hd loc α hα K wt s t M hM R
  have hs : 0 < s := div_pos D.dStar.property (by positivity)
  have hhalf : 0 < s / 2 := by positivity
  have hp : 2 ≤ (2 : ℝ) ^ d := by
    simpa only [pow_one] using pow_le_pow_right₀ (show (1 : ℝ) ≤ 2 by norm_num) hd
  have htEq : t = s / (2 : ℝ) ^ d := infraredScale_add_eq D j d
  have hts : t ≤ s / 2 := by
    rw [htEq]
    exact div_le_div_of_nonneg_left hs.le (by norm_num) hp
  let N := ∑' z : (Fin 2 → JetMultiIndex) × (Fin 2 → ℤ × ℤ),
    ENNReal.ofReal (‖K z.1 z.2‖ * (s / 2) ^ (∑ i, (z.1 i).order) * wt (s / 2) z.2 *
      (1 + (s / 2) * ∑ i, momentumNorm (rgIntegerDisplacement (z.2 i))))
  have hNM : N ≤ ENNReal.ofReal A * M := by
    simp only [N, M, ← ENNReal.tsum_mul_left]
    apply ENNReal.tsum_le_tsum
    intro z
    rw [← ENNReal.ofReal_mul hA.le]
    apply ENNReal.ofReal_le_ofReal
    have hh := hm s hs z.2
    have hpow : (s / 2) ^ (∑ i, (z.1 i).order) ≤ s ^ (∑ i, (z.1 i).order) :=
      pow_le_pow_left₀ hhalf.le (by linarith) _
    have hW : 0 ≤ wt (s / 2) z.2 *
        (1 + (s / 2) * ∑ i, momentumNorm (rgIntegerDisplacement (z.2 i))) :=
      mul_nonneg (Real.exp_pos _).le (by
        have hh := Finset.sum_nonneg (fun i (_ : i ∈ Finset.univ) =>
          momentumNorm_nonneg (rgIntegerDisplacement (z.2 i)))
        positivity)
    calc
      _ = (‖K z.1 z.2‖ * (s / 2) ^ (∑ i, (z.1 i).order)) *
          (wt (s / 2) z.2 * (1 + (s / 2) *
            ∑ i, momentumNorm (rgIntegerDisplacement (z.2 i)))) := by ring
      _ ≤ (‖K z.1 z.2‖ * s ^ (∑ i, (z.1 i).order)) * (A * wt s z.2) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hpow (norm_nonneg _)) hh hW (by positivity)
      _ = _ := by ring
  have hN : N < ⊤ := hNM.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hM)
  have hValidOut : S.Valid D (j + d) := by
    obtain ⟨d, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : d ≠ 0)
    exact hValid (j + d)
  obtain ⟨hR, hmass⟩ := hb D (j + d) hValidOut
    κ hκ.le hκκ₀ (s / 2) hhalf hts loc α hα K hN
  refine ⟨hR, hmass.trans ?_⟩
  refine (mul_le_mul' le_rfl hNM).trans_eq ?_
  have ht : 0 < t := div_pos D.dStar.property (by positivity)
  have hbt : 0 ≤ B * (infraredScale D (j + d) / (s / 2)) :=
    mul_nonneg hB.le (div_nonneg ht.le hhalf.le)
  rw [← mul_assoc, ← ENNReal.ofReal_mul hbt]
  congr 2
  change B * (t / (s / 2)) * A = 2 * B * A / (2 : ℝ) ^ d
  rw [htEq]
  field_simp

end TiltedIsing.Impl.RG.Packet3
