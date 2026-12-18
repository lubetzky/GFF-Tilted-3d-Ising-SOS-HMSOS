-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeBoundsSourceRemainder
public import TiltedIsing.Impl.RG.JetKernelOneStepF54Sampling

import Mathlib.Tactic

/-! # Source localization from the spatial reserve on the chart -/

public section

open scoped ENNReal BigOperators

namespace TiltedIsing.Impl.RG.Packet3

private theorem sourceDistance_le_diameter (x : Fin 2 → ℤ × ℤ) (i : Fin 2) :
    momentumNorm (rgIntegerDisplacement (x i)) ≤
      Real.sqrt 2 * jetPositionDiameter (sourceBilinearAnchor x).val := by
  refine (momentumNorm_le_sqrt_two_mul_productNorm _).trans ?_
  exact mul_le_mul_of_nonneg_left
    (jetAnchoredPosition_norm_le_diameter (sourceBilinearAnchor x) i.succ) (Real.sqrt_nonneg _)

/-- One dyadic step of the stretched weight pays the source-relative
first moment at constant cost. The positions of both ordered fields
are measured from the source. -/
theorem sourceBilinear_moment_halfScale (κ : ℝ) (hκ : 0 < κ) :
    ∃ C : ℝ, 0 < C ∧ ∀ s : ℝ, 0 < s → ∀ x : Fin 2 → ℤ × ℤ,
      jetPositionWeight κ (s / 2) (sourceBilinearAnchor x).val *
        (1 + (s / 2) * ∑ i, momentumNorm (rgIntegerDisplacement (x i))) ≤
      C * jetPositionWeight κ s (sourceBilinearAnchor x).val := by
  obtain ⟨C, hC, hM⟩ := jetPositionWeight_scale_moment κ hκ
  refine ⟨1 + 2 * Real.sqrt 2 * C, by positivity, ?_⟩
  intro s hs x
  let X := (sourceBilinearAnchor x).val
  let t := s / 2
  have ht : 0 ≤ t := by positivity
  have hW := jetPositionWeight_scale_mono X hκ.le (show t ≤ s by dsimp [t]; linarith)
  have hT := hM s t hs ht (by dsimp [t]; linarith) 3 X 1 (by decide)
  rw [pow_one] at hT
  have hD : (∑ i : Fin 2, momentumNorm (rgIntegerDisplacement (x i))) ≤
      2 * Real.sqrt 2 * jetPositionDiameter X := by
    rw [Fin.sum_univ_two, mul_assoc]
    simpa only [two_mul] using add_le_add (sourceDistance_le_diameter x 0)
      (sourceDistance_le_diameter x 1)
  change jetPositionWeight κ t X *
    (1 + t * ∑ i : Fin 2, momentumNorm (rgIntegerDisplacement (x i))) ≤ _
  calc
    _ ≤ jetPositionWeight κ t X *
        (1 + t * (2 * Real.sqrt 2 * jetPositionDiameter X)) :=
      mul_le_mul_of_nonneg_left (add_le_add_right (mul_le_mul_of_nonneg_left hD ht) 1)
        (Real.exp_pos _).le
    _ = jetPositionWeight κ t X + (2 * Real.sqrt 2) *
          ((t * jetPositionDiameter X) * jetPositionWeight κ t X) := by ring
    _ ≤ jetPositionWeight κ s X + (2 * Real.sqrt 2) * (C * jetPositionWeight κ s X) :=
      add_le_add hW (mul_le_mul_of_nonneg_left hT (by positivity))
    _ = _ := by ring

private theorem infraredScale_add_eq (D : InfraredShellData) (j d : ℕ) :
    infraredScale D (j + d) = infraredScale D j / (2 : ℝ) ^ d := by
  rw [infraredScale, infraredScale, div_div, pow_add]

/-- On the chart the source-bilinear subtraction gains the full
dyadic scale ratio with a single anchored kernel norm at the input.
The constants are fixed before the two scales and the ordered sector. -/
theorem sourceBilinear_f54_spatialGain (D : AdaptedInfraredCutoffData) :
    ∃ κ₀ : ℝ, 0 < κ₀ ∧ ∀ κ : ℝ, 0 < κ → κ ≤ κ₀ →
      ∃ C : ℝ, 0 < C ∧
      ∀ j d : ℕ, 1 ≤ d →
      ∀ (loc : Loc) (α : Fin 2 → Fin 4), (α 0).val % 2 ≠ (α 1).val % 2 →
      ∀ (K : (Fin 2 → JetMultiIndex) → (Fin 2 → ℤ × ℤ) → ℂ),
      let wt (s : ℝ) (x : Fin 2 → ℤ × ℤ) :=
        jetPositionWeight κ s (sourceBilinearAnchor x).val
      let s := infraredScale D.shell j
      let t := infraredScale D.shell (j + d)
      let M := ∑' z : (Fin 2 → JetMultiIndex) × (Fin 2 → ℤ × ℤ),
        ENNReal.ofReal (‖K z.1 z.2‖ * s ^ (∑ i, (z.1 i).order) * wt s z.2)
      M < ⊤ →
      let R := @sourceBilinearSpatialRemainder (jetF54SamplingKernel D) D.shell (j + d) K
      (∀ q : Fin 2 → ℝ × ℝ,
        (∀ i, momentumNorm (q i) ≤ jetEnlargedSamplingRadius D (j + d)) →
        sourceBilinearSymbol α R q =
          loc.remainder (n := 2) (m := 1) α (sourceBilinearSymbol α K) q) ∧
      (∑' z : (Fin 2 → JetMultiIndex) × (Fin 2 → ℤ × ℤ),
        ENNReal.ofReal (‖R z.1 z.2‖ * t ^ (∑ i, (z.1 i).order) * wt t z.2)) ≤
        ENNReal.ofReal (C / (2 : ℝ) ^ d) * M := by
  let sampling : JetSamplingKernel := jetF54SamplingKernel D
  obtain ⟨B, κ₀, hB, hκ₀, hb⟩ := sourceBilinear_spatialRemainder
  refine ⟨κ₀, hκ₀, ?_⟩
  intro κ hκ hκκ₀
  obtain ⟨A, hA, hm⟩ := sourceBilinear_moment_halfScale κ hκ
  refine ⟨2 * B * A, by positivity, ?_⟩
  intro j d hd loc α hα K wt s t M hM R
  have hs : 0 < s := div_pos D.shell.dStar.property (by positivity)
  have hhalf : 0 < s / 2 := by positivity
  have hp : 2 ≤ (2 : ℝ) ^ d := by
    simpa only [pow_one] using pow_le_pow_right₀ (show (1 : ℝ) ≤ 2 by norm_num) hd
  have htEq : t = s / (2 : ℝ) ^ d := infraredScale_add_eq D.shell j d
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
  obtain ⟨hR, hmass⟩ := hb D.shell (j+d) (jetF54SamplingKernel_valid D (j+d))
    κ hκ.le hκκ₀ (s / 2) hhalf hts loc α hα K hN
  have hπ : jetEnlargedSamplingRadius D (j + d) ≤ Real.pi := by
    linarith [(jetEnlargedSamplingRadius_valid_of_adaptedCutoff D (j + d)).2, Real.pi_pos]
  refine ⟨fun q hq => hR _ le_rfl hπ q hq, hmass.trans ?_⟩
  refine (mul_le_mul' le_rfl hNM).trans_eq ?_
  have ht : 0 < t := div_pos D.shell.dStar.property (by positivity)
  have hbt : 0 ≤ B * (infraredScale D.shell (j + d) / (s / 2)) :=
    mul_nonneg hB.le (div_nonneg ht.le hhalf.le)
  rw [← mul_assoc, ← ENNReal.ofReal_mul hbt]
  congr 2
  change B * (t / (s / 2)) * A = 2 * B * A / (2 : ℝ) ^ d
  rw [htEq]
  field_simp

end TiltedIsing.Impl.RG.Packet3
