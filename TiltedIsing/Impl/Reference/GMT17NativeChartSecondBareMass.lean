-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17NativeChartSecondHighDegree
public import TiltedIsing.Impl.Reference.GMT17NativeChartEndpointAdmission
import all TiltedIsing.Impl.Reference.GMT17NativeChartEndpointMass
import all TiltedIsing.Impl.RG.CommonSignedTreeBoundsKernelEndpointSeed
import TiltedIsing.Impl.Reference.GMT17NativePlaneTopOrders
import TiltedIsing.Impl.RG.JetKernelTruncation
import Mathlib.Tactic

/-! # The checkerboard endpoint pays twice above four legs -/

public section

namespace TiltedIsing.Impl.Reference.GMT17Native

open TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Packet3
open scoped ENNReal

private theorem chartBare_sector_norm_le_of_activity (a a₀ : ℝ) {n : ℕ} (hn : 4 < n)
    (h0 : 0 < bareCoordinate a₀) (ha : |bareCoordinate a| ≤ bareCoordinate a₀)
    (l : Fin n → JetLeg) (x : Fin n → Position) :
    ‖(chartCellBare a).value n l x‖ ≤
      (|bareCoordinate a| / bareCoordinate a₀) ^ 2 * ‖(chartCellBare a₀).value n l x‖ := by
  by_cases hp : 2 ≤ n ∧ Even n ∧ InfraredBalancedLabels (fun i => (l i).1)
  · have hdeg := chartDegree n ⟨hp.1, hp.2.1⟩
    let k := n / 2 - 1
    have hn' : n = 2 * (k + 1) := hdeg.symm
    have hk : 2 ≤ k := by omega
    clear hp
    revert l x
    rw [hn']
    intro l x
    by_cases hj : ∀ i, (l i).2 = JetMultiIndex.zero
    · have hl : l = fun i => ((l i).1, JetMultiIndex.zero) :=
        funext (fun i => Prod.ext rfl (hj i))
      let γ := fun i : Fin (2 * (k + 1)) => (l i).1
      have he₁ := chartCellBare_value_norm a k γ x
      have he₂ := chartCellBare_value_norm a₀ k γ x
      have hL : l = fun i => (γ i, JetMultiIndex.zero) := hl
      rw [hL, he₁, he₂, planeBare_eq_coordinate_pow_mul, planeBare_eq_coordinate_pow_mul]
      simp only [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos h0]
      let v := |bareCoordinate a| / bareCoordinate a₀
      have hv : 0 ≤ v := div_nonneg (abs_nonneg _) h0.le
      have hv₁ : v ≤ 1 := (div_le_one h0).2 ha
      have he : |bareCoordinate a| = v * bareCoordinate a₀ := by
        dsimp only [v]
        exact (div_mul_cancel₀ _ h0.ne').symm
      change _ ≤ v ^ 2 * _
      rw [he, mul_pow]
      have hp : v ^ k ≤ v ^ 2 := by
        have hh : v ^ k = v ^ 2 * v ^ (k - 2) := by
          rw [← pow_add, show 2 + (k - 2) = k by omega]
        rw [hh]
        exact mul_le_of_le_one_right (sq_nonneg _) (pow_le_one₀ hv hv₁)
      calc
        _ = v ^ k * (((2 * (k + 1)).factorial : ℝ) *
            (bareCoordinate a₀ ^ k * ‖planeBareUnit k (chartPinnedPlaneWord γ x)‖)) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right hp (by positivity)
    · simp [chartCellBare, hj]
  · simp [(chartCellBare a).support n l hp x, (chartCellBare a₀).support n l hp x]

/-- The sextic-and-higher bare kernel has a quadratic norm on the
same degree and spatial weights that bound the full bare interaction. -/
theorem chartBare_higherDegree_normAt_le_of_reference (a a₀ : ℝ) {κ b s : ℝ}
    (hs : 0 ≤ s) (h0 : 0 < bareCoordinate a₀) (ha : |bareCoordinate a| ≤ bareCoordinate a₀) :
    (chartHigherDegree (chartCellBare a)).normAt κ b s ≤
      ENNReal.ofReal ((|bareCoordinate a| / bareCoordinate a₀) ^ 2) *
        (chartCellBare a₀).normAt κ b s := by
  rw [(chartHigherDegree (chartCellBare a)).normAt_eq_coefficientMass,
    (chartCellBare a₀).normAt_eq_coefficientMass, ← ENNReal.tsum_mul_left]
  apply ENNReal.tsum_le_tsum
  intro i
  simp only [JetKernel.coefficientNormMass, chartHigherDegree]
  by_cases h : 4 < i.1 + 2
  · rw [ite_eq_left h]
    have hh := chartBare_sector_norm_le_of_activity a a₀ h h0 ha i.2.1 i.2.2.val
    have hw : 0 ≤ s ^ jetWordOrder i.2.1 * jetPositionWeight κ s i.2.2.val :=
      mul_nonneg (pow_nonneg hs _) (Real.exp_nonneg _)
    let A := ENNReal.ofReal (b ^ (i.1 + 2) * s ^ ((i.1 + 2 : ℝ) / 2 - 2)) *
      ((i.1 + 2).factorial : ENNReal)⁻¹
    let t := (|bareCoordinate a| / bareCoordinate a₀) ^ 2
    let u := ‖(chartCellBare a₀).value (i.1 + 2) i.2.1 i.2.2.val‖ *
      (s ^ jetWordOrder i.2.1 * jetPositionWeight κ s i.2.2.val)
    have htu := mul_le_mul_of_nonneg_right hh hw
    rw [mul_assoc] at htu
    change _ ≤ t * u at htu
    change A * _ ≤ ENNReal.ofReal t * (A * ENNReal.ofReal u)
    calc
      _ ≤ A * ENNReal.ofReal (t * u) := mul_le_mul' le_rfl (ENNReal.ofReal_le_ofReal htu)
      _ = _ := by rw [ENNReal.ofReal_mul (show 0 ≤ t from sq_nonneg _)]; ac_rfl
  · simp [h]

/-- Both bare activity budgets on the actual checkerboard endpoint,
with no lower bound on the nonzero coupling. -/
theorem chartBare_second_input_budgets (κ b s : ℝ) (hκ : 0 < κ) (hb : 1 ≤ b) (hs : 0 < s) :
    ∃ r X Y : ℝ, 0 < r ∧ 0 ≤ X ∧ 0 ≤ Y ∧
      ∀ a : ℝ, |bareCoordinate a| ≤ r →
        (chartCellBare a).normAt κ b s ≤ ENNReal.ofReal (X * |bareCoordinate a|) ∧
        (chartHigherDegree (chartCellBare a)).normAt κ b s ≤
          ENNReal.ofReal (Y * |bareCoordinate a| ^ 2) := by
  let ε : ConditionalRGDegreeParameter := ⟨min b⁻¹ (1 / 2), by
    refine ⟨lt_min (inv_pos.mpr (zero_lt_one.trans_le hb)) (by norm_num), ?_⟩
    exact (min_le_right _ _).trans_lt (by norm_num)⟩
  obtain ⟨r, X, hr, hX, H⟩ := chartPhysicalBare_endpointNorm_le ε ⟨s, hs⟩ ⟨κ, hκ⟩
  let R := min (32 * r) 1
  have hR : 0 < R := lt_min (by positivity) zero_lt_one
  let a₀ := plaquetteParameter R
  have ha₀ : bareCoordinate a₀ = R := bareCoordinate_plaquetteParameter
    (by dsimp only [R]; linarith [min_le_right (32 * r) (1 : ℝ)])
  have hε : b ≤ ε.val⁻¹ := by
    have hh : ε.val ≤ b⁻¹ := min_le_left _ _
    simpa only [inv_inv] using inv_anti₀ ε.property.1 hh
  have hbare (a : ℝ) (ha : |bareCoordinate a| ≤ R) :
      (chartCellBare a).normAt κ b s ≤ ENNReal.ofReal ((X / 32) * |bareCoordinate a|) := by
    have he := (chartPhysicalBare a).initialMomentNorm_le_endpointNorm ε ⟨s, hs⟩ ⟨κ, hκ⟩ b
      (zero_le_one.trans hb) hε
    rw [chartPhysicalBare_toJetKernel] at he
    refine ((normAt_le_initialMomentNorm _ _ _ _ hs.le).trans he).trans ?_
    have ha' : |bareCoordinate a| / 32 ≤ r := by linarith [ha.trans (min_le_left _ _)]
    exact (H a ha').trans_eq (by congr 1; ring)
  refine ⟨R, X / 32, (X / 32) / R, hR, by positivity, by positivity, fun a ha => ⟨hbare a ha, ?_⟩⟩
  have h₀ : (chartCellBare a₀).normAt κ b s ≤ ENNReal.ofReal (X / 32 * R) := by
    have h : |bareCoordinate a₀| = R := by rw [ha₀, abs_of_pos hR]
    simpa only [h] using hbare a₀ h.le
  refine (chartBare_higherDegree_normAt_le_of_reference a a₀ hs.le (ha₀.symm ▸ hR)
    (ha₀.symm ▸ ha)).trans ?_
  rw [ha₀]
  refine (mul_le_mul' le_rfl h₀).trans_eq ?_
  rw [← ENNReal.ofReal_mul (sq_nonneg _)]
  congr 1
  field_simp [hR.ne']

end TiltedIsing.Impl.Reference.GMT17Native
