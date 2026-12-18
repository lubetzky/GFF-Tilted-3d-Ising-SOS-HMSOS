-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.DensitySelectedSeedDefect

/-! # Restricting the initial chart to the projected memory weights -/

public section

namespace TiltedIsing.Impl.RG

open Filter Lozenge MeasureTheory Weak51
open scoped ENNReal

/-- Weakening the spatial or field weight preserves the same bare and defect
bounds, including at the zero-weight quadratic contact. -/
theorem HmsosSampledOneSourceInitialAt.monoWeights
    {D : AdaptedInfraredCutoffData} {κ ρ κ' ρ' C d : ℝ} {U : SourceRGRawKernel}
    (H : HmsosSampledOneSourceInitialAt D κ ρ C d U)
    (hκ : κ' ≤ κ) (hρ₀ : 0 ≤ ρ') (hρ : ρ' ≤ ρ) :
    Nonempty (HmsosSampledOneSourceInitialAt D κ' ρ' C d U) := by
  have hρNN := hρ₀.trans hρ
  let s := infraredScale D.shell 0
  have hs : 0 < s := div_pos D.shell.dStar.property (by positivity)
  let w := sourceRGRawAnchoredRemainderWeight 0 κ ρ s
  let w' := sourceRGRawAnchoredRemainderWeight 0 κ' ρ' s
  have h₀ i : 0 ≤ w' i := by
    unfold w' sourceRGRawAnchoredRemainderWeight sourceRGRawRemainderWeight
      sourceRGRawSourceWeight jetPositionWeight
    split <;> positivity
  have hle i : w' i ≤ w i := by
    unfold w' w sourceRGRawAnchoredRemainderWeight sourceRGRawRemainderWeight
      sourceRGRawSourceWeight jetPositionWeight
    have hm : 0 ≤ if i.1 + jetWordOrder i.2.1 = 0 then
        s * ∑ l, ‖rgIntegerDisplacement (i.2.2 l)‖ else 1 := by
      split <;> positivity
    gcongr <;> positivity
  let q i := w' i / w i
  have hq (i) : ‖(q i : ℂ)‖ ≤ 1 := by
    have hw := (h₀ i).trans (hle i)
    rw [Complex.norm_real, Real.norm_of_nonneg (div_nonneg (h₀ i) hw)]
    rcases hw.eq_or_lt with hz | hz
    · simp [← hz]
    · exact (div_le_one hz).2 (hle i)
  have hmul i : q i * w i = w' i := by
    by_cases hi : w i = 0
    · have hzero := le_antisymm ((hle i).trans_eq hi) (h₀ i)
      simp [hi, hzero]
    · exact div_mul_cancel₀ _ hi
  let f (v : SourceRGRawSourceSpace) (i : SourceRGRawSourceIndex) := (q i : ℂ) * v i
  have hnorm (v : SourceRGRawSourceSpace) i : ‖f v i‖ ≤ ‖v i‖ := by
    change ‖(q i : ℂ) * v i‖ ≤ ‖v i‖
    rw [norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) (hq i)
  let map (v : SourceRGRawSourceSpace) : SourceRGRawSourceSpace := ⟨f v, memℓp_gen (by
    simp only [ENNReal.toReal_one, Real.rpow_one]
    have h := (lp.memℓp v).summable (by simp : 0 < (1 : ℝ≥0∞).toReal)
    exact (by simpa only [ENNReal.toReal_one, Real.rpow_one] using h :
      Summable (fun i => ‖v i‖)).of_nonneg_of_le (fun i => norm_nonneg _) (hnorm v))⟩
  have hmap (v : SourceRGRawSourceSpace) : ‖map v‖ ≤ ‖v‖ :=
    lp.norm_mono one_ne_zero (hnorm v)
  have hsub (v u : SourceRGRawSourceSpace) : map v - map u = map (v - u) := by
    ext i
    change f v i - f u i = f (v - u) i
    exact (mul_sub (q i : ℂ) (v i) (u i)).symm
  refine ⟨⟨H.bare, map H.bareState, map H.state, ?_, H.bare_quadratic,
    (hmap _).trans H.bare_bound, ?_, ?_⟩⟩
  · intro i
    change (q i : ℂ) * H.bareState i = _
    rw [H.bare_coord, ← mul_assoc, ← Complex.ofReal_mul, hmul]
  · intro i
    change (q i : ℂ) * H.state i = _
    rw [H.state_coord, ← mul_assoc, ← Complex.ofReal_mul, hmul]
  · rw [hsub]
    exact (hmap _).trans H.defect

/-- The selected seed estimate keeps one constant when the receiving chart
uses smaller spatial and degree weights. -/
theorem P188.Selection.InitialSingletonRemainder.monoWeights
    {F : Family} {W : CoefficientRgCompactLiquidWeightSet} {support : P188.Pos}
    {P : P188.Selection F W support} {κ ρ κ' ρ' : ℝ}
    (H : P.InitialSingletonRemainder κ ρ) (hκ : κ' ≤ κ) (hρ₀ : 0 ≤ ρ') (hρ : ρ' ≤ ρ) :
    P.InitialSingletonRemainder κ' ρ' := by
  obtain ⟨C, hC, hAt⟩ := H
  refine ⟨C, hC, ?_⟩
  unfold P188.Along at hAt ⊢
  filter_upwards [hAt] with β hAt
  intro h ξ i sites r
  obtain ⟨hSeed⟩ := hAt h ξ i sites r
  exact hSeed.monoWeights hκ hρ₀ hρ

end TiltedIsing.Impl.RG
