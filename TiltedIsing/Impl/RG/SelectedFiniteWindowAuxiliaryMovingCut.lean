-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.SelectedFiniteWindowAuxiliaryHistoryVariation
import TiltedIsing.Impl.RG.SelectedFiniteWindowAtRatioDifferenceMass

/-! # Weighted auxiliary cut limits for moving incoming words -/

public section

open Filter MeasureTheory Set
open scoped Topology ENNReal

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract

open TiltedIsing.Impl.Reference Packet7R1

/-- The retained cut at the auxiliary period converges to the signed planar
cut of the limiting tuple at the limit of the prescribed ratios.
The comparison uses the input measures' weighted variation before the
cut; no outgoing divisor or kinetic coefficient is needed. -/
theorem selectedFiniteWindowAuxiliaryCut_weightedVariation_tendsto_of_movingInput_and_ratio
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b) :
    ∃ κ₀ > 0, ∀ (i : W.weights × DressedSourceParameter s.val b) (j : ℕ)
      (z : ℝ → ℂ) (z₀ : ℂ) (hz : ‖z₀‖ < 1/4) (hzLim : Tendsto z atTop (𝓝 z₀))
      (κ : ℝ), 0 ≤ κ → κ ≤ κ₀ → ∀ {r m : ℕ} {f src : Fin (r+1) → ℕ}
        {β : ∀ k, Fin (f k) → Bool × Bool}
        (K : NativePositionRetainedSubset f β) (root : Fin (r+1))
        (dirs : ∀ k, Fin (f k) → List (Fin 2)) (hd : ∀ k l, (dirs k l).length ≤ 2)
        (hf : ∀ k, 0 < f k) (keep : Fin m → Σ k, Fin (src k)) (factor : ℂ)
        (U : {L : ℝ // 0 < L} → ∀ k, VM (f k) (src k)) (V : ∀ k, VM (f k) (src k))
        [∀ k, IsFiniteMeasure (V k).variation] (cap : ℝ≥0∞), cap ≠ ⊤ →
      let D := packet7C3SelectedChart P i
      let R := ((2 : ℝ)^j)⁻¹
      let l : Filter {L : ℝ // 0 < L} := comap Subtype.val atTop
      let T (L : {L : ℝ // 0 < L}) := packet7InitialRadius D / 2 * L.val
      let mass (L : {L : ℝ // 0 < L}) {p q : ℕ} (μ : VM p q) :=
        letI : Fact (0 < R*T L) := ⟨mul_pos (inv_pos.mpr (pow_pos zero_lt_two _))
          (mul_pos (packet7InitialRadius_half_pos D) L.property)⟩
        ∫⁻ x, referenceUV_torusSteinerWeight (R*T L) κ (R • x) ∂μ.variation
      let cut (L : {L : ℝ // 0 < L}) (Y : ∀ k, VM (f k) (src k)) :=
        letI : Fact (0 < T L) := ⟨mul_pos (packet7InitialRadius_half_pos D) L.property⟩
        K.coefficient (selectedTorusGeometryAtRatio D (z L.val) j L.val) root dirs keep Y (fun _ => 1) factor
      let plane := K.coefficient (nativePositionShellGeometryPAtRatio D j z₀) root dirs keep V (fun _ => 1) factor
      (∀ k, (∫⁻ x, referencePlanar_steinerWeight κ (R • x) ∂(V k).variation) < ⊤) →
      (∀ᶠ L in l, ∀ k, mass L (U L k) ≤ cap ∧ mass L (V k) ≤ cap) →
      (∀ k, Tendsto (fun L => mass L (U L k - V k)) l (𝓝 0)) →
      Tendsto (fun L => mass L (cut L (U L) - plane)) l (𝓝 0) := by
  obtain ⟨κ₁,hκ₁,hFixed⟩ := selectedPositionRetainedSubset_weightedVariation_tendsto_of_movingRatio P
  obtain ⟨κ₂,hκ₂,hMoving⟩ := selectedFiniteWindowSubset_weightedVariation_tendsto_of_movingInput P
  refine ⟨min κ₁ κ₂,lt_min hκ₁ hκ₂,?_⟩
  intro i j z z₀ hz hzLim κ hκ hκ₀ r m f src β K root dirs hd hf keep factor U V _ cap hcap
    D R l T mass cut plane hV hBounds hDiff
  have hR : 0 < R := inv_pos.mpr (pow_pos zero_lt_two _)
  have hGuard : ∀ᶠ L in l, ‖z L.val‖ ≤ 1/2 := by
    have hh : ‖z₀‖ < (1/2 : ℝ) := hz.trans (by norm_num)
    exact ((hzLim.comp tendsto_comap).norm.eventually (gt_mem_nhds hh)).mono fun _ h => h.le
  have hSide : ∀ᶠ L in l, ‖z L.val‖ ≤ 1/2 ∧ 1 ≤ R*L.val :=
    hGuard.and (((tendsto_const_mul_atTop_of_pos hR).2 tendsto_comap).eventually_ge_atTop 1)
  have hF : Tendsto (fun L => mass L (cut L V - plane)) l (𝓝 0) :=
    hFixed i j z z₀ hz hzLim K root dirs hd keep (fun k => ⟨.inl ⟨0,hf k⟩⟩) V (fun _ => 1) factor
      κ hκ (hκ₀.trans (min_le_left _ _)) hV
  have hM : Tendsto (fun L => mass L (cut L (U L) - cut L V)) l (𝓝 0) :=
    hMoving i j κ hκ (hκ₀.trans (min_le_right _ _)) K root dirs hd hf keep factor l id
      (z ∘ Subtype.val) U (fun _ => V) cap hcap hSide hBounds hDiff
  have hSum := hM.add hF
  rw [zero_add] at hSum
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hSum
    (fun _ => zero_le) (fun L => ?_)
  letI : Fact (0 < R*T L) := ⟨mul_pos hR (mul_pos (packet7InitialRadius_half_pos D) L.property)⟩
  let weight (x : Pos K.degree m) := referenceUV_torusSteinerWeight (R*T L) κ (R • x)
  change (∫⁻ x, weight x ∂(cut L (U L) - plane).variation) ≤
    (∫⁻ x, weight x ∂(cut L (U L) - cut L V).variation) +
      ∫⁻ x, weight x ∂(cut L V - plane).variation
  conv_lhs => rw [← sub_add_sub_cancel (cut L (U L)) (cut L V) plane]
  exact (lintegral_mono' VectorMeasure.variation_add_le le_rfl).trans_eq
    (lintegral_add_measure _ _ _)

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract
