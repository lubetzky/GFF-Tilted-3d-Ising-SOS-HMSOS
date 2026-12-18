-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.NativeUVInputC3PinnedInputShellIncrement
public import TiltedIsing.Impl.Reference.NativeUVInputC3TopCoefficientVolume
public import TiltedIsing.Impl.RG.ReferencePlanarLocalConvergence
import all TiltedIsing.Impl.Reference.NativeUVInputC3PinnedInputShellNative
import TiltedIsing.Impl.Reference.NativeUVInputCompactGaussian
import TiltedIsing.Impl.RG.ReferencePlanarTestedIncrementLimit

/-! # The actual plane increment as the limit of the native shell increment -/

public section

open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace TiltedIsing.Impl.Reference

open TiltedIsing.Impl.RG

set_option backward.isDefEq.respectTransparency false in
/-- The actual native finite-cutoff increment tends, on a fixed signed
output chart, to the difference of the actual plane coefficients. -/
theorem nativeUVC3PinnedInputShellIncrement_pair_tendsto_planeCoefficientDifference
    {r q d : ℕ} [Nonempty (Fin (r+q))] (a : ℝ) (ha : 0 < a)
    (top : NativeUVC3TopDilation) (M h : ℕ) (hM : h < M)
    (χ : Fin q → Bool) (u : Finset (Fin (2*d))) (β : Fin u.card → Bool × Bool)
    (j : Fin u.card ⊕ Fin q) (L₀ : ℝ) [Fact (0 < L₀)]
    (F : ((Fin u.card ⊕ Fin q) → ℝ × ℝ) → ℂ) (hF : Measurable F)
    (B : ℝ) (hB : ∀ x, ‖F x‖ ≤ B) :
    let L := referencePlanar_side
    let hL := referencePlanar_side_pos
    letI (k : ℕ) : Fact (0 < L k) := ⟨hL k⟩
    let D k := nativeUVC3PinnedInputShellIncrement (r := r) (L k) (hL k) M h
      (nativeUVC3PinnedTorusInputs (L k) a (hL k) ha top (h+1) M) χ u β j
    let P k := nativeUVC3TopPlaneCoefficient (r := r) top a k M χ β j
    let mul := ContinuousLinearMap.mul ℝ ℂ
    Tendsto (fun k => ∫ᵛ y, F y ∂[mul; referenceUV_wrappedCoefficientReanchor L₀ j (D k)])
      atTop (𝓝 (∫ᵛ y, F y ∂[mul; referenceUV_wrappedCoefficientReanchor L₀ j (P h - P (h+1))])) := by
  intro L hL D P mul
  letI (k : ℕ) : Fact (0 < L k) := ⟨hL k⟩
  let T (k l : ℕ) := nativeUVC3TopCoefficient (L k) a (hL k) ha top l M r χ β j
  have hvar (l : ℕ) (hl : l ≤ M) :
      Tendsto (fun k => (P l - T k l).variation Set.univ) atTop (𝓝 0) := by
    apply ENNReal.tendsto_nhds_zero.mpr
    intro c hc
    obtain ⟨L₁, H⟩ := nativeUVC3TopCoefficient_volume_on_interval (r := r)
      ha le_rfl top l M hl χ β j c hc
    filter_upwards [referencePlanar_side_tendsto.eventually_ge_atTop L₁] with k hk
    exact (H (L k) (hL k) hk a ⟨le_rfl, le_rfl⟩).le
  have hl : h ≤ M := by omega
  have hu : h+1 ≤ M := by omega
  letI : IsFiniteMeasure (P h).variation := topPlaneCoefficient_finiteVariation a ha top h M hl χ β j
  letI : IsFiniteMeasure (P (h+1)).variation := topPlaneCoefficient_finiteVariation a ha top (h+1) M hu χ β j
  letI : IsFiniteMeasure (P h - P (h+1)).variation := isFiniteMeasure_of_le _ VectorMeasure.variation_sub_le
  have hz : Tendsto (fun k => ((P h - P (h+1)) - (T k h - T k (h+1))).variation Set.univ) atTop (𝓝 0) := by
    have H := (hvar h hl).add (hvar (h+1) hu)
    simp only [add_zero] at H
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds H
      (.of_forall fun _ => zero_le) (.of_forall fun k => ?_)
    rw [show (P h - P (h+1)) - (T k h - T k (h+1)) = (P h - T k h) - (P (h+1) - T k (h+1)) by abel]
    exact (VectorMeasure.variation_sub_le (μ := P h - T k h) (ν := P (h+1) - T k (h+1)) Set.univ).trans_eq
      (Measure.add_apply ..)
  refine (referencePlanar_wrappedPair_tendsto_of_variation L₀ j F hF B hB _ _ hz).congr'
    (.of_forall fun k => ?_)
  have hs : 1 ≤ L k := by
    change 1 ≤ (k : ℝ) + 1
    linarith [Nat.cast_nonneg (α := ℝ) k]
  have hv : Continuous (nativeUVTorusPotential (L k) a (hL k) ha) := by
    obtain ⟨_, _, _, _, _, _, H⟩ := nativeUVTorusPotential_uniformBounds_on_interval a a 0 ha
      le_rfl le_rfl
    exact (H a le_rfl le_rfl (L k) (hL k) hs).continuous
  have he : T k h - T k (h+1) = D k :=
    nativeUVC3TopCoefficient_sub_eq_pinnedInputShellIncrement (L k) a (hL k) ha hs hv top M h hM χ u β j
  dsimp only
  rw [he]

end TiltedIsing.Impl.Reference
