-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferencePlanarWidthCoefficientTransfer
public import TiltedIsing.Impl.RG.ReferencePlanarWeightedDifference

/-! # Assembly of the weighted finite-band differences on the chart -/

public section

open MeasureTheory
open scoped ENNReal BigOperators

namespace TiltedIsing.Impl.RG

open Classical

private theorem weightedVariation_sum_le {X A : Type*} [MeasurableSpace X]
    (W : X → ℝ≥0∞) (s : Finset A) (μ : A → VectorMeasure X ℂ) :
    (∫⁻ x, W x ∂(∑ i ∈ s, μ i).variation) ≤
      ∑ i ∈ s, ∫⁻ x, W x ∂(μ i).variation :=
  (lintegral_mono' (VectorMeasure.variation_finsetSum_le s μ) le_rfl).trans_eq
    (lintegral_finsetSum_measure s W (fun i => (μ i).variation))

private theorem weightedVariation_smul {X : Type*} [MeasurableSpace X]
    (W : X → ℝ≥0∞) (a : ℂ) (μ : VectorMeasure X ℂ) :
    (∫⁻ x, W x ∂(a • μ).variation) = ‖a‖ₑ * ∫⁻ x, W x ∂μ.variation := by
  rw [VectorMeasure.variation_smul, lintegral_smul_measure]
  rfl

/-- The weighted torus–plane coefficient error is controlled by the selected
density differences with the test pulled back through the signed ordering
and pinning maps. This retains both permutation factorials and applies to
collision strata on the pinned chart. -/
theorem referencePlanar_widthCoefficient_weightedDifference_le
    {r q f : ℕ} [Nonempty (Fin (r+q))]
    (w t : ℝ) (hw : 0 < w) (ht : 0 < t) (ht1 : 1 ≤ t)
    (M : ℕ) (h : ℤ) (n : ℕ) (χ : Fin q → Bool)
    (α : Fin f → Bool × Bool) (j : Fin f ⊕ Fin q)
    (W : ((Fin f ⊕ Fin q) → ℝ × ℝ) → ℝ≥0∞) (hW : Measurable W)
    (hM : h + (n : ℤ) ≤ M) :
    let L := w*t
    let hL := mul_pos hw ht
    let v := referencePlanar_widthTorusPotential t w ht hw
    let P := referencePlanar_widthCoefficient (r := r) w χ α h n j
    let T := referenceUV_torusCoefficient (r := r) L hL v χ α M h n j
    (∫⁻ x, W x ∂(P-T).variation) ≤
      ‖((f.factorial : ℂ) * (q.factorial : ℂ))⁻¹‖ₑ *
        ∑ p : Equiv.Perm (Fin f), ∑ u : Equiv.Perm (Fin q),
          let e := p.sumCongr u
          let j' := e j
          let χ' := χ ∘ u.symm
          ‖((r.factorial : ℂ) * (q.factorial : ℂ))⁻¹‖ₑ *
            ∑ s ∈ Finset.univ.filter (fun s : {s // s ∈ referenceUV_bareSelections r q f} =>
                referenceUV_bareRetainedWord χ' s = α ∘ p.symm),
              ∫⁻ x, ‖referencePlanar_widthSelectedDensity w χ' s j' h n x -
                referencePlanar_widthLiftedDensity w L hL M h n χ' s j' x‖ₑ *
                W (referenceUV_reanchor j' (x ∘ referenceUV_bareOutputSite s) ∘ e)
                ∂referencePlanar_barePinnedMeasure (referenceUV_bareOutputSite s j') := by
  classical
  intro L hL v P T
  have hwL : w ≤ L := by
    simpa only [mul_one, L] using mul_le_mul_of_nonneg_left ht1 hw.le
  dsimp only [P, T]
  unfold referencePlanar_widthCoefficient referenceUV_torusCoefficient
  rw [← referenceUV_symmetrizeCoefficient_sub]
  unfold referenceUV_symmetrizeCoefficient
  rw [weightedVariation_smul]
  refine mul_le_mul' le_rfl ((weightedVariation_sum_le _ _ _).trans
    (Finset.sum_le_sum fun p _ => (weightedVariation_sum_le _ _ _).trans
      (Finset.sum_le_sum fun u _ => ?_)))
  let e := p.sumCongr u
  let π (x : (Fin f ⊕ Fin q) → ℝ × ℝ) := x ∘ e
  have hπ : Measurable π := Measurable.of_eval fun i => measurable_pi_apply (e i)
  let χ' := χ ∘ u.symm
  let j' := e j
  let P' := referencePlanar_widthOrderedCoefficient (r := r) w χ' (α ∘ p.symm) h n j'
  let T' := referenceUV_torusOrderedCoefficient (r := r) L hL v χ' (α ∘ p.symm) M h n j'
  change (∫⁻ x, W x ∂((p.sign : ℂ) • (P' - T').map π).variation) ≤ _
  have hs : ‖((p.sign : ℤ) : ℂ)‖ₑ = 1 := by
    rcases Int.units_eq_one_or p.sign with hp | hp <;> simp [hp]
  rw [weightedVariation_smul, hs, one_mul]
  refine (lintegral_mono' VectorMeasure.variation_map_le le_rfl).trans ?_
  rw [lintegral_map hW hπ]
  dsimp only [P', T']
  unfold referencePlanar_widthOrderedCoefficient referenceUV_torusOrderedCoefficient
    referenceUV_anchoredCoefficient
  dsimp only [L, hL, v]
  simp_rw [referencePlanar_widthAnchoredLog_eq_lifted w t hw ht ht1 M h n χ' _ j']
  rw [← smul_sub, ← Finset.sum_sub_distrib, weightedVariation_smul]
  refine mul_le_mul' le_rfl ((weightedVariation_sum_le _ _ _).trans
    (Finset.sum_le_sum fun s _ => ?_))
  unfold referencePlanar_widthSelectedLog
  exact referencePlanar_weightedVariation_map_sub_le _
    (referencePlanar_widthSelection_tendsto w hw M h n hM χ' s j').1
    (referencePlanar_widthLiftedDensity_integrable w L hw hL hwL M h n χ' s j')
    ((referenceUV_reanchor_measurable j').comp
      (Measurable.of_eval fun i => measurable_pi_apply (referenceUV_bareOutputSite s i)))
    (W ∘ π) (hW.comp hπ)

end TiltedIsing.Impl.RG
