-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferencePlanarSteinerComparison
public import TiltedIsing.Impl.RG.ReferencePlanarUniformComparison
import all TiltedIsing.Impl.RG.ReferenceUVSteinerWeight
import Mathlib.Tactic

/-! # Passing a joint degree-weighted native coefficient bound to the plane -/

public section

open MeasureTheory Filter Set
open scoped BigOperators ENNReal Topology

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG

private theorem steinerLength_empty_eq_zero {G : Type*} [PseudoMetricSpace G] [Nonempty G] :
    referenceUV_steinerLength (∅ : Finset G) = 0 := by
  classical
  obtain ⟨x⟩ := ‹Nonempty G›
  refine le_antisymm ?_ ?_
  · rw [← referenceUV_steinerLength_singleton x]
    exact referenceUV_steinerLength_mono (Finset.singleton_nonempty _) (Finset.empty_subset _)
  · unfold referenceUV_steinerLength
    apply Real.sInf_nonneg
    rintro _ ⟨Y, _, T, _, rfl⟩
    exact Finset.sum_nonneg fun e _ => steinerEdge_nonneg Y e

private theorem steinerVariation_le_liminf_of_etvDist {I : Type*} [Fintype I]
    (κ : ℝ) (hκ : 0 ≤ κ)
    (U : ℕ → VectorMeasure (I → ℝ × ℝ) ℂ) (V : VectorMeasure (I → ℝ × ℝ) ℂ)
    (hUV : Tendsto (fun k => VectorMeasure.etvDist (U k) V) atTop (𝓝 0)) :
    (∫⁻ x, referencePlanar_steinerWeight κ x ∂V.variation) ≤
      liminf (fun k => ∫⁻ x, referencePlanar_torusSteinerWeight k κ x ∂(U k).variation) atTop := by
  classical
  cases isEmpty_or_nonempty I
  · have hP (x : I → ℝ × ℝ) : referencePlanar_steinerWeight κ x = 1 := by
      simp [referencePlanar_steinerWeight, referenceUV_steinerTupleWeight,
        referenceUV_steinerWeight, steinerLength_empty_eq_zero]
    have hT (k : ℕ) (x : I → ℝ × ℝ) : referencePlanar_torusSteinerWeight k κ x = 1 := by
      simp [referencePlanar_torusSteinerWeight, referenceUV_torusSteinerWeight,
        referenceUV_steinerTupleWeight, referenceUV_steinerWeight, steinerLength_empty_eq_zero]
    simp_rw [hP, hT, lintegral_one]
    have hstep : ∀ᶠ k : ℕ in atTop, V.variation univ ≤
        (U k).variation univ + VectorMeasure.etvDist V (U k) :=
      Eventually.of_forall fun k => by
        simpa only [VectorMeasure.etvDist_zero_right, add_comm] using
          VectorMeasure.etvDist_triangle V (U k) 0
    have h := liminf_le_liminf (f := atTop) hstep (by isBoundedDefault) (by isBoundedDefault)
    change liminf (fun _ : ℕ => V.variation univ) atTop ≤
      liminf ((fun k => (U k).variation univ) + (fun k => VectorMeasure.etvDist V (U k))) atTop at h
    rw [liminf_const, ENNReal.liminf_add_of_right_tendsto_zero
      (show Tendsto (fun k => VectorMeasure.etvDist V (U k)) atTop (𝓝 0) from
        hUV.congr fun k => VectorMeasure.etvDist_comm _ _)] at h
    exact h
  · refine referencePlanar_lintegral_variation_le_liminf U V
      (hUV.congr fun k => VectorMeasure.etvDist_comm _ _) _ (referencePlanar_steinerWeight_measurable κ) _
      (fun R => Set.univ.pi fun _ : I => Metric.closedBall (0 : ℝ × ℝ) R)
      (fun R => MeasurableSet.univ_pi fun _ => Metric.isClosed_closedBall.measurableSet)
      (fun _ _ hRR' => Set.pi_mono fun _ _ =>
        Metric.closedBall_subset_closedBall (by exact_mod_cast hRR')) ?_
      (referencePlanar_steinerWeight_bdd κ) (referencePlanar_steinerWeight_eventually_le κ hκ)
    refine Set.eq_univ_of_forall fun y => Set.mem_iUnion.mpr ?_
    obtain ⟨R, hR⟩ := exists_nat_ge (∑ i, ‖y i‖)
    refine ⟨R, fun i _ => mem_closedBall_zero_iff.mpr ?_⟩
    exact (Finset.single_le_sum (fun i _ => norm_nonneg (y i)) (Finset.mem_univ i)).trans hR

/-- An eventual joint bound passes to the signed planar coefficients.
The individual finite-period coefficients may have different arities.
The torus weight is compared with the plane weight on each fixed
position box before Fatou is applied to both indices. -/
theorem selectedOrdinaryPlaneMass_le_of_etvDist
    {P : Type*} {K : P → Type*} [∀ p, Fintype (K p)]
    (f : ∀ p, K p → ℕ) (a κ : ℝ) (hκ : 0 ≤ κ)
    (U : ℕ → ∀ p k, VectorMeasure ((Fin (f p k) ⊕ Fin 0) → ℝ × ℝ) ℂ)
    (V : ∀ p k, VectorMeasure ((Fin (f p k) ⊕ Fin 0) → ℝ × ℝ) ℂ)
    (hUV : ∀ p k, Tendsto (fun L => VectorMeasure.etvDist (U L p k) (V p k)) atTop (𝓝 0))
    (B : ℝ≥0∞)
    (hB : ∀ᶠ L : ℕ in atTop, (∑' p, ∑ k, ENNReal.ofReal (a^(f p k)) *
      ∫⁻ x, referencePlanar_torusSteinerWeight L κ x ∂(U L p k).variation) ≤ B) :
    (∑' p, ∑ k, ENNReal.ofReal (a^(f p k)) *
      ∫⁻ x, referencePlanar_steinerWeight κ x ∂(V p k).variation) ≤ B := by
  let m (L : ℕ) (p : P) (k : K p) := ENNReal.ofReal (a^(f p k)) *
    ∫⁻ x, referencePlanar_torusSteinerWeight L κ x ∂(U L p k).variation
  have h := (referencePlanar_tsum_liminf_le (fun L p => ∑ k, m L p k)).trans
    ((liminf_le_limsup (by isBoundedDefault) (by isBoundedDefault)).trans
      (limsup_le_of_le (by isBoundedDefault) hB))
  refine le_trans ?_ h
  apply ENNReal.tsum_le_tsum
  intro p
  refine le_trans ?_ (referencePlanar_fintypeSum_liminf_le fun L k => m L p k)
  refine Finset.sum_le_sum fun k _ => ?_
  dsimp only [m]
  rw [ENNReal.liminf_const_mul_of_ne_top ENNReal.ofReal_ne_top]
  exact mul_le_mul' le_rfl (steinerVariation_le_liminf_of_etvDist κ hκ _ _ (hUV p k))

end TiltedIsing.Impl.Reference.Packet7R1
