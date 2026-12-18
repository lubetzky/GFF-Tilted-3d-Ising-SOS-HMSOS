-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.SelectedFiniteWindowAuxiliaryLiftTuplePeriod
import all TiltedIsing.Impl.RG.SelectedFiniteWindowAuxiliaryLiftTuplePeriod
import all TiltedIsing.Impl.RG.SelectedFiniteWindowOrdinaryLiftCutoff
import all TiltedIsing.Impl.RG.SelectedFiniteWindowLocalLift
import all TiltedIsing.Impl.RG.FiniteWindowLiftProofs

/-! # Cutoff variation of the positive bare seed at fixed physical period -/

public section

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow

open TiltedIsing.Impl.Reference Packet7R1

private theorem liftedSeed_spatialVariation_le {f : ℕ}
    (L : ℝ) [Fact (0 < L)] (k o : Slots f 0) (κ a : ℝ) :
    ∃ B : ℝ≥0∞, B < ⊤ ∧ ∀ V : VM f 0,
      (∫⁻ x, referencePlanar_steinerWeight κ (a • x)
        ∂((treeLift L k (referenceUV_wrappedCoefficientReanchor L k V)).map
          (referenceUV_reanchor o)).variation) ≤ B * V.variation univ := by
  let : Nonempty (Slots f 0) := ⟨o⟩
  let R : ℕ := ⌈‖a‖ * (4*((f : ℝ) + ((0 : ℕ) : ℝ))^2*(L/2))⌉₊
  obtain ⟨B,hB,hBox⟩ := referencePlanar_steinerWeight_bdd (I := Slots f 0) κ R
  refine ⟨B,hB.lt_top,fun V => ?_⟩
  let G (x : Pos f 0) := referencePlanar_steinerWeight κ (a • x)
  have hG : Measurable G := (referencePlanar_steinerWeight_measurable κ).comp
    (measurable_const_smul _)
  refine (lintegral_mono' VectorMeasure.variation_map_le le_rfl).trans ?_
  rw [lintegral_map hG (referenceUV_reanchor_measurable o), ← lintegral_const]
  apply finiteWindowTreeLift_weightedVariation_le_of_best L k V
    (fun _ => B) (G ∘ referenceUV_reanchor o) measurable_const
    (hG.comp (referenceUV_reanchor_measurable o))
  intro x b hb
  let y := referenceUV_wrapReanchor L k x
  have hy (i : Slots f 0) : ‖y i‖ ≤ L/2 := by
    simpa only [y, referenceUV_wrapReanchor, Function.comp_apply, dist_zero_right] using
      Metric.mem_closedBall.mp (referenceUV_squareCellLift_mem_closedBall L
        (referenceUV_relativeTorusPositions L k x i))
  apply hBox
  intro i _
  rw [Metric.mem_closedBall,dist_zero_right]
  change ‖a • (moved L b y i - moved L b y o)‖ ≤ (R : ℝ)
  rw [norm_smul]
  exact (mul_le_mul_of_nonneg_left (finiteWindowBest_displacement_le_of_wrappedRadius
    L k i o y (L/2) (half_pos (Fact.out : 0 < L)).le hy b hb) (norm_nonneg a)).trans
    (Nat.le_ceil _)

/-- At a fixed physical period the same bare cutoff limit works for
every Steiner weight and dilation. The bound on minimizing lifts depends
on the fixed period and degree. -/
theorem finiteWindow_ordinaryLift_cutoff_tendsto_in_spatialVariation
    (D : AdaptedInfraredCutoffData) {L : ℝ} (hL : 1 ≤ L)
    (hSize : 1 ≤ (packet7InitialRadius D / 2) * L)
    (r f : ℕ) (hr : 0 < r) (hf : 2 ≤ f) (he : Even f)
    (β : Fin f → Bool × Bool) (o : Slots f 0) :
    let w (N : ℕ) : Window := ⟨D,L,zero_lt_one.trans_le hL,N⟩
    ∃ V : VM f 0, (∀ κ a : ℝ, (∫⁻ x, referencePlanar_steinerWeight κ (a • x)
        ∂V.variation) < ⊤) ∧
      ∀ κ a : ℝ, Tendsto (fun N => ∫⁻ x, referencePlanar_steinerWeight κ (a • x)
        ∂((lift (w N) r Fin.elim0 β o).plane - V).variation) atTop (𝓝 0) := by
  classical
  intro w
  let : Fact (0 < L) := ⟨zero_lt_one.trans_le hL⟩
  obtain ⟨U,hFin,hCut,_⟩ := finiteWindow_ordinaryLift_cutoff_tendsto_etvDist
    D hL hSize r f hr hf he β o
  let C (N : ℕ) (k : Slots f 0) := (lift (w N) r Fin.elim0 β k).torus
  let R : Pos f 0 → Pos f 0 := referenceUV_reanchor o
  let a₀ : ℂ := ((f : ℕ) : ℂ)⁻¹
  let V := a₀ • ∑ k, (treeLift L k (U k)).map R
  have hWrapC (N : ℕ) (k : Slots f 0) :
      referenceUV_wrappedCoefficientReanchor L k (C N k) = C N k := by
    simp only [C, lift, referenceUV_symmetrizeCoefficient,
      referenceUV_wrappedCoefficientReanchor_smul, map_sum]
    congr 1
    refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun t _ => ?_
    rw [referenceUV_wrappedMeasure_map_permutations L k p t,
      referenceUV_wrappedCoefficientReanchor_comp_of_even L he]
  have hWrapU (k : Slots f 0) :
      referenceUV_wrappedCoefficientReanchor L k (U k) = U k :=
    wrapped_limit_fixed L k (fun N => C N k) (U k) (fun N => hWrapC N k) (hCut k)
  have hFinC (N : ℕ) (k : Slots f 0) : IsFiniteMeasure (C N k).variation := by
    let M (γ : Fin 0 → Bool) (α : Fin f → Bool × Bool) (i : Slots f 0) :=
      referenceUV_wrappedCoefficientReanchor L i (ordered (w N) r γ α i)
    have hM γ α i : IsFiniteMeasure (M γ α i).variation := by
      let : IsFiniteMeasure (ordered (w N) r γ α i).variation :=
        ordered_finiteVariation (w N) r γ α i hL
      exact isFiniteMeasure_of_le _ (referenceUV_wrappedCoefficientReanchor_variation_le L i _)
    exact referenceUV_symmetrizeCoefficient_finiteVariation M hM Fin.elim0 β k
  refine ⟨V, ?_, ?_⟩
  · intro κ a
    rw [VectorMeasure.variation_smul, lintegral_smul_measure]
    refine ENNReal.mul_lt_top ENNReal.coe_lt_top ?_
    refine (referenceUV_weightedVariation_finsetSum_le Finset.univ _ _).trans_lt
      (ENNReal.sum_lt_top.mpr fun k _ => ?_)
    let : IsFiniteMeasure (U k).variation := hFin k
    have h := treeLift_wrapped_reanchored_planarMass_lt_top L Fact.out k o (U k) κ a
    rwa [hWrapU k] at h
  · intro κ a
    choose B hB hBound using fun k : Slots f 0 => liftedSeed_spatialVariation_le L k o κ a
    let W (x : Pos f 0) := referencePlanar_steinerWeight κ (a • x)
    let E (N : ℕ) (k : Slots f 0) := B k * VectorMeasure.etvDist (C N k) (U k)
    have hE (k : Slots f 0) : Tendsto (fun N => E N k) atTop (𝓝 0) := by
      simpa only [E, mul_zero] using ENNReal.Tendsto.const_mul (hCut k) (Or.inr (hB k).ne)
    have hSum : Tendsto (fun N => ∑ k, E N k) atTop (𝓝 0) := by
      simpa only [Finset.sum_const_zero] using tendsto_finsetSum Finset.univ (fun k _ => hE k)
    have hTotal := ENNReal.Tendsto.const_mul (a := ‖a₀‖ₑ) hSum (Or.inr enorm_ne_top)
    rw [mul_zero] at hTotal
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hTotal
      (fun _ => zero_le) fun N => ?_
    have hRead : (lift (w N) r Fin.elim0 β o).plane =
        a₀ • ∑ k, (treeLift L k (C N k)).map R := by
      simpa only [Nat.add_zero] using finiteWindowLift_plane_eq_lift_wrapped (w N) r hL Fin.elim0 β o
    have hRow (k : Slots f 0) :
        (treeLift L k (C N k)).map R - (treeLift L k (U k)).map R =
          (treeLift L k (referenceUV_wrappedCoefficientReanchor L k (C N k - U k))).map R := by
      let : IsFiniteMeasure (C N k).variation := hFinC N k
      let : IsFiniteMeasure (U k).variation := hFin k
      let : IsFiniteMeasure (C N k - U k).variation :=
        isFiniteMeasure_of_le _ VectorMeasure.variation_sub_le
      have hAdd := treeLift_add_of_finiteVariation L k (C N k - U k) (U k)
      rw [sub_add_cancel, ← sub_eq_iff_eq_add] at hAdd
      rw [map_sub, hWrapC N k, hWrapU k, ← hAdd]
      exact (map_sub (VectorMeasure.mapGm (M := ℂ) R)
        (treeLift L k (C N k)) (treeLift L k (U k))).symm
    rw [hRead, show V = a₀ • ∑ k, (treeLift L k (U k)).map R from rfl,
      ← smul_sub, ← Finset.sum_sub_distrib, VectorMeasure.variation_smul, lintegral_smul_measure]
    refine mul_le_mul' le_rfl ((referenceUV_weightedVariation_finsetSum_le Finset.univ _ W).trans ?_)
    exact Finset.sum_le_sum fun k _ => by rw [hRow]; exact hBound k (C N k - U k)

end TiltedIsing.Impl.RG.Weak51.FiniteWindow
