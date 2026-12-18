-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.SelectedFiniteWindowAuxiliaryTuplePeriod
public import TiltedIsing.Impl.RG.SelectedFiniteWindowOrdinaryLiftCutoff
import TiltedIsing.Impl.RG.SelectedFiniteWindowLiftPlanarFinite
import all TiltedIsing.Impl.RG.FiniteWindowLiftProofs

/-! # Positive bare words for the cutoff-first auxiliary-period limit -/

public section

open MeasureTheory Filter Set
open scoped Topology ENNReal BigOperators

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow

open TiltedIsing.Impl.Reference Packet7R1 GMT20Parameters

private theorem treeLift_wrapped_reanchored_planarMass_lt_top
    {f m : ℕ} (L : ℝ) (hL : 0 < L) [Fact (0 < L)] (j o : Slots f m)
    (V : VM f m) [IsFiniteMeasure V.variation] (κ a : ℝ) :
    (∫⁻ x, referencePlanar_steinerWeight κ (a • x)
      ∂((treeLift L j (referenceUV_wrappedCoefficientReanchor L j V)).map
        (referenceUV_reanchor o)).variation) < ⊤ := by
  classical
  let : Nonempty (Slots f m) := ⟨o⟩
  let R : ℕ := ⌈‖a‖ * (4*(f+m : ℝ)^2*(L/2))⌉₊
  obtain ⟨B,hB,hBox⟩ := referencePlanar_steinerWeight_bdd (I := Slots f m) κ R
  let G (x : Pos f m) := referencePlanar_steinerWeight κ (a • x)
  have hG : Measurable G := (referencePlanar_steinerWeight_measurable κ).comp
    (measurable_const_smul _)
  refine (lintegral_mono' VectorMeasure.variation_map_le le_rfl).trans_lt ?_
  rw [lintegral_map hG (referenceUV_reanchor_measurable o)]
  have hBest (x : Pos f m) (b : Slots f m → ℤ × ℤ)
      (hb : b ∈ best L j (referenceUV_wrapReanchor L j x)) :
      (G ∘ referenceUV_reanchor o) (moved L b (referenceUV_wrapReanchor L j x)) ≤ B := by
    let x₀ := referenceUV_wrapReanchor L j x
    have hx (k : Slots f m) : ‖x₀ k‖ ≤ L/2 := by
      simpa only [x₀, referenceUV_wrapReanchor, Function.comp_apply, dist_zero_right] using
        Metric.mem_closedBall.mp (referenceUV_squareCellLift_mem_closedBall L
          (referenceUV_relativeTorusPositions L j x k))
    apply hBox
    intro k _
    rw [Metric.mem_closedBall,dist_zero_right]
    change ‖a • (moved L b x₀ k - moved L b x₀ o)‖ ≤ (R : ℝ)
    rw [norm_smul]
    exact (mul_le_mul_of_nonneg_left (finiteWindowBest_displacement_le_of_wrappedRadius
      L j k o x₀ (L/2) (half_pos hL).le hx b hb) (norm_nonneg a)).trans (Nat.le_ceil _)
  have h := finiteWindowTreeLift_weightedVariation_le_of_best L j V
    (fun _ => B) (G ∘ referenceUV_reanchor o) measurable_const
    (hG.comp (referenceUV_reanchor_measurable o)) hBest
  rw [lintegral_const] at h
  exact h.trans_lt (ENNReal.mul_lt_top hB.lt_top (measure_lt_top _ _))

private theorem wrapped_limit_fixed {f m : ℕ} (L : ℝ) [Fact (0 < L)]
    (j : Slots f m) (C : ℕ → VM f m) (V : VM f m)
    (hId : ∀ N, referenceUV_wrappedCoefficientReanchor L j (C N) = C N)
    (hCut : Tendsto (fun N => VectorMeasure.etvDist (C N) V) atTop (𝓝 0)) :
    referenceUV_wrappedCoefficientReanchor L j V = V := by
  let R := referenceUV_wrappedCoefficientReanchor L j
  have hLip (N : ℕ) : VectorMeasure.etvDist (R V) (C N) ≤ VectorMeasure.etvDist (C N) V := by
    rw [VectorMeasure.etvDist_comm (R V), VectorMeasure.etvDist]
    have hEq : C N - R V = R (C N - V) := by rw [map_sub, hId N]
    rw [hEq]
    have h := referenceUV_wrappedCoefficientReanchor_variation_le L j (C N - V) univ
    rw [Measure.map_apply (referenceUV_wrapReanchor_measurable L j) MeasurableSet.univ,
      Set.preimage_univ] at h
    exact h
  let d (N : ℕ) := VectorMeasure.etvDist (C N) V
  have h : Tendsto (fun N => d N + d N) atTop (𝓝 0) := by
    simpa only [zero_add] using hCut.add hCut
  apply (VectorMeasure.etvDist_eq_zero_iff _ _).mp
  refine le_antisymm (ge_of_tendsto h (Eventually.of_forall fun N => ?_)) zero_le
  calc
    VectorMeasure.etvDist (R V) V ≤ VectorMeasure.etvDist (R V) (C N) + d N :=
      VectorMeasure.etvDist_triangle _ _ _
    _ ≤ d N + d N := add_le_add (hLip N) le_rfl

/-- The positive bare minimizing lift at fixed physical period has a
cutoff limit with finite planar Steiner mass at each fixed spatial weight
and dilation. Hence every individual cutoff-limiting word can be used
in an auxiliary-period kinetic limit. -/
theorem finiteWindow_ordinaryLift_cutoff_tendsto_with_planarMass
    (D : AdaptedInfraredCutoffData) {L : ℝ} (hL : 1 ≤ L)
    (hSize : 1 ≤ (packet7InitialRadius D / 2) * L)
    (r f : ℕ) (hr : 0 < r) (hf : 2 ≤ f) (he : Even f)
    (β : Fin f → Bool × Bool) (o : Slots f 0) :
    let w (N : ℕ) : Window := ⟨D,L,zero_lt_one.trans_le hL,N⟩
    ∃ V : VM f 0, (∀ κ a : ℝ, (∫⁻ x, referencePlanar_steinerWeight κ (a • x)
        ∂V.variation) < ⊤) ∧
      Tendsto (fun N => VectorMeasure.etvDist (lift (w N) r Fin.elim0 β o).plane V)
        atTop (𝓝 0) := by
  classical
  intro w
  let hL₀ := zero_lt_one.trans_le hL
  let : Fact (0 < L) := ⟨hL₀⟩
  obtain ⟨U, hFinite, hCut, hLift⟩ := finiteWindow_ordinaryLift_cutoff_tendsto_etvDist
    D hL hSize r f hr hf he β o
  let C (N : ℕ) (j : Slots f 0) := (lift (w N) r Fin.elim0 β j).torus
  have hWrap (j : Slots f 0) :
      referenceUV_wrappedCoefficientReanchor L j (U j) = U j := by
    let R := referenceUV_wrappedCoefficientReanchor L j
    have hId (N) : R (C N j) = C N j := by
      simp only [R, C, lift, referenceUV_symmetrizeCoefficient,
        referenceUV_wrappedCoefficientReanchor_smul, map_sum]
      congr 1
      refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun t _ => ?_
      rw [referenceUV_wrappedMeasure_map_permutations L j p t,
        referenceUV_wrappedCoefficientReanchor_comp_of_even L he]
    exact wrapped_limit_fixed L j (fun N => C N j) (U j) hId (hCut j)
  refine ⟨_, ?_, hLift⟩
  intro κ a
  rw [VectorMeasure.variation_smul, lintegral_smul_measure]
  refine ENNReal.mul_lt_top ENNReal.coe_lt_top ?_
  refine (referenceUV_weightedVariation_finsetSum_le Finset.univ _ _).trans_lt
    (ENNReal.sum_lt_top.mpr fun j _ => ?_)
  let : IsFiniteMeasure (U j).variation := hFinite j
  have h := treeLift_wrapped_reanchored_planarMass_lt_top L hL₀ j o (U j) κ a
  rwa [hWrap j] at h

end TiltedIsing.Impl.RG.Weak51.FiniteWindow
