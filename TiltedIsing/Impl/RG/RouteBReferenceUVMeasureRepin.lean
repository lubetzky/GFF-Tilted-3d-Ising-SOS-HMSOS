-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBReferenceUVRepin
import TiltedIsing.Impl.Reference.PositionWrapEventually
import Mathlib.MeasureTheory.VectorMeasure.SetIntegral

/-! # Signed change of the UV pin on measurable tests -/

public section

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace TiltedIsing.Impl.RG.Packet3

open TiltedIsing.Impl.Reference TiltedIsing.Impl.Reference.Packet7R1

/-- The limit of a wrapped signed coefficient on a measurable set is the
planar change of pin of its limiting measure. The image sign is kept at
each finite period. -/
theorem routeB_wrappedUV_apply_tendsto_of_variation
    {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated] {f m : ℕ}
    (T : ι → Ioi (0 : ℝ)) (hT : Tendsto (fun k => (T k).val) l atTop)
    (pin : Fin f ⊕ Fin m)
    (U : ι → VectorMeasure ((Fin f ⊕ Fin m) → ℝ × ℝ) ℂ)
    (V : VectorMeasure ((Fin f ⊕ Fin m) → ℝ × ℝ) ℂ) [IsFiniteMeasure V.variation]
    (hU : Tendsto (fun k => VectorMeasure.etvDist (U k) V) l (𝓝 0))
    (E : Set ((Fin f ⊕ Fin m) → ℝ × ℝ)) (hE : MeasurableSet E) :
    Tendsto (fun k =>
      have : Fact (0 < (T k).val) := ⟨(T k).property⟩
      (referenceUV_wrappedCoefficientReanchor (T k).val pin (U k)) E) l
      (𝓝 ((V.map (referenceUV_reanchor pin)) E)) := by
  classical
  have periodPos (k : ι) : Fact (0 < (T k).val) := ⟨(T k).property⟩
  let X := (Fin f ⊕ Fin m) → ℝ × ℝ
  let W (k : ι) := referenceUV_wrappedCoefficientReanchor (T k).val pin
  let P (k : ι) := referenceUV_wrapReanchor (T k).val pin
  let S (k : ι) : Set X := referenceUV_positiveWrap (T k).val pin
  let b : X → ℂ := E.indicator (fun _ => 1)
  let test (k : ι) : X → ℂ :=
    (S k).piecewise (b ∘ P k) (-(b ∘ P k))
  have hb : Measurable b := measurable_const.indicator hE
  have hBound (x : X) : ‖b x‖ ≤ 1 := by
    by_cases hx : x ∈ E <;> simp [b, hx]
  have hTest : Tendsto (fun k => ∫ᵛ x, test k x ∂[ContinuousLinearMap.mul ℝ ℂ; V])
      l (𝓝 (∫ᵛ x, b (referenceUV_reanchor pin x) ∂[ContinuousLinearMap.mul ℝ ℂ; V])) := by
    apply VectorMeasure.tendsto_integral_filter_of_dominated_convergence (bound := fun _ => 1)
    · exact Eventually.of_forall fun k => by
        have hP := hb.comp (referenceUV_wrapReanchor_measurable (T k).val pin)
        exact (hP.piecewise (referenceUV_positiveWrap_measurable (T k).val pin)
          hP.neg).aestronglyMeasurable
    · exact Eventually.of_forall fun k => ae_of_all _ fun x => by
        by_cases hx : x ∈ S k <;> simpa [test, hx] using hBound (P k x)
    · exact integrable_const _
    · refine ae_of_all _ fun x => tendsto_const_nhds.congr' ?_
      filter_upwards [hT.eventually (referenceUV_wrap_eventually_planar pin x)] with k hk
      rw [show test k x = b (P k x) from Set.piecewise_eq_of_mem _ _ _ (hk (periodPos k)).2.2.2]
      exact (congrArg b (hk (periodPos k)).1).symm
  have hFixed : Tendsto (fun k => (W k V) E) l (𝓝 ((V.map (referenceUV_reanchor pin)) E)) := by
    let e := referenceUV_reanchor pin (G := ℝ × ℝ)
    have hEm := hE.preimage (referenceUV_reanchor_measurable (G := ℝ × ℝ) pin)
    have hLim :
        (∫ᵛ x, b (e x) ∂[ContinuousLinearMap.mul ℝ ℂ; V]) = (V.map e) E := by
      change (∫ᵛ x, (e ⁻¹' E).indicator (fun _ => (1 : ℂ)) x
        ∂[ContinuousLinearMap.mul ℝ ℂ; V]) = _
      rw [VectorMeasure.integral_indicator_const _ hEm,
        VectorMeasure.map_apply V (referenceUV_reanchor_measurable pin) hE]
      simp
    rw [hLim] at hTest
    refine hTest.congr fun k => ?_
    have : IsFiniteMeasure (W k V).variation :=
      isFiniteMeasure_of_le _ (referenceUV_wrappedCoefficientReanchor_variation_le _ pin V)
    calc
      (∫ᵛ x, test k x ∂[ContinuousLinearMap.mul ℝ ℂ; V]) =
          ∫ᵛ x, b x ∂[ContinuousLinearMap.mul ℝ ℂ; W k V] :=
        (referenceUV_wrappedCoefficientReanchor_complexPair _ pin V b hb 1 hBound).symm
      _ = (W k V) E := by
        unfold b
        rw [VectorMeasure.integral_indicator_const _ hE]
        simp
  have hDiff : Tendsto (fun k => (W k (U k)) E - (W k V) E) l (𝓝 0) := by
    rw [tendsto_zero_iff_enorm_tendsto_zero]
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hU (fun _ => zero_le) ?_
    intro k
    change ‖(W k (U k)) E - (W k V) E‖ₑ ≤ VectorMeasure.etvDist (U k) V
    rw [← _root_.sub_apply, ← map_sub]
    refine ((W k (U k - V)).enorm_measure_le_variation E).trans ?_
    refine (referenceUV_wrappedCoefficientReanchor_variation_le _ pin _ E).trans ?_
    rw [Measure.map_apply (referenceUV_wrapReanchor_measurable _ pin) hE]
    exact measure_mono (Set.subset_univ _)
  simpa only [sub_add_cancel, zero_add] using hDiff.add hFixed

/-- Changing the UV pin preserves the full positive-order coefficient
after applying the planar translation to the marked order. -/
theorem routeB_fieldPinnedUV_apply_tendsto_markedUVOrders_map
    (D : AdaptedInfraredCutoffData) (w : ℤˣ) (f : ℕ) (hf : 2 ≤ f ∧ Even f)
    (β : Fin f → Bool × Bool) (r : ℕ) (pin : Fin f ⊕ Fin 1)
    (E : Set ((Fin f ⊕ Fin 1) → ℝ × ℝ)) (hE : MeasurableSet E) :
    Tendsto (fun k : ℕ =>
      let L := referencePlanar_side k
      letI : Fact (0 < L) := ⟨referencePlanar_side_pos k⟩
      nativeUVC3TopCoefficient L (packet7InitialRadius D / 2)
        (referencePlanar_side_pos k) (packet7C3PositionScale_pos D)
        ⟨1, by norm_num⟩ 0 k (r+1) (fun _ => decide (w = 1)) β pin E)
      atTop (𝓝 (((markedUVOrders D w f hf.1 β (r+1)).map (referenceUV_reanchor pin)) E)) := by
  let width := packet7InitialRadius D / 2
  let T (k : ℕ) : Ioi (0 : ℝ) := ⟨referencePlanar_side k, referencePlanar_side_pos k⟩
  let C (k : ℕ) (a : Fin f ⊕ Fin 1) :=
    have : Fact (0 < (T k).val) := ⟨(T k).property⟩
    nativeUVC3TopCoefficient (T k).val width (T k).property (packet7C3PositionScale_pos D)
      ⟨1, by norm_num⟩ 0 k (r+1) (fun _ => decide (w = 1)) β a
  let V := markedUVOrders D w f hf.1 β (r+1)
  have : IsFiniteMeasure V.variation := markedUVOrders_isFiniteMeasure D w f hf β r
  have h := markedUVPositionSeed_finitePeriodCoordinate_tendsto D w f hf.1 β r
  have hVar : Tendsto (fun k => VectorMeasure.etvDist (C k (.inr 0)) V) atTop (𝓝 0) :=
    h.congr (fun _ => VectorMeasure.etvDist_comm _ _)
  refine (routeB_wrappedUV_apply_tendsto_of_variation T referencePlanar_side_tendsto
    pin (fun k => C k (.inr 0)) V hVar E hE).congr fun k => ?_
  have : Fact (0 < (T k).val) := ⟨(T k).property⟩
  have : Nonempty (Fin ((r+1)+1)) := ⟨⟨0, by omega⟩⟩
  obtain ⟨_, _, _, _, _, _, hContinuous⟩ :=
    nativeUVTorusPotential_uniformBounds width 0 (packet7C3PositionScale_pos D) le_rfl
  have hSide : 1 ≤ (T k).val := by
    have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg _
    dsimp [T, referencePlanar_side]
    linarith
  exact congrArg (fun μ : VectorMeasure ((Fin f ⊕ Fin 1) → ℝ × ℝ) ℂ => μ E)
    (nativeUVC3TopCoefficient_wrapReanchor (T k).val width (T k).property
      (packet7C3PositionScale_pos D) ⟨1, by norm_num⟩ 0 k
      (hContinuous (T k).val (T k).property hSide).continuous hf.2
      (fun _ => decide (w = 1)) β (.inr 0) pin).symm

end TiltedIsing.Impl.RG.Packet3
