-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.NativeUVInputC3TopAnchorMass
public import TiltedIsing.Impl.Reference.MarkedUVReadoutAbsolute
import TiltedIsing.Impl.Reference.PositionOrdinaryCarryLimit
import TiltedIsing.Impl.Reference.NativeUVInputScaleBounds

/-! # Signed zero-mode limit after changing the UV pin -/

public section

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace TiltedIsing.Impl.RG.Packet3

open TiltedIsing.Impl.Reference TiltedIsing.Impl.Reference.Packet7R1

/-- A signed wrapped change of pin preserves the limiting total mass as
the periods diverge. The finite-period test includes the image sign. -/
theorem routeB_wrappedUV_mass_tendsto_of_variation
    {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated] {f m : ℕ}
    (T : ι → Ioi (0 : ℝ)) (hT : Tendsto (fun k => (T k).val) l atTop)
    (pin : Fin f ⊕ Fin m)
    (U : ι → VectorMeasure ((Fin f ⊕ Fin m) → ℝ × ℝ) ℂ)
    (V : VectorMeasure ((Fin f ⊕ Fin m) → ℝ × ℝ) ℂ) [IsFiniteMeasure V.variation]
    (hU : Tendsto (fun k => VectorMeasure.etvDist (U k) V) l (𝓝 0)) :
    Tendsto (fun k =>
      have : Fact (0 < (T k).val) := ⟨(T k).property⟩
      (referenceUV_wrappedCoefficientReanchor (T k).val pin (U k)) univ) l (𝓝 (V univ)) := by
  classical
  have periodPos (k : ι) : Fact (0 < (T k).val) := ⟨(T k).property⟩
  let X := (Fin f ⊕ Fin m) → ℝ × ℝ
  let W (k : ι) := referenceUV_wrappedCoefficientReanchor (T k).val pin
  let S (k : ι) : Set X := referenceUV_positiveWrap (T k).val pin
  let test (k : ι) : X → ℂ := (S k).piecewise (fun _ => 1) (fun _ => -1)
  have hTest : Tendsto (fun k => ∫ᵛ x, test k x ∂[ContinuousLinearMap.mul ℝ ℂ; V])
      l (𝓝 (∫ᵛ _x, (1 : ℂ) ∂[ContinuousLinearMap.mul ℝ ℂ; V])) := by
    apply VectorMeasure.tendsto_integral_filter_of_dominated_convergence (bound := fun _ => 1)
    · exact Eventually.of_forall fun k =>
        (measurable_const.piecewise (referenceUV_positiveWrap_measurable (T k).val pin)
          measurable_const).aestronglyMeasurable
    · exact Eventually.of_forall fun k => ae_of_all _ fun x => by
        by_cases hx : x ∈ S k <;> simp [test, hx]
    · exact integrable_const _
    · refine ae_of_all _ fun x => tendsto_const_nhds.congr' ?_
      filter_upwards [hT.eventually (referenceUV_wrap_eventually_planar pin x)] with k hk
      dsimp only [test]
      rw [Set.piecewise_eq_of_mem _ _ _ (hk (periodPos k)).2.2.2]
  have hFixed : Tendsto (fun k => (W k V) univ) l (𝓝 (V univ)) := by
    rw [vectorMeasure_integral_one] at hTest
    refine hTest.congr fun k => ?_
    have : IsFiniteMeasure (W k V).variation :=
      isFiniteMeasure_of_le _ (referenceUV_wrappedCoefficientReanchor_variation_le _ pin V)
    rw [← vectorMeasure_integral_one (W k V),
      referenceUV_wrappedCoefficientReanchor_complexPair _ pin V (fun _ => 1)
        measurable_const 1 (fun _ => by simp)]
    rfl
  have hDiff : Tendsto (fun k => (W k (U k)) univ - (W k V) univ) l (𝓝 0) := by
    rw [tendsto_zero_iff_enorm_tendsto_zero]
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hU (fun _ => zero_le) ?_
    intro k
    change ‖(W k (U k)) univ - (W k V) univ‖ₑ ≤ VectorMeasure.etvDist (U k) V
    rw [← _root_.sub_apply, ← map_sub]
    refine ((W k (U k - V)).enorm_measure_le_variation univ).trans ?_
    refine (referenceUV_wrappedCoefficientReanchor_variation_le _ pin _ univ).trans_eq ?_
    rw [Measure.map_apply (referenceUV_wrapReanchor_measurable _ pin) MeasurableSet.univ,
      preimage_univ]
    rfl
  simpa only [sub_add_cancel, zero_add] using hDiff.add hFixed

/-- On the canonical cutoff/period diagonal, the field-pinned positive
coefficient has the same zero mode as the source-pinned order. -/
theorem routeB_fieldPinnedUV_mass_tendsto_markedUVOrders
    (D : AdaptedInfraredCutoffData) (w : ℤˣ) (f : ℕ) (hf : 2 ≤ f ∧ Even f)
    (β : Fin f → Bool × Bool) (r : ℕ) (pin : Fin f ⊕ Fin 1) :
    Tendsto (fun k : ℕ =>
      let L := referencePlanar_side k
      letI : Fact (0 < L) := ⟨referencePlanar_side_pos k⟩
      nativeUVC3TopCoefficient L (packet7InitialRadius D / 2)
        (referencePlanar_side_pos k) (packet7C3PositionScale_pos D)
        ⟨1, by norm_num⟩ 0 k (r+1) (fun _ => decide (w = 1)) β pin univ)
      atTop (𝓝 (markedUVOrders D w f hf.1 β (r+1) univ)) := by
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
  refine (routeB_wrappedUV_mass_tendsto_of_variation T referencePlanar_side_tendsto
    pin (fun k => C k (.inr 0)) V hVar).congr fun k => ?_
  have : Fact (0 < (T k).val) := ⟨(T k).property⟩
  have : Nonempty (Fin ((r+1)+1)) := ⟨⟨0, by omega⟩⟩
  obtain ⟨_, _, _, _, _, _, hContinuous⟩ :=
    nativeUVTorusPotential_uniformBounds width 0 (packet7C3PositionScale_pos D) le_rfl
  have hSide : 1 ≤ (T k).val := by
    have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg _
    dsimp [T, referencePlanar_side]
    linarith
  exact congrArg (fun μ : VectorMeasure ((Fin f ⊕ Fin 1) → ℝ × ℝ) ℂ => μ univ)
    (nativeUVC3TopCoefficient_wrapReanchor (T k).val width (T k).property
      (packet7C3PositionScale_pos D) ⟨1, by norm_num⟩ 0 k
      (hContinuous (T k).val (T k).property hSide).continuous hf.2
      (fun _ => decide (w = 1)) β (.inr 0) pin).symm

end TiltedIsing.Impl.RG.Packet3
