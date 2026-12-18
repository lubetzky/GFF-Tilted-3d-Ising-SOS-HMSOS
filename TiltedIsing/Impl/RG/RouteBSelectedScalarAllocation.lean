-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBSelectedExitFromMarkedWindows
public import TiltedIsing.Impl.RG.RouteBReferenceAllocationReadout
import TiltedIsing.Impl.RG.SelectedTwoSourceHistorySum

/-! # Ordered allocation fibres for the signed Route B scalar comparison -/

public section

open MeasureTheory Set
open scoped ENNReal Topology
open TiltedIsing.Impl.Reference

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract

open Packet3 Packet7R1

/-- The scalar grouping retains the complete Wick colour datum and the vertex
of each ordered source slot. The calibrated edge colours remain fixed outside
each fibre. -/
@[expose] noncomputable def routeB_scalarAllocationKey (o : SelectedP180ShapeHistory) :
    Σ r : ℕ, SourceRGVacuumColorDatum (r+1) × (Fin 2 → Fin (r+1)) :=
  ⟨o.1.r, packet9RouteBVacuumDatum o.1, fun i => (o.1.sourceSlots i).1⟩

private theorem scalarAllocation_tsum (f : SelectedP180ShapeHistory → ℂ) (hf : Summable f) :
    (∑' o, f o) = ∑' k, ∑' o : {o // routeB_scalarAllocationKey o = k}, f o.val := by
  let e := Equiv.sigmaFiberEquiv routeB_scalarAllocationKey
  rw [← e.tsum_eq f]
  exact (e.summable_iff.mpr hf).tsum_sigma' (fun _ => hf.comp_injective Subtype.val_injective)

/-- Signed equality on every complete allocation fibre gives the setwise
colour sum used by the scalar exit. Each fibre sums over the field jets and
histories, leaving the two exterior source slots in their original order. -/
theorem routeB_groupedReceiverRows_eq_of_allocationSums
    (D : AdaptedInfraredCutoffData) (g : ℝ) (c : Fin 3 → Bool → ℂ)
    (Y : ℕ → SelectedPlaneWords) (V : State)
    (hMass : ∀ j, (∑' o : SelectedP180ScalarOccurrence,
      (selectedP180PlaneOccurrenceTerm D g j (Y j) o.1 (.inr 1) o.2).variation univ) ≠ ⊤) :
    let B j col o := selectedP180PlaneOccurrenceTerm D g j (Y j) col (.inr 1) o
    let R j col o := selectedP180PlaneOccurrenceTerm D g j
      (receiverWords D g c j (V j)) col (.inr 1) o
    (∀ j E, MeasurableSet E → ∀ col : Colour,
      HasSum (fun o : SelectedP180ShapeHistory => R j col o E) (V j 0 2 Fin.elim0 col E)) →
    (∀ j E, MeasurableSet E → ∀ (col : Colour) k,
      (∑' o : {o // routeB_scalarAllocationKey o = k}, B j col o.val E) =
        ∑' o : {o // routeB_scalarAllocationKey o = k}, R j col o.val E) →
    ∀ j E, MeasurableSet E → ∀ col : Colour,
      (∑' o : SelectedP180ShapeHistory, B j col o E) =
        ∑' o : SelectedP180ShapeHistory, R j col o E := by
  intro B R hStep hFibre j E hE col
  have hCol : (∑' o : SelectedP180ShapeHistory, (B j col o).variation univ) ≠ ⊤ :=
    ne_top_of_le_ne_top (hMass j) (ENNReal.tsum_comp_le_tsum_of_injective
      (@sigma_mk_injective Colour (fun _ => SelectedP180ShapeHistory) col)
      (fun o => (B j o.1 o.2).variation univ))
  have hSum : Summable (fun o : SelectedP180ShapeHistory => B j col o E) := by
    apply Summable.of_enorm
    refine ne_top_of_le_ne_top hCol (ENNReal.tsum_le_tsum fun o => ?_)
    exact (VectorMeasure.enorm_measure_le_variation _ E).trans (measure_mono (subset_univ E))
  rw [scalarAllocation_tsum _ hSum, scalarAllocation_tsum _ (hStep j E hE col).summable]
  exact tsum_congr (hFibre j E hE col)

/-- Agreement of the tested signed allocation sums suffices for the
profile-pairing exit. The two source colours are held fixed, and both
tables use the same bounded displacement test. -/
theorem routeB_groupedTestedRows_hasSum_of_allocationSums
    (D : AdaptedInfraredCutoffData) (g : ℝ) (j : ℕ) (col : Colour)
    (Y R : SelectedPlaneWords) (F : ReferenceSamplingPlane → ℂ) (hF : Measurable F)
    (C : ℝ) (hC : ∀ z, ‖F z‖ ≤ C) (value : ℂ)
    (hMass : (∑' o : SelectedP180ShapeHistory,
      (selectedP180PlaneOccurrenceTerm D g j Y col (.inr 1) o).variation univ) ≠ ⊤) :
    let read (A : SelectedPlaneWords) (o : SelectedP180ShapeHistory) :=
      ∫ᵛ x, F (displacement D x)
        ∂[ContinuousLinearMap.mul ℝ ℂ; selectedP180PlaneOccurrenceTerm D g j A col (.inr 1) o]
    HasSum (read R) value →
    (∀ k, (∑' o : {o // routeB_scalarAllocationKey o = k}, read Y o.val) =
      ∑' o : {o // routeB_scalarAllocationKey o = k}, read R o.val) →
    HasSum (read Y) value := by
  intro read hR hEq
  let μ o := selectedP180PlaneOccurrenceTerm D g j Y col (.inr 1) o
  let e (o : SelectedP180ShapeHistory) := (μ o).variation univ
  letI : Countable SelectedP180ShapeHistory := selectedP180ShapeHistory_countable
  obtain ⟨_, _, _, _, _, _, _, hRead, _⟩ :=
    packet8_signedHistorySums_of_eventualMajorant (fun _ => μ) μ e hMass
      (fun _ => le_rfl) (.of_forall fun _ _ => le_rfl)
      (fun _ => by simpa only [VectorMeasure.etvDist_self] using
        (tendsto_const_nhds : Filter.Tendsto (fun _ : ℝ => (0 : ℝ≥0∞)) Filter.atTop (𝓝 0)))
  have hs : Summable (read Y) :=
    (hRead (F ∘ displacement D) (hF.comp (measurable_displacement D)) C
      (fun x => hC (displacement D x))).summable
  apply hs.hasSum_iff.mpr
  rw [scalarAllocation_tsum _ hs, ← hR.tsum_eq, scalarAllocation_tsum _ hR.summable]
  exact tsum_congr hEq

private theorem scalarDisplacement_map_reanchor_eq {X : Type*} [MeasurableSpace X]
    (D : AdaptedInfraredCutoffData) (ν : VectorMeasure X ℂ)
    (x : X → Pos 0 2) (hx : Measurable x) (a b : Slots 0 2) :
    (ν.map (referenceUV_reanchor a ∘ x)).map (displacement D) =
      (ν.map (referenceUV_reanchor b ∘ x)).map (displacement D) := by
  ext E hE : 1
  have hd := measurable_displacement D
  rw [VectorMeasure.map_apply _ hd hE, VectorMeasure.map_apply _ hd hE,
    VectorMeasure.map_apply _ ((referenceUV_reanchor_measurable a).comp hx) (hd hE),
    VectorMeasure.map_apply _ ((referenceUV_reanchor_measurable b).comp hx) (hd hE)]
  congr 1
  ext y
  simp only [Set.mem_preimage, Function.comp_apply, displacement, referenceUV_reanchor]
  rw [show x y (.inr 0) - x y a - (x y (.inr 1) - x y a) =
    x y (.inr 0) - x y b - (x y (.inr 1) - x y b) by abel]

/-- Pushing an occurrence to its ordered displacement gives the same
signed measure at either source pin. This identifies the test coordinate
used by the physical passage with the pin used by the rooted matching. -/
theorem routeB_scalarOccurrence_displacementMap_eq_of_anchor
    (D : AdaptedInfraredCutoffData) (g : ℂ) (j : ℕ) (U : SelectedPlaneWords)
    (col : Colour) (o : SelectedP180ShapeHistory) (a b : Slots 0 2) :
    (selectedP180PlaneOccurrenceTerm D g j U col a o).map (displacement D) =
      (selectedP180PlaneOccurrenceTerm D g j U col b o).map (displacement D) := by
  rcases o with ⟨d, H⟩
  have hPlaced := nativePositionHistoryPlacement_measurable
    (selectedPlaneOccurrenceFamily d) d.pick H 0 (src := d.sources)
  simp only [selectedP180PlaneOccurrenceTerm, nativePositionPlacedHistoryRow,
    nativePositionConnectedHistoryRow, nativePositionShellGeometryP, one_mul, pinnedHistoryPushforward]
  apply scalarDisplacement_map_reanchor_eq
  refine Measurable.of_eval fun l => ?_
  rcases l with l | l
  · exact l.elim0
  · exact ((measurable_pi_apply
      (Sum.inr (d.sourceSlots l).2 : Slots (d.fields (d.sourceSlots l).1) (d.sources (d.sourceSlots l).1))).comp
        (measurable_pi_apply (d.sourceSlots l).1)).comp hPlaced

/-- The same bounded displacement test reads the same signed occurrence
whether the scalar row is pinned at the first or the second source. -/
theorem routeB_scalarOccurrence_displacementTest_eq_of_anchor
    (D : AdaptedInfraredCutoffData) (g : ℂ) (j : ℕ) (U : SelectedPlaneWords)
    (col : Colour) (o : SelectedP180ShapeHistory) (a b : Slots 0 2)
    (F : ReferenceSamplingPlane → ℂ) (hF : Measurable F) (C : ℝ) (hC : ∀ z, ‖F z‖ ≤ C)
    (ha : IsFiniteMeasure (selectedP180PlaneOccurrenceTerm D g j U col a o).variation)
    (hb : IsFiniteMeasure (selectedP180PlaneOccurrenceTerm D g j U col b o).variation) :
    let read (l : Slots 0 2) := ∫ᵛ x, F (displacement D x)
      ∂[ContinuousLinearMap.mul ℝ ℂ; selectedP180PlaneOccurrenceTerm D g j U col l o]
    read a = read b := by
  intro read
  let B := ContinuousLinearMap.mul ℝ ℂ
  have hRead (l : Slots 0 2)
      (hl : IsFiniteMeasure (selectedP180PlaneOccurrenceTerm D g j U col l o).variation) :
      read l = ∫ᵛ y, F y
        ∂[B; (selectedP180PlaneOccurrenceTerm D g j U col l o).map (displacement D)] := by
    let μ := selectedP180PlaneOccurrenceTerm D g j U col l o
    letI : IsFiniteMeasure μ.variation := hl
    have hd := measurable_displacement D
    have hInt : μ.Integrable (F ∘ displacement D) := Integrable.of_bound (C := C)
      (hF.comp hd).aestronglyMeasurable (ae_of_all _ fun x => hC (displacement D x))
    exact (VectorMeasure.integral_map hd hF.aestronglyMeasurable hInt).symm
  rw [hRead a ha, hRead b hb, routeB_scalarOccurrence_displacementMap_eq_of_anchor D g j U col o a b]

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract
