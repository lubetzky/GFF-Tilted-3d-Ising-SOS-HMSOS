-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.FiniteWindowTwoRunSelectedPlaneRows
public import TiltedIsing.Impl.RG.RouteBReferenceUVFirstIdentification
import TiltedIsing.Impl.RG.RouteBReferenceProfileFourier
import TiltedIsing.Impl.Reference.W4FirstShellSharpRead

/-! # Change of source pin for signed scalar occurrence rows -/

public section

open MeasureTheory
open scoped FourierTransform SchwartzMap
open TiltedIsing.Impl.Reference Packet7R1
open TiltedIsing.Impl.Height

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract

/-- Changing the pin of the complete signed plane occurrence preserves
the same labels, ordered source allocation, and Wick histories. -/
theorem routeB_scalarOccurrenceRow_map_sourcePin
    (D : AdaptedInfraredCutoffData) (g : ℂ) (j : ℕ) (U : SelectedPlaneWords)
    {m : ℕ} (col : Fin m → Fin 3)
    (d : SelectedPlaneShape (m := m) (Fin.elim0 : Fin 0 → SelectedPlaneLeg))
    (a b : Fin m) :
    (selectedPlaneOccurrenceRow d D g j U col (.inr a)).map
      (referenceUV_reanchor (.inr b : Slots 0 m)) =
    selectedPlaneOccurrenceRow d D g j U col (.inr b) := by
  classical
  let pin : Slots 0 m := .inr b
  have hPin := referenceUV_reanchor_measurable (G := ℝ × ℝ) pin
  unfold selectedPlaneOccurrenceRow planeHistoryRowSum
  simp only [← VectorMeasure.mapGm_apply, map_sum]
  refine Finset.sum_congr rfl fun H _ => ?_
  simp only [VectorMeasure.mapGm_apply, nativePositionPlacedHistoryRow,
    nativePositionConnectedHistoryRow, nativePositionShellGeometryP, pinnedHistoryPushforward]
  let kept (p : PlacedBlocks d.fields d.sources × (Fin H.1.val.toList.length → ℝ × ℝ)) :
      Slots 0 m → ℝ × ℝ :=
    Sum.elim (fun i => nativePositionHistoryPlacement
      (selectedPlaneOccurrenceFamily d) d.pick H 0 p.1 p.2
      (d.pick (.inr (.inr i))).1 (.inl (d.pick (.inr (.inr i))).2))
      (fun l => nativePositionHistoryPlacement
      (selectedPlaneOccurrenceFamily d) d.pick H 0 p.1 p.2
      (d.sourceSlots l).1 (.inr (d.sourceSlots l).2))
  have hPlaced := nativePositionHistoryPlacement_measurable
    (selectedPlaneOccurrenceFamily d) d.pick H 0 (src := d.sources)
  have hKept : Measurable kept := Measurable.of_eval fun l => by
    rcases l with l | l
    · exact l.elim0
    · exact ((measurable_pi_apply
        (Sum.inr (d.sourceSlots l).2 :
          Slots (d.fields (d.sourceSlots l).1) (d.sources (d.sourceSlots l).1))).comp
        (measurable_pi_apply (d.sourceSlots l).1)).comp hPlaced
  have hA := (referenceUV_reanchor_measurable (G := ℝ × ℝ) (.inr a : Slots 0 m)).comp hKept
  have hB := hPin.comp hKept
  ext E hE
  rw [VectorMeasure.map_apply _ hPin hE]
  change (VectorMeasure.map _ (referenceUV_reanchor (.inr a) ∘ kept))
      (referenceUV_reanchor pin ⁻¹' E) =
    (VectorMeasure.map _ (referenceUV_reanchor pin ∘ kept)) E
  rw [VectorMeasure.map_apply _ hA (hPin hE), VectorMeasure.map_apply _ hB hE,
    ← Set.preimage_comp]
  congr 1
  apply congrArg (fun f => f ⁻¹' E)
  funext p
  simpa only [Function.comp_apply] using
    (referenceUV_reanchor_reanchor (.inr a : Slots 0 m) pin (kept p))

/-- The translation-integrated Schwartz test reads the same ordered
scalar occurrence from either source pin. -/
theorem routeB_scalarOccurrenceProfile_eq_of_sourcePin
    (D : AdaptedInfraredCutoffData) (g : ℂ) (j : ℕ) (U : SelectedPlaneWords)
    {n : ℕ} (col : Fin (n+1) → Fin 3)
    (d : SelectedPlaneShape (m := n+1) (Fin.elim0 : Fin 0 → SelectedPlaneLeg))
    (J : Fin (n+1) → 𝓢(ReferenceSamplingPlane, ℂ)) (a b : Fin (n+1)) :
    let read (l : Fin (n+1)) := ∫ᵛ x, (∫ z : ReferenceSamplingPlane,
      ∏ i, J i (z + physical D (x (.inr i))))
      ∂[ContinuousLinearMap.mul ℝ ℂ; selectedPlaneOccurrenceRow d D g j U col (.inr l)]
    read a = read b := by
  intro read
  let ν (l : Fin (n+1)) := selectedPlaneOccurrenceRow d D g j U col (.inr l)
  let (l : Fin (n+1)) : IsFiniteMeasure (ν l).variation :=
    complexMeasure_isFiniteMeasure_variation _
  change (∫ᵛ x, (∫ z : ReferenceSamplingPlane, ∏ i, J i (z + physical D (x (.inr i))))
      ∂[ContinuousLinearMap.mul ℝ ℂ; ν a]) =
    ∫ᵛ x, (∫ z : ReferenceSamplingPlane, ∏ i, J i (z + physical D (x (.inr i))))
      ∂[ContinuousLinearMap.mul ℝ ℂ; ν b]
  rw [packet9RouteB_planeProfilePairing_eq_neutralFourier D J (ν a),
    packet9RouteB_planeProfilePairing_eq_neutralFourier D J (ν b)]
  dsimp only
  apply integral_congr_ae
  filter_upwards with p
  congr 1
  let κ : Slots 0 (n+1) → ReferenceSamplingPlane :=
    Sum.elim Fin.elim0 (Fin.cons (-∑ i, p i) p)
  change (∫ᵛ x, planeRetainedTest (packet7C3Parameters D) (planeHalf_pos D) κ x
      ∂[ContinuousLinearMap.mul ℝ ℂ; ν a]) = _
  let T := planeRetainedTest (packet7C3Parameters D) (planeHalf_pos D) κ
  have hκ : ∑ i, κ i = 0 := by
    simp [κ, Fintype.sum_sum_type, Fin.sum_univ_succ]
  have hm := measurable_planeRetainedTest (packet7C3Parameters D) (planeHalf_pos D) κ
  have hp := referenceUV_reanchor_measurable (G := ℝ × ℝ) (.inr b : Slots 0 (n+1))
  have hi : (ν a).Integrable (T ∘ referenceUV_reanchor (.inr b)) :=
    Integrable.of_bound (C := 1) (hm.comp hp).aestronglyMeasurable
      (ae_of_all _ fun x => (norm_planeRetainedTest _ _ κ _).le)
  change (∫ᵛ x, T x ∂[ContinuousLinearMap.mul ℝ ℂ; ν a]) =
    ∫ᵛ x, T x ∂[ContinuousLinearMap.mul ℝ ℂ; ν b]
  have hMap : (ν a).map (referenceUV_reanchor (.inr b)) = ν b :=
    routeB_scalarOccurrenceRow_map_sourcePin D g j U col d a b
  rw [← hMap, VectorMeasure.integral_map hp hm.aestronglyMeasurable hi]
  exact VectorMeasure.integral_congr_ae (ae_of_all _ fun x =>
    (planeRetainedTest_reanchor _ _ κ hκ (.inr b) x).symm)

/-- The restored UV-first test can use any retained source as its pin.
Each pin uses the signed area prefactor and the ordered colour tests. -/
theorem routeB_testedPlaneOccurrence_eq_of_sourcePin
    (D : AdaptedInfraredCutoffData) (g : ℝ) (j : ℕ) (U : SelectedPlaneWords)
    {m : ℕ} (a : Fin (m+1) → EdgeSourceProfiles) (k : ℕ+)
    (s : (Fin (m+1) → Fin 3) ×
      SelectedPlaneShape (m := m+1) (Fin.elim0 : Fin 0 → SelectedPlaneLeg))
    (pin : Fin (m+1)) :
    routeBTestedPlaneOccurrence D g j U a k s =
      (-1 : ℂ) ^ (m+1) * ((packet7InitialRadius D / 2 : ℝ) : ℂ)^2 *
        ∫ᵛ x, (∫ z : Plane, ∏ i,
          packet9TransportedSourceR (fun r _ => if r = s.1 i then 1 else 0) (a i) k true
            (z + physical D (x (.inr i))))
          ∂[ContinuousLinearMap.mul ℝ ℂ; selectedPlaneOccurrenceRow s.2 D g j U s.1 (.inr pin)] := by
  unfold routeBTestedPlaneOccurrence
  apply congrArg (fun z : ℂ => (-1 : ℂ) ^ (m+1) * ((packet7InitialRadius D / 2 : ℝ) : ℂ)^2 * z)
  exact routeB_scalarOccurrenceProfile_eq_of_sourcePin D g j U s.1 s.2
    (fun i => packet9TransportedSourceR (fun r _ => if r = s.1 i then 1 else 0) (a i) k true)
    0 pin

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract
