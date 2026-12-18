-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.SelectedFiniteWindowPhysicalOccurrenceCutoffFromWords
public import TiltedIsing.Impl.RG.SelectedMovingRatioOccurrenceLimit
import Mathlib.Tactic

/-! # Physical occurrence period limits from the prepared word comparison -/

public section

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract

open TiltedIsing.Impl.Reference Packet7R1

/-- The cutoff-free physical occurrence built from prepared words has
the signed variation limit of the same plane history. A single finite
word price supplies the tuple bounds used in the moving-ratio limit. -/
theorem selectedP267PhysicalOccurrencePeriod_of_preparedWordVariation
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b)
    (i : W.weights × DressedSourceParameter s.val b) (g : ℝ) (j : ℕ)
    (U : ℝ → SelectedPlaneWords) (V : SelectedPlaneWords) (Z : ℝ → ℂ)
    (M : PlaneInputIndex → ℝ≥0∞) (hM : ∀ q, M q < ⊤) :
    let D := packet7C3SelectedChart P i
    let R := ((2 : ℝ)^j)⁻¹
    let T (L : ℝ) := packet7InitialRadius D/2*L
    let active (q : PlaneInputIndex) := Even q.1 ∧ 0 < q.1 ∧ q.2.1 ≤ 2
    let planeMass (q : PlaneInputIndex) :=
      ∫⁻ x, referencePlanar_steinerWeight 0 (R • x) ∂(V q.1 q.2.1 q.2.2.1 q.2.2.2).variation
    let diff (L : ℝ) (q : PlaneInputIndex) :=
      if hL : 0 < L then
        letI : Fact (0 < R*T L) := ⟨mul_pos (by positivity)
          (mul_pos (packet7InitialRadius_half_pos D) hL)⟩
        ∫⁻ x, referenceUV_torusSteinerWeight (R*T L) 0 (R • x)
          ∂(U L q.1 q.2.1 q.2.2.1 q.2.2.2 - V q.1 q.2.1 q.2.2.1 q.2.2.2).variation
      else 0
    let period (L : ℝ) (o : SelectedP180ScalarOccurrence) : VM 0 2 :=
      if hL : 0 < L then
        letI : Fact (0 < T L) := ⟨mul_pos (packet7InitialRadius_half_pos D) hL⟩
        let d := o.2.1
        nativePositionPlacedHistoryRow (selectedTorusGeometryAtRatio D (Z L) j L)
          (selectedPlaneOccurrenceFamily d) d.pick o.2.2 0
          (selectedPlaneBlackColour d) (selectedPlaneWhiteColour d)
          (fun k l => selectedPlaneDirections (d.legs k l)) d.sourceSlots (.inr 1)
          (fun k => selectedPlaneVertexInput d (U L) o.1 k) (selectedPlaneOccurrenceFactor d)
      else 0
    ‖nativeStepRatio D g j‖ < 1/4 → Tendsto Z atTop (𝓝 (nativeStepRatio D g j)) →
    (∀ q, active q → planeMass q ≤ M q) →
    (∀ᶠ L : ℝ in atTop, ∀ hL : 0 < L,
      letI : Fact (0 < R*T L) := ⟨mul_pos (by positivity)
        (mul_pos (packet7InitialRadius_half_pos D) hL)⟩
      ∀ q, active q → torusReceivingWordMass (T L) 0 j (U L) q ≤ M q) →
    (∀ q, active q → Tendsto (fun L => diff L q) atTop (𝓝 0)) →
    ∀ o, Tendsto (fun L => VectorMeasure.etvDist (period L o)
      (selectedP180PlaneOccurrenceTerm D g j V o.1 (.inr 1) o.2)) atTop (𝓝 0) := by
  classical
  intro D R T active planeMass diff period hRatio hZ hPlane hTorus hDiff o
  let d := o.2.1
  let p (k : Fin (d.r+1)) : PlaneInputIndex :=
    ⟨d.fields k,d.sources k,d.legs k,fun v => o.1 (d.sourceSlots.symm ⟨k,v⟩)⟩
  have hActive (k : Fin (d.r+1)) : active (p k) :=
    ⟨d.fields_even k,d.fields_positive k,by
      change d.sources k ≤ 2
      simpa using Fintype.card_le_of_injective _ (d.sourceSlots_ordered k).injective⟩
  letI nonemptySlots (k : Fin (d.r+1)) : Nonempty (Slots (d.fields k) (d.sources k)) :=
    ⟨.inl ⟨0,d.fields_positive k⟩⟩
  have hPlaneMass (k : Fin (d.r+1)) :
      (∫⁻ x, referencePlanar_steinerWeight 0 (R • x)
        ∂(selectedPlaneVertexInput d V o.1 k).variation) ≤ M (p k) := hPlane _ (hActive k)
  letI hFinitePlane (k : Fin (d.r+1)) : IsFiniteMeasure (selectedPlaneVertexInput d V o.1 k).variation := by
    constructor
    rw [← lintegral_one]
    exact (lintegral_mono (fun x => referencePlanar_steinerWeight_one_le 0 le_rfl (R • x))).trans_lt
      ((hPlaneMass k).trans_lt (hM _))
  let good (L : ℝ) := ∀ k, IsFiniteMeasure (selectedPlaneVertexInput d (U L) o.1 k).variation
  have hGood : ∀ᶠ L in atTop, good L := by
    filter_upwards [hTorus,eventually_gt_atTop (0 : ℝ)] with L hL hPos k
    letI : Fact (0 < R*T L) :=
      ⟨mul_pos (inv_pos.mpr (pow_pos zero_lt_two _)) (mul_pos (packet7InitialRadius_half_pos D) hPos)⟩
    constructor
    rw [← lintegral_one]
    refine (lintegral_mono (fun x => referenceUV_torusSteinerWeight_one_le (R*T L) 0 le_rfl (R • x))).trans_lt ?_
    exact (hL hPos _ (hActive k)).trans_lt (hM _)
  let U' (L : ℝ) := if good L then U L else V
  letI : ∀ L k, IsFiniteMeasure (selectedPlaneVertexInput d (U' L) o.1 k).variation := by
    intro L k
    by_cases h : good L
    · simpa only [U',ite_eq_left h] using h k
    · rw [show U' L = V from ite_eq_right h]
      infer_instance
  let C := ∑ k : Fin (d.r+1), M (p k)
  have hC : C ≠ ⊤ := (ENNReal.sum_lt_top.mpr fun _ _ => hM _).ne
  let ε (L : ℝ) := ∑ k : Fin (d.r+1), diff L (p k)
  have hε : Tendsto ε atTop (𝓝 0) := by
    simpa only [Finset.sum_const_zero] using
      tendsto_finsetSum Finset.univ (fun k _ => hDiff _ (hActive k))
  have h := selectedP180Occurrence_variation_tendsto_of_incoming_and_ratio P i (g : ℂ) j
    Z hRatio hZ U' V o.1 o.2 C hC ε hε (fun k => (hPlaneMass k).trans_lt (hM _)) (by
      filter_upwards [hTorus,hGood] with L hL hGoodL
      intro hPos k
      letI : Fact (0 < R*T L) :=
        ⟨mul_pos (inv_pos.mpr (pow_pos zero_lt_two _)) (mul_pos (packet7InitialRadius_half_pos D) hPos)⟩
      have hCk : M (p k) ≤ C :=
        Finset.single_le_sum (f := fun t : Fin (d.r+1) => M (p t)) (fun _ _ => zero_le) (Finset.mem_univ k)
      have hεk : diff L (p k) ≤ ε L :=
        Finset.single_le_sum (f := fun t : Fin (d.r+1) => diff L (p t))
          (fun _ _ => zero_le) (Finset.mem_univ k)
      simp only [U',ite_eq_left hGoodL]
      refine ⟨?_,(hL hPos _ (hActive k)).trans hCk,?_⟩
      · exact ((lintegral_mono fun x => referencePlanar_torusSteinerWeight_le_planar
          (R*T L) 0 le_rfl (R • x)).trans (hPlaneMass k)).trans hCk
      · simpa only [diff,dite_eq_left hPos,p,d,selectedPlaneVertexInput] using hεk)
  exact h.congr' (hGood.mono fun L hL => by
    simp only [U',ite_eq_left hL,period,VectorMeasure.etvDist]
    rfl)

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract
