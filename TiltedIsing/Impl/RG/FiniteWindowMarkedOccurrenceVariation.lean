-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.FiniteWindowMarkedOccurrenceRows
public import TiltedIsing.Impl.RG.FiniteWindowMarkedHistoryLimit
import Mathlib.Tactic

/-! # Variation limit for each marked occurrence from its prepared words -/

public section

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract

open TiltedIsing.Impl.Reference Packet7R1
open TiltedIsing.Impl.RG.Packet3 TiltedIsing.Impl.Grassmann

private theorem markedOccurrence_blackVertex {m : ℕ}
    (d : SelectedPlaneShape (m := m) (Fin.elim0 : Fin 0 → SelectedPlaneLeg)) :
    (selectedPlaneOccurrenceFamily d).blackVertex = fun k => (d.pick (.inl k)).1 := by
  funext k
  have hOuter (l : Fin (d.q+d.q)) :
      (finSumFinEquiv (m := d.q+d.q) (n := 0)).symm l = Sum.inl l :=
    finSumFinEquiv_symm_apply_castAdd (n := 0) l
  simp [selectedPlaneOccurrenceFamily, GaussianOccurrenceFamily.blackVertex,
    firstTreeOccurrenceRelabel, jetKernelOneStepInputFamily, jetKernelOneStepInputEnum, hOuter]

private theorem markedOccurrence_whiteVertex {m : ℕ}
    (d : SelectedPlaneShape (m := m) (Fin.elim0 : Fin 0 → SelectedPlaneLeg)) :
    (selectedPlaneOccurrenceFamily d).whiteVertex = fun k => (d.pick (.inr (.inl k))).1 := by
  funext k
  have hIndex : k.addNat d.q = Fin.natAdd d.q k := by
    ext
    simp only [Fin.val_addNat, Fin.val_natAdd]
    omega
  have hSplit : finSumFinEquiv.symm (k.addNat d.q) = Sum.inr k := by
    rw [hIndex]
    exact finSumFinEquiv_symm_apply_natAdd k
  have hOuter (l : Fin (d.q+d.q)) :
      (finSumFinEquiv (m := d.q+d.q) (n := 0)).symm l = Sum.inl l :=
    finSumFinEquiv_symm_apply_castAdd (n := 0) l
  simp [selectedPlaneOccurrenceFamily, GaussianOccurrenceFamily.whiteVertex,
    firstTreeOccurrenceRelabel, jetKernelOneStepInputFamily, jetKernelOneStepInputEnum]
  simp only [hOuter, Sum.map_inl, hSplit, Equiv.sumAssoc_apply_inl_inr]

/-- At a fixed occurrence the prepared words may vary with the period. Their weighted
variation limits give the signed plane row with the same retained slots and anchor. -/
theorem packet9MarkedOccurrence_variation_tendsto_of_preparedWordVariation
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b)
    (i : W.weights × DressedSourceParameter s.val b) (g : ℝ) (j : ℕ)
    {m : ℕ} (anchor : Fin m) (o : Packet9MarkedOccurrence m)
    (U : ℝ → SelectedPlaneWords) (V : SelectedPlaneWords) (z : ℝ → ℂ)
    (M : ℝ≥0∞) (hM : M ≠ ⊤) (ε : ℝ → ℝ≥0∞) (hε : Tendsto ε atTop (𝓝 0)) :
    let D := packet7C3SelectedChart P i
    let d := o.2.2.1
    let u L := selectedPlaneVertexInput d (U L) o.2.1
    let v := selectedPlaneVertexInput d V o.2.1
    let R := ((2 : ℝ)^j)⁻¹
    let T L := packet7InitialRadius D / 2 * L
    ‖nativeStepRatio D g j‖ < 1 / 4 →
    Tendsto z atTop (𝓝 (nativeStepRatio D g j)) →
    (∀ k, (∫⁻ x, referencePlanar_steinerWeight 0 (R • x) ∂(v k).variation) < ⊤) →
    (∀ᶠ L : ℝ in atTop, ∀ hL : 0 < L,
      letI : Fact (0 < R * T L) :=
        ⟨mul_pos (by positivity) (mul_pos (packet7InitialRadius_half_pos D) hL)⟩
      ∀ k, let w y := referenceUV_torusSteinerWeight (R * T L) 0 (R • y)
      (∫⁻ y, w y ∂(v k).variation) ≤ M ∧
      (∫⁻ y, w y ∂(u L k).variation) ≤ M ∧
      (∫⁻ y, w y ∂(u L k - v k).variation) ≤ ε L) →
    Tendsto (fun L => VectorMeasure.etvDist
      (packet9MarkedPeriodOccurrence D anchor j z L (U L) o)
      (packet9MarkedPlaneOccurrence D g anchor j V o)) atTop (𝓝 0) := by
  classical
  intro D d u v R T hz₀ hz hV hIn
  have hR : 0 < R := by dsimp only [R]; positivity
  letI hSlots (k : Fin (d.r + 1)) : Nonempty (Fin (d.fields k) ⊕ Fin (d.sources k)) :=
    ⟨.inl ⟨0, d.fields_positive k⟩⟩
  let good (L : ℝ) := ∀ k, IsFiniteMeasure (u L k).variation
  have hgood : ∀ᶠ L in atTop, good L := by
    filter_upwards [hIn, eventually_gt_atTop (0 : ℝ)] with L hInL hL k
    letI : Fact (0 < R * T L) := ⟨mul_pos hR (mul_pos (packet7InitialRadius_half_pos D) hL)⟩
    refine ⟨?_⟩
    rw [← lintegral_one]
    refine (lintegral_mono (fun x => referenceUV_torusSteinerWeight_one_le
      (R * T L) 0 le_rfl (R • x))).trans_lt ?_
    exact ((hInL hL k).2.1).trans_lt hM.lt_top
  letI (k : Fin (d.r + 1)) : IsFiniteMeasure (v k).variation := by
    refine ⟨?_⟩
    rw [← lintegral_one]
    exact (lintegral_mono (fun x => referencePlanar_steinerWeight_one_le 0 le_rfl (R • x))).trans_lt
      (hV k)
  let u' L := if good L then u L else v
  letI (L : ℝ) (k : Fin (d.r + 1)) : IsFiniteMeasure (u' L k).variation := by
    by_cases h : good L
    · simpa only [u', if_pos h] using h k
    · rw [show u' L = v from if_neg h]
      infer_instance
  have hDirs (k : Fin (d.r + 1)) (l : Fin (d.fields k)) :
      (selectedPlaneDirections (d.legs k l)).length ≤ 2 := by
    simpa only [selectedPlaneDirections, List.length_append, List.length_replicate,
      Fin.sum_univ_two] using (d.legs k l).2.property
  have hLim := packet9_selectedMarkedHistory_variation_tendsto_of_incoming_and_ratio P i j
    z (nativeStepRatio D g j) hz₀ hz (selectedPlaneOccurrenceFamily d) d.pick
    (markedOccurrence_blackVertex d) (markedOccurrence_whiteVertex d) o.2.2.2 0
    (selectedPlaneBlackColour d) (selectedPlaneWhiteColour d)
    (fun k l => selectedPlaneDirections (d.legs k l)) hDirs d.sourceSlots anchor hSlots v
    (selectedPlaneOccurrenceFactor d) d.fields_even u' M hM ε hε hV (by
      filter_upwards [hIn, hgood] with L hInL hgoodL
      simpa only [u', if_pos hgoodL] using hInL)
  exact hLim.congr' (hgood.mono fun L hL => by
    simp only [u', if_pos hL, packet9MarkedPeriodOccurrence, packet9MarkedPlaneOccurrence,
      VectorMeasure.etvDist]
    rfl)

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract
