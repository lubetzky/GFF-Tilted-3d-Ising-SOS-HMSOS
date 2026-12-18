-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.SelectedPlaneAllOrderMajorant
import TiltedIsing.Impl.Reference.PlaneHistoryIntegrable
import all TiltedIsing.Impl.Reference.PositionPlaneSubsetMass
import TiltedIsing.Impl.RG.ReferenceUVBranchingVariation
import TiltedIsing.Impl.RG.FiniteWindowTwoRunPlaneVariation

/-! # Placed Route B histories for arbitrary ordered source lengths -/

public section

open MeasureTheory
open TiltedIsing.Impl.RG TiltedIsing.Impl.Reference
open TiltedIsing.Impl.Reference.Packet7R1
open scoped ENNReal BigOperators

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun

/-- The chosen chart's history bound applies to any ordered source subword
when its prepared coefficients have finite weighted variation. Each
vertex uses the colours assigned by its actual source slots. The
shape majorant controls the variation after summing its Wick histories. -/
theorem packet9RouteBReferenceHistory_integrable_of_preparedMass
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ}
    {s : {v : ℝ // 0 < v}} (P : VacuumPacketOneMember W support s b) :
    ∃ C κ₀ : ℝ, 0 < C ∧ 0 < κ₀ ∧
      ∀ (i : W.weights × DressedSourceParameter s.val b) (g : ℂ) (j M : ℕ)
        (κ : ℝ) (B : SelectedPlaneWords),
        0 ≤ κ → κ ≤ κ₀ →
        let D := packet7C3SelectedChart P i
        ‖nativeStepRatio D g j‖ ≤ 1 / 2 →
        (∀ f n, Even f → 2 ≤ f → n ≤ M → ∀ β col,
          IsFiniteMeasure (B f n β col).variation ∧
            (∫⁻ y, referencePlanar_steinerWeight κ (((2 : ℝ)^j)⁻¹ • y)
              ∂(B f n β col).variation) < ⊤) →
        ∀ {f n : ℕ} (out : Fin f → SelectedPlaneLeg) (col : Fin n → Fin 3)
          (anchor : Fin f ⊕ Fin n) (hn : n ≤ M) (d : SelectedPlaneShape (m := n) out),
          let A := selectedPlaneOccurrenceFamily d
          let U := selectedPlaneVertexInput d B col
          let dirs := fun k l => selectedPlaneDirections (d.legs k l)
          (∀ H : PlaneContract.histories d,
            Integrable (fun y : PlacedBlocks d.fields d.sources ×
                (Fin H.1.val.toList.length → ℝ × ℝ) =>
              selectedPlaneOccurrenceFactor d * planeHistoryDensityAt D g j A d.pick
                (selectedPlaneBlackColour d) (selectedPlaneWhiteColour d) dirs H.1.val H.2.val
                (nativePositionHistoryPlacement A d.pick H 0 y.1 y.2))
              ((referenceUV_coefficientProduct U).variation.prod
                (Measure.pi fun _ : Fin H.1.val.toList.length =>
                  (volume : Measure (ℝ × ℝ))))) ∧
          (∫⁻ y, referencePlanar_steinerWeight κ (((2 : ℝ)^j)⁻¹ • y)
            ∂(selectedPlaneOccurrenceRow d D g j B col anchor).variation) ≤
              PlaneContract.shapeMajorant C κ j B col d := by
  obtain ⟨_, κI, _, hκI, hHistory⟩ := selectedPositionPlaneHistory_integrable P
  obtain ⟨C, κV, hC, hκV, hRow⟩ := selectedPositionPlanePlacedHistory_weightedCoefficient P
  refine ⟨C, min κI κV, hC, lt_min hκI hκV, ?_⟩
  intro i g j M κ B hκ hCap D hz hMass f n out col anchor hn d A U dirs
  have hSourceCard : n = ∑ k, d.sources k := by
    simpa only [Fintype.card_fin, Fintype.card_sigma] using Fintype.card_congr d.sourceSlots
  have hInput (k : Fin (d.r + 1)) :
      IsFiniteMeasure (U k).variation ∧
        (∫⁻ y, referencePlanar_steinerWeight κ (((2 : ℝ)^j)⁻¹ • y) ∂(U k).variation) < ⊤ := by
    have hk : d.sources k ≤ n :=
      (Finset.single_le_sum (fun l _ => Nat.zero_le (d.sources l))
        (Finset.mem_univ k)).trans_eq hSourceCard.symm
    have hField : 2 ≤ d.fields k := by
      obtain ⟨a, ha⟩ := d.fields_even k
      have := d.fields_positive k
      omega
    exact hMass (d.fields k) (d.sources k) (d.fields_even k) hField (hk.trans hn)
      (d.legs k) (fun l => col (d.sourceSlots.symm ⟨k, l⟩))
  let : ∀ k, IsFiniteMeasure (U k).variation := fun k => (hInput k).1
  have hSlots (k : Fin (d.r + 1)) : Nonempty (Fin (d.fields k) ⊕ Fin (d.sources k)) :=
    ⟨Sum.inl ⟨0, d.fields_positive k⟩⟩
  have hBlack : A.blackVertex = fun k => (d.pick (.inl k)).1 := by
    funext k
    simp [A, selectedPlaneOccurrenceFamily, GaussianOccurrenceFamily.blackVertex,
      firstTreeOccurrenceRelabel, jetKernelOneStepInputFamily, jetKernelOneStepInputEnum]
  have hWhite : A.whiteVertex = fun k => (d.pick (.inr (.inl k))).1 := by
    funext k
    have hIndex : k.addNat d.q = Fin.natAdd d.q k := by
      ext
      simp only [Fin.val_addNat, Fin.val_natAdd]
      omega
    have hSplit : finSumFinEquiv.symm (k.addNat d.q) = Sum.inr k := by
      rw [hIndex]
      exact finSumFinEquiv_symm_apply_natAdd k
    simp [A, selectedPlaneOccurrenceFamily, GaussianOccurrenceFamily.whiteVertex,
      firstTreeOccurrenceRelabel, jetKernelOneStepInputFamily, jetKernelOneStepInputEnum]
    rw [hSplit]
    simp [Equiv.sumAssoc_apply_inl_inr]
  have hDirs k l := PlaneContract.selectedPlaneDirections_length_le_two (d.legs k l)
  refine ⟨?_, ?_⟩
  · intro H
    simpa only [one_mul] using hHistory i g j hz κ hκ
      (hCap.trans (min_le_left _ _)) A d.pick hBlack hWhite H 0
      (selectedPlaneBlackColour d) (selectedPlaneWhiteColour d) dirs hDirs hSlots
      d.sourceSlots anchor U (selectedPlaneOccurrenceFactor d) (fun k => (hInput k).2)
  · unfold selectedPlaneOccurrenceRow planeHistoryRowSum
    refine (referenceUV_weightedVariation_finsetSum_le Finset.univ _ _).trans ?_
    unfold PlaneContract.shapeMajorant
    rw [Nat.card_eq_fintype_card, ← Finset.card_univ, ← nsmul_eq_mul, ← Finset.sum_const]
    refine Finset.sum_le_sum fun H _ => ?_
    let R := ((2 : ℝ)^j)⁻¹
    have hBound := hRow i g j hz κ hκ (hCap.trans (min_le_right _ _))
      A d.pick hBlack hWhite H 0 (selectedPlaneBlackColour d) (selectedPlaneWhiteColour d)
      dirs hDirs hSlots d.sourceSlots anchor U (selectedPlaneOccurrenceFactor d)
      (fun k => (hInput k).2)
    refine hBound.2.trans (mul_le_mul' le_rfl ?_)
    rw [mul_assoc]
    refine mul_le_mul' le_rfl ?_
    let x (k : Fin d.q) := dirs (d.pick (.inl k)).1 (d.pick (.inl k)).2
    let y (k : Fin d.q) := dirs (d.pick (.inr (.inl k))).1 (d.pick (.inr (.inl k))).2
    have hR : 0 < R := by unfold R; positivity
    have hCost := planeHistory_line_cost_le H.2.val x y C R hC.le hR
    exact hCost.trans_eq (by rw [wickSpanningTrees_toList_length H.1.val H.1.property])

/-- A summable Route B shape majorant realizes the next coefficient as
a finite measure with the required setwise signed sum. -/
theorem packet9RouteBReferenceSuccessor_of_summableShapes
    (D : AdaptedInfraredCutoffData) (g : ℂ) (j : ℕ)
    (B : SelectedPlaneWords) {f n : ℕ} (out : Fin f → SelectedPlaneLeg)
    (col : Fin n → Fin 3) (anchor : Fin f ⊕ Fin n)
    {C κ : ℝ} (hκ : 0 ≤ κ)
    (hRow : ∀ d : SelectedPlaneShape (m := n) out,
      (∫⁻ y, referencePlanar_steinerWeight κ (((2 : ℝ)^j)⁻¹ • y)
        ∂(selectedPlaneOccurrenceRow d D g j B col anchor).variation) ≤
          PlaneContract.shapeMajorant C κ j B col d)
    (hMass : (∑' d : SelectedPlaneShape (m := n) out,
      PlaneContract.shapeMajorant C κ j B col d) < ⊤) :
    ∃ T : VM f n, IsFiniteMeasure T.variation ∧
      (∫⁻ y, referencePlanar_steinerWeight κ (((2 : ℝ)^j)⁻¹ • y) ∂T.variation) ≤
        ∑' d : SelectedPlaneShape (m := n) out, PlaneContract.shapeMajorant C κ j B col d ∧
      ∀ E, HasSum (fun d : SelectedPlaneShape (m := n) out =>
        selectedPlaneOccurrenceRow d D g j B col anchor E) (T E) := by
  let : Nonempty (Fin f ⊕ Fin n) := ⟨anchor⟩
  let μ (d : SelectedPlaneShape (m := n) out) := selectedPlaneOccurrenceRow d D g j B col anchor
  let w (y : Pos f n) := referencePlanar_steinerWeight κ (((2 : ℝ)^j)⁻¹ • y)
  have hUnweighted (d : SelectedPlaneShape (m := n) out) :
      (μ d).variation Set.univ ≤ ∫⁻ y, w y ∂(μ d).variation := by
    simpa only [lintegral_one] using
      lintegral_mono (fun y => referencePlanar_steinerWeight_one_le κ hκ (((2 : ℝ)^j)⁻¹ • y))
  have hTotal : (∑' d, (μ d).variation Set.univ) ≠ ⊤ :=
    ((ENNReal.tsum_le_tsum fun d => (hUnweighted d).trans (hRow d)).trans_lt hMass).ne
  obtain ⟨T, hFinite, hSum⟩ := p180CountableSumPairMeasures_with_finite_variation μ hTotal
  refine ⟨T, hFinite, ?_, hSum⟩
  have hVar : T.variation ≤ Measure.sum (fun d => (μ d).variation) := by
    refine VectorMeasure.variation_le_of_forall_enorm_le fun E hE => ?_
    rw [← (hSum E).tsum_eq, Measure.sum_apply _ hE]
    exact enorm_tsum_le_tsum_enorm.trans
      (ENNReal.tsum_le_tsum fun d => VectorMeasure.enorm_measure_le_variation (μ d) E)
  refine (lintegral_mono' hVar le_rfl).trans ?_
  rw [lintegral_sum_measure]
  exact ENNReal.tsum_le_tsum hRow

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun
end
