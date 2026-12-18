-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.WardAbsoluteUnaryHistory
public import TiltedIsing.Impl.Reference.PositionShellSubsets
import TiltedIsing.Impl.Reference.PositionSubsetPairing
import TiltedIsing.Impl.Reference.SquareChartUnaryDensity
import all TiltedIsing.Impl.Reference.LabelledSubsetIntegral
import TiltedIsing.Impl.RG.ReferenceUVContractionProduct
import Mathlib.Tactic

public section

open MeasureTheory
open scoped BigOperators

namespace TiltedIsing.Impl.RG.Weak51.WardMerger

open TiltedIsing.Impl.Reference Packet7R1 GMT20Parameters TwoBlock

private theorem unaryProduct_pushforward_pair
    {Y Z P : Type*} [MeasurableSpace Y] [MeasurableSpace Z] [MeasurableSpace P]
    (U : VectorMeasure Y ℂ) [IsFiniteMeasure U.variation]
    (M : Measure P) [IsProbabilityMeasure M]
    (den : Y → ℂ) (hDen : Measurable den) (hInt : U.Integrable den)
    (keep : Y → Z) (hKeep : Measurable keep)
    (F : Z → ℂ) (hF : Measurable F) (Bd : ℝ) (hBd : ∀ z, ‖F z‖ ≤ Bd) :
    let μ := referenceUV_coefficientProduct (fun _ : Fin 1 => U)
    let ν := pinnedHistoryPushforward μ M (fun p => den (p.1 0)) (fun p => keep (p.1 0))
    IsFiniteMeasure ν.variation ∧
      (∫ᵛ z, F z ∂[ContinuousLinearMap.mul ℝ ℂ; ν]) =
        ∫ᵛ y, F (keep y) * den y ∂[ContinuousLinearMap.mul ℝ ℂ; U] := by
  intro μ ν
  let : IsFiniteMeasure μ.variation := referenceUV_coefficientProduct_finite (fun _ : Fin 1 => U)
  have hProdInt : μ.Integrable (fun y => den (y 0)) := by
    simpa only [Fin.prod_univ_one] using
      (referenceUV_coefficientProduct_integrable (fun _ : Fin 1 => U) (fun _ => den) (fun _ => hInt))
  let d (p : (Fin 1 → Y) × P) := den (p.1 0)
  let k (p : (Fin 1 → Y) × P) := keep (p.1 0)
  have hEval : Measurable (fun p : (Fin 1 → Y) × P => p.1 0) :=
    (measurable_pi_apply (0 : Fin 1)).comp measurable_fst
  have hM := pinnedHistoryPushforward_spec μ M d (hDen.comp hEval)
    (hProdInt.comp_fst M) k (hKeep.comp hEval)
  refine ⟨hM.1, ?_⟩
  change (∫ᵛ z, F z ∂[ContinuousLinearMap.mul ℝ ℂ; pinnedHistoryPushforward μ M d k]) = _
  rw [hM.2.2 F hF Bd hBd]
  dsimp only [d, k]
  simp only [integral_const, measureReal_def, measure_univ, ENNReal.toReal_one, one_smul]
  have hTest : U.Integrable (fun y => F (keep y) * den y) :=
    hInt.bdd_mul (c := Bd) (hF.comp hKeep).aestronglyMeasurable
      (Filter.Eventually.of_forall fun y => hBd (keep y))
  simpa only [Fin.prod_univ_one, μ] using
    (referenceUV_coefficientProduct_pair (fun _ : Fin 1 => U)
      (fun _ y => F (keep y) * den y) (fun _ => hTest))

/-- Pairing the absolute one-root coefficient with a bounded test inserts
the signed determinant on the original incoming positions. The outgoing
test sees exactly the retained field positions and the incoming source
positions. -/
theorem wardAbsoluteUnaryCoefficient_pair
    (D : AdaptedInfraredCutoffData) (g : ℂ) (j : ℕ) {L : ℝ}
    (hL : 0 < L) (hz : ‖nativeStepRatio D g j‖ ≤ 1/2)
    [Fact (0 < packet7InitialRadius D / 2 * L)]
    {f m : ℕ} {β : Fin f → Bool × Bool}
    (K : NativePositionRetainedSubset (fun _ : Fin 1 => f) (fun _ => β))
    (dirs : Fin f → List (Fin 2)) (hDirs : ∀ l, (dirs l).length ≤ 2)
    (U : VectorMeasure ((Fin f ⊕ Fin m) → ℝ × ℝ) ℂ) [IsFiniteMeasure U.variation]
    (ζ : ℂ) (F : ((Fin K.degree ⊕ Fin m) → ℝ × ℝ) → ℂ)
    (hF : Measurable F) (Bd : ℝ) (hBd : ∀ x, ‖F x‖ ≤ Bd) :
    let B (i : Fin K.pairs) := (K.pick (.inl i)).2
    let W (i : Fin K.pairs) := (K.pick (.inr (.inl i))).2
    let ret (i : Fin K.degree) := (K.pick (.inr (.inr i))).2
    let den (y : (Fin f ⊕ Fin m) → ℝ × ℝ) :=
      K.occurrences.wickSign *
        (nativeOrdinaryLabelledPlacementCovariance D g j L
          (fun i => (β (B i)).1) (fun i => (β (W i)).1)
          (fun i => y (.inl (B i))) (fun i => y (.inl (W i)))
          (dirs ∘ B) (dirs ∘ W)).det
    (∫ᵛ x, F x ∂[ContinuousLinearMap.mul ℝ ℂ;
      K.coefficient (wardAbsoluteShellGeometry D g j L) 0 (fun _ => dirs)
        (fun l => ⟨0,l⟩) (fun _ => U) (fun _ => ζ) 1]) =
      ζ^(f/2) * ∫ᵛ y, F (y ∘ Sum.map ret id) * den y
        ∂[ContinuousLinearMap.mul ℝ ℂ; U] := by
  classical
  intro B W ret den
  let Y := (Fin f ⊕ Fin m) → ℝ × ℝ
  let μ := referenceUV_coefficientProduct (fun _ : Fin 1 => U)
  let A := K.occurrences
  let Hist := JetKernelOneStepWickHistories A.blackVertex A.whiteVertex
  let pin : Fin K.degree ⊕ Fin m := .inl ⟨0, K.degree_pos⟩
  let keep (l : Fin m) : Σ _ : Fin 1, Fin m := ⟨0,l⟩
  let χ (i : Fin K.pairs) := (β (B i)).1
  let ψ (i : Fin K.pairs) := (β (W i)).1
  let ν (H : Hist) := nativePositionPlacedHistoryRow (wardAbsoluteShellGeometry D g j L)
    A K.pick H 0 χ ψ (fun _ => dirs) keep pin (fun _ => U) 1
  let π (y : Y) : (Fin K.degree ⊕ Fin m) → ℝ × ℝ := y ∘ Sum.map ret id
  have hπ : Measurable π := Measurable.of_eval fun i => measurable_pi_apply (Sum.map ret id i)
  have hDen := nativeSquareUnaryDensity_integrable_and_le (m := m) D g j hL hz B W
    χ ψ (dirs ∘ B) (dirs ∘ W) (fun i => hDirs (B i)) (fun i => hDirs (W i)) A.wickSign
  have hInt : U.Integrable den := hDen.2 U
  have hDenM : Measurable den := by
    apply Measurable.const_mul
    apply Continuous.measurable
    apply Continuous.matrix_det
    apply continuous_matrix
    intro i k
    unfold nativeOrdinaryLabelledPlacementCovariance
    dsimp only [Matrix.of_apply]
    apply continuous_finsetSum
    intro l _
    let c := packet7InitialRadius D
    let T := c/2*L
    let a : ℂ := (Real.sqrt ((c/2)^3 * (packet7C3Parameters D).sqrtDisc) : ℂ)⁻¹
    let E : Fin 2 → ℝ × ℝ := ![(1,0),(0,1)]
    have hB := (nativeOrdinaryOccurrenceJet_continuous c L T a (χ i,true) ((dirs (B i)).map E)).comp
      (show Continuous (fun x : Y => x (.inl (B i))) from continuous_apply _)
    have hW := (nativeOrdinaryOccurrenceJet_continuous c L T a (ψ k,false) ((dirs (W k)).map E)).comp
      (show Continuous (fun x : Y => x (.inl (W k))) from continuous_apply _)
    exact (((continuous_apply (phiIdx l false)).comp hB).mul continuous_const).mul
      ((continuous_apply (phiIdx l true)).comp hW)
  have hRows (H : Hist) : IsFiniteMeasure (ν H).variation ∧
      (∫ᵛ x, F x ∂[ContinuousLinearMap.mul ℝ ℂ; ν H]) =
        ∫ᵛ y, F (π y) * den y ∂[ContinuousLinearMap.mul ℝ ℂ; U] := by
    let M : Measure (Fin H.1.val.toList.length → ℝ × ℝ) := Measure.pi fun _ =>
      volume.restrict (Metric.closedBall (0 : ℝ × ℝ) ((packet7InitialRadius D/2*L)/2))
    have hν : ν H = pinnedHistoryPushforward μ M (fun p => den (p.1 0))
        (fun p => π (p.1 0)) := by
      simp only [ν, nativePositionPlacedHistoryRow, nativePositionConnectedHistoryRow,
        wardAbsoluteShellGeometry, nativePositionShellGeometryT, nativePositionOneVertex_historyPlacement,
        one_mul, id_eq]
      apply congrArg₂ (pinnedHistoryPushforward μ M)
      · funext p
        rw [nativePositionOneVertex_density_det A _ H]
        simp only [den, χ, ψ, B, W, Fin.eq_zero]
        rfl
      · funext p i
        cases i with
        | inl i => simp only [Sum.elim_inl, π, Function.comp_apply, Sum.map_inl, ret, Fin.eq_zero]
        | inr i => rfl
    let : IsEmpty (Fin H.1.val.toList.length) :=
      Fin.isEmpty_iff.mpr (nativePositionOneVertex_history_length H)
    let : IsProbabilityMeasure M := ⟨Measure.pi_empty_univ _⟩
    rw [hν]
    exact unaryProduct_pushforward_pair U M den hDenM hInt π hπ F hF Bd hBd
  rw [K.coefficient_pair_eq_historySum_of_finiteRows (wardAbsoluteShellGeometry D g j L)
    0 (fun _ => dirs) keep (fun _ => U) (fun _ => ζ) 1 F hF Bd hBd (fun H => (hRows H).1)]
  have hPair (H : Hist) := (hRows H).2
  simp only [Nat.factorial_zero, Nat.cast_one, inv_one, one_mul, Fin.prod_univ_succ, Fin.prod_univ_zero, mul_one]
  change ζ^(f/2) * (∑ H : Hist, ∫ᵛ x, F x ∂[ContinuousLinearMap.mul ℝ ℂ; ν H]) = _
  have hCard : Fintype.card Hist = 1 := nativePositionOneVertex_history_card _ A.blackVertex A.whiteVertex
  simp only [hPair, Finset.sum_const, Finset.card_univ, hCard, one_nsmul, π]

end TiltedIsing.Impl.RG.Weak51.WardMerger
