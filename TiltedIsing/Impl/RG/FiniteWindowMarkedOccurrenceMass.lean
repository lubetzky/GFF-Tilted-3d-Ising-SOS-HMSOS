-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.SelectedMovingRatioSection
import all TiltedIsing.Impl.RG.SelectedMovingRatioOccurrenceMass
import TiltedIsing.Impl.Reference.LatticeMixedPlacement
import TiltedIsing.Impl.Reference.PositionPlanePlacementMass
import TiltedIsing.Impl.RG.TorusFirstStepImageLineLiftEquiv

/-! # Variation price of a scalar history with any number of source slots -/

public section

open Filter MeasureTheory Set
open scoped BigOperators ENNReal Topology

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Weak51 TiltedIsing.Impl.Grassmann TwoBlock
open TiltedIsing.Impl.RG.Packet3
open TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun

/-- The scalar history at a guarded incoming ratio has a product variation bound for any ordered
retained source list and any anchor in that list. The selected-line and residual Gram constants
are those of the general placement estimate. -/
theorem selectedPositionTorusMarkedHistory_variation_le_atRatio
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b) :
    ∃ B κ₀ : ℝ, 0 < B ∧ 0 < κ₀ ∧
    ∀ (i : W.weights × DressedSourceParameter s.val b) (z : ℂ) (j : ℕ),
      let D := packet7C3SelectedChart P i
      let R := ((2 : ℝ)^j)⁻¹
      ‖z‖ ≤ 1/2 →
      ∀ {L : ℝ}, 0 < L → 1 ≤ R * L →
      ∀ [Fact (0 < (packet7InitialRadius D / 2) * L)]
        [Fact (0 < R * ((packet7InitialRadius D / 2) * L))]
        (κ : ℝ), 0 ≤ κ → κ ≤ κ₀ →
      ∀ {r q m : ℕ} {f src : Fin (r+1) → ℕ}
        (A : GaussianOccurrenceFamily (Fin (r+1)) (q+q+0))
        (pick : Fin q ⊕ (Fin q ⊕ Fin 0) ≃ Σ k, Fin (f k))
        (hb : A.blackVertex = fun k => (pick (.inl k)).1)
        (hw : A.whiteVertex = fun k => (pick (.inr (.inl k))).1)
        (H : JetKernelOneStepWickHistories A.blackVertex A.whiteVertex)
        (root : Fin (r+1)) (χ ψ : Fin q → Bool)
        (dirs : ∀ k, Fin (f k) → List (Fin 2)),
        (∀ k l, (dirs k l).length ≤ 2) → (∀ k, Even (f k)) →
        ∀ (keepSource : Fin m → Σ k, Fin (src k))
          (anchor : Fin 0 ⊕ Fin m)
          (U : ∀ k, VectorMeasure ((Fin (f k) ⊕ Fin (src k)) → ℝ × ℝ) ℂ)
          [∀ k, IsFiniteMeasure (U k).variation] (factor : ℂ),
          let T := (packet7InitialRadius D / 2) * L
          let K := (∑ h : Fin q, (dirs (pick (.inl h)).1 (pick (.inl h)).2).length) +
            ∑ h : Fin q, (dirs (pick (.inr (.inl h))).1 (pick (.inr (.inl h))).2).length
          let M k := ∫⁻ y, referenceUV_torusSteinerWeight (R*T) κ (fun l => R • y l)
            ∂(U k).variation
          (∀ k, M k < ⊤) →
          (nativePositionPlacedHistoryRow (selectedTorusGeometryAtRatio D z j L)
            A pick H root χ ψ dirs keepSource anchor U factor).variation Set.univ ≤
              (∏ k, M k) * (‖factor‖ₑ * (ENNReal.ofReal (B/R)^r *
                ENNReal.ofReal (((384/Real.pi^2)*R)^(q-r)) * ENNReal.ofReal ((2*R)^K))) := by
  classical
  obtain ⟨B, κ₀, hB, hκ₀, hBound⟩ := selectedTorusPlacement_retainedSources_le_atRatio P
  refine ⟨B, κ₀, hB, hκ₀, ?_⟩
  intro i z j D R hz L hL hside _ _ κ hκ hcap r q m f src A pick hb hw H root χ ψ dirs
    hDirs _hEven keepSource anchor U _ factor T K M hFin
  letI : Nonempty (Fin 0 ⊕ Fin m) := ⟨anchor⟩
  let e : Fin 0 → GeneratorSpace 0 := Fin.elim0
  let u : Finset (Fin (2*0)) := ∅
  have hUnit : (monomialBasis 0).coord u (ExteriorAlgebra.ιMulti ℂ 0 e) = 1 := by
    rw [ExteriorAlgebra.ιMulti_zero_apply]
    change (monomialBasis 0).coord ∅ (1 : Algebra 0) = 1
    rw [← monomialBasis_empty 0]
    simp
  let S := H.1.val
  let Y := ∀ k, (Fin (f k) ⊕ Fin (src k)) → ℝ × ℝ
  let X := Fin S.toList.length → ℝ × ℝ
  let μ := referenceUV_coefficientProduct U
  let mC := Measure.pi (fun _ : Fin S.toList.length =>
    (volume : Measure (ℝ × ℝ)).restrict (Metric.closedBall 0 (T/2)))
  let shift (p : Y × X) := nativePositionHistoryPlacement A pick H root p.1 p.2
  let retained (p : Y × X) : (Fin 0 ⊕ Fin m) → ℝ × ℝ :=
    Sum.elim
      (fun l => shift p (pick (.inr (.inr l))).1 (.inl (pick (.inr (.inr l))).2))
      (fun l => shift p (keepSource l).1 (.inr (keepSource l).2))
  let keep (p : Y × X) := referenceUV_wrapReanchor T anchor (retained p)
  let mat (p : Y × X) := torusCovarianceAtRatio D z j L χ ψ
    (fun k => shift p (pick (.inl k)).1 (.inl (pick (.inl k)).2))
    (fun k => shift p (pick (.inr (.inl k))).1 (.inl (pick (.inr (.inl k))).2))
    (fun k => dirs (pick (.inl k)).1 (pick (.inl k)).2)
    (fun k => dirs (pick (.inr (.inl k))).1 (pick (.inr (.inl k))).2)
  let G (p : Y × X) := referenceUV_liftSign (referenceUV_wrapImages T anchor (retained p)) *
    (1 * nativePositionHistoryDensity A (mat p) S H.2.val)
  let C := ENNReal.ofReal (B/R)^r * ENNReal.ofReal (((384/Real.pi^2)*R)^(q-r)) *
    ENNReal.ofReal ((2*R)^K)
  have hRow : nativePositionPlacedHistoryRow (selectedTorusGeometryAtRatio D z j L)
      A pick H root χ ψ dirs keepSource anchor U 1 =
        pinnedHistoryPushforward μ mC G keep := rfl
  have hLen : S.toList.length = r := wickSpanningTrees_toList_length S H.1.property
  have hSection (y : Y) : (∫⁻ x, ‖G (y,x)‖ₑ ∂mC) ≤
      (∏ k, referenceUV_torusSteinerWeight (R*T) κ (fun l => R • y k l)) * C := by
    as_aux_lemma =>
      have h := hBound i z j hz hL hside κ hκ hcap A e u pick hb hw H root y keepSource
        anchor χ ψ dirs hDirs (fun _ => 1) 1 zero_le_one (fun o => by
          simpa using referenceUV_torusSteinerWeight_one_le (R*T) κ hκ (fun l => R • o l))
      have hd (x : X) : ‖G (y,x)‖ₑ = ‖referenceUV_markedDensity A id id e
          (mat (y,x)) u S H.2.val‖ₑ := by
        dsimp only [G]
        rw [one_mul, enorm_mul, referenceUV_liftSign_enorm, one_mul,
          referenceUV_markedDensity_eq_nativePositionHistoryDensity, hUnit, mul_one]
      simp_rw [hd]
      dsimp only at h
      simp only [ENNReal.ofReal_one, one_mul, hUnit, enorm_one, mul_one] at h
      refine h.trans_eq ?_
      dsimp only [C, K, R, S, T, D]
      rw [hLen]
  have hShift : Measurable shift := nativePositionHistoryPlacement_measurable A pick H root
  have hRetained : Measurable retained := by
    apply Measurable.of_eval
    intro l
    cases l with
    | inl l => exact l.elim0
    | inr l =>
      exact (measurable_pi_apply _).comp ((measurable_pi_apply _).comp hShift)
  have hkeep : Measurable keep := (referenceUV_wrapReanchor_measurable T anchor).comp hRetained
  let bl (p : Y × X) (k : Fin q) := shift p (pick (.inl k)).1 (.inl (pick (.inl k)).2)
  let wh (p : Y × X) (k : Fin q) :=
    shift p (pick (.inr (.inl k))).1 (.inl (pick (.inr (.inl k))).2)
  have hPos (v : Σ k, Fin (f k)) : Measurable (fun p : Y × X => shift p v.1
      (.inl v.2)) :=
    (measurable_pi_apply (.inl v.2 : Fin (f v.1) ⊕ Fin (src v.1))).comp
      ((measurable_pi_apply v.1).comp hShift)
  have hBlack : Measurable bl := Measurable.of_eval fun k => hPos (pick (.inl k))
  have hWhite : Measurable wh := Measurable.of_eval fun k => hPos (pick (.inr (.inl k)))
  have hG : Measurable G := by
    have hMat := (measurable_torusCovarianceAtRatio D z j hL χ ψ
      (fun k => dirs (pick (.inl k)).1 (pick (.inl k)).2)
      (fun k => dirs (pick (.inr (.inl k))).1 (pick (.inr (.inl k))).2)).comp
      (hBlack.prodMk hWhite)
    have hDensity :=
      (continuous_nativePositionHistoryDensity A S H.1.property H.2.val).measurable.comp hMat
    exact ((measurable_of_countable (referenceUV_liftSign (f := 0) (q := m))).comp
      ((referenceUV_wrapImages_measurable T anchor).comp hRetained)).mul
      (measurable_const.mul hDensity)
  have hM (k : Fin (r+1)) : Measurable (fun y : (Fin (f k) ⊕ Fin (src k)) → ℝ × ℝ =>
      referenceUV_torusSteinerWeight (R*T) κ (fun l => R • y l)) := by
    cases isEmpty_or_nonempty (Fin (f k) ⊕ Fin (src k))
    · have heq (y : (Fin (f k) ⊕ Fin (src k)) → ℝ × ℝ) : y = 0 := Subsingleton.elim _ _
      simp_rw [heq, measurable_const]
    · exact (referenceUV_torusSteinerWeight_measurable (R*T) κ).comp
        (Measurable.of_eval fun l => (measurable_pi_apply l).const_smul R)
  have hC : C < ⊤ := by dsimp only [C]; finiteness
  have hVariation := variation_pinnedHistoryPushforward_le_of_section U mC G hG keep hkeep
    _ hM hFin C hC hSection
  have hFactor := nativePositionPlacedHistoryRow_factor (selectedTorusGeometryAtRatio D z j L)
    A pick H root χ ψ dirs keepSource anchor U factor
  change (nativePositionPlacedHistoryRow (selectedTorusGeometryAtRatio D z j L)
      A pick H root χ ψ dirs keepSource anchor U factor).variation univ ≤ _
  rw [hFactor, hRow, VectorMeasure.variation_smul, Measure.smul_apply, ENNReal.smul_def]
  refine (mul_le_mul' le_rfl hVariation).trans_eq ?_
  change ‖factor‖ₑ * ((∏ k, M k) * C) = (∏ k, M k) * (‖factor‖ₑ * C)
  ac_rfl

end TiltedIsing.Impl.Reference.Packet7R1
