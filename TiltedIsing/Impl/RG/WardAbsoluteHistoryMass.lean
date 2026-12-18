-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.PositionShellPlacement
import all TiltedIsing.Impl.Reference.LatticeMixedSignedWord
import TiltedIsing.Impl.Reference.LatticeMixedCoefficients
import TiltedIsing.Impl.RG.ReferencePlanarQuotientSteiner
import all TiltedIsing.Impl.RG.ReferenceUVTorusRestoredTests
import TiltedIsing.Impl.RG.TorusFirstStepImageLineLiftEquiv
import Mathlib.Tactic

@[expose] public section

open MeasureTheory Set
open scoped BigOperators ENNReal

namespace TiltedIsing.Impl.RG.Weak51.WardMerger

open TiltedIsing.Impl.Reference TiltedIsing.Impl.RG.Packet3
open TiltedIsing.Impl.Grassmann GMT20Parameters Packet7R1 TwoBlock

/-- Use the central tree chart and dressed torus covariance while
retaining the absolute positions relative to the prescribed input root. -/
noncomputable def wardAbsoluteShellGeometry (D : AdaptedInfraredCutoffData)
    (g : ℂ) (j : ℕ) (L : ℝ) [Fact (0 < packet7InitialRadius D / 2 * L)] :
    NativePositionShellGeometry :=
  { nativePositionShellGeometryT D g j L with
    reanchor := fun _ => id
    phase := fun _ _ => 1 }

/-- One rooted torus history has the same incoming variation budget
before wrapping its output. The section estimate is used before the
signed pushforward, so the bound applies to absolute root positions. -/
theorem selectedWardAbsoluteHistory_weightedMass
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b) :
    ∃ B κ₀ : ℝ, 0 < B ∧ 0 < κ₀ ∧
      ∀ (i : W.weights × DressedSourceParameter s.val b) (g : ℂ) (j : ℕ),
      let D := packet7C3SelectedChart P i
      let T (L : ℝ) := (packet7InitialRadius D / 2) * L
      let R := ((2 : ℝ)^j)⁻¹
      ‖nativeStepRatio D g j‖ ≤ 1/2 →
      ∀ (L : ℝ), 0 < L →
      ∀ [Fact (0 < T L)] [Fact (0 < R*T L)] (κ : ℝ), 0 ≤ κ → κ ≤ κ₀ →
      ∀ {r q t m s : ℕ} {f src : Fin (r+1) → ℕ}
        (A : GaussianOccurrenceFamily (Fin (r+1)) (q+q+t))
        (e : Fin t → GeneratorSpace m) (u : Finset (Fin (2*m)))
        (pick : Fin q ⊕ (Fin q ⊕ Fin t) ≃ Σ i, Fin (f i))
        (χ ψ : Fin q → Bool) (keepSource : Fin s → Σ i, Fin (src i)) (anchor : Fin t ⊕ Fin s)
        (dirs : ∀ i, Fin (f i) → List (Fin 2)), (∀ i l, (dirs i l).length ≤ 2) →
        A.blackVertex = (fun i => (pick (.inl i)).1) →
        A.whiteVertex = (fun i => (pick (.inr (.inl i))).1) →
        ∀ (H : JetKernelOneStepWickHistories A.blackVertex A.whiteVertex) (root : Fin (r+1))
          (U : ∀ i, VectorMeasure ((Fin (f i) ⊕ Fin (src i)) → ℝ × ℝ) ℂ)
          [∀ i, IsFiniteMeasure (U i).variation],
        let a := (monomialBasis m).coord u (ExteriorAlgebra.ιMulti ℂ t e)
        let kCon := (∑ h : Fin q, (dirs (pick (.inl h)).1 (pick (.inl h)).2).length) +
          ∑ h : Fin q, (dirs (pick (.inr (.inl h))).1 (pick (.inr (.inl h))).2).length
        let row := nativePositionPlacedHistoryRow (wardAbsoluteShellGeometry D g j L)
          A pick H root χ ψ dirs keepSource anchor U a
        IsFiniteMeasure row.variation ∧
          (∫⁻ z, referenceUV_torusSteinerWeight (R*T L) κ (fun l => R • z l) ∂row.variation) ≤
          (∏ i, ∫⁻ y, referenceUV_torusSteinerWeight (R*T L) κ (fun l => R • y l) ∂(U i).variation) *
            (‖a‖ₑ * (ENNReal.ofReal (B/R)^r *
              ENNReal.ofReal (((384/Real.pi^2)*R)^(q-r)) * ENNReal.ofReal ((2*R)^kCon))) := by
  classical
  obtain ⟨B, κ₀, hB, hκ₀, hWeighted⟩ := selectedLabelledPlacement_chartSection_retainedSources_le P
  refine ⟨B, κ₀, hB, hκ₀, ?_⟩
  intro i g j D T R hz L hL _ _ κ hκ hk r q t m s f src A e u pick χ ψ keepSource anchor
    dirs hdirs hb hw H root U _ a kCon row
  let S := H.1.val
  let Y := ∀ i, (Fin (f i) ⊕ Fin (src i)) → ℝ × ℝ
  let X := Fin S.toList.length → ℝ × ℝ
  let Ω := (Fin t ⊕ Fin s) → ℝ × ℝ
  let W (z : Ω) := referenceUV_torusSteinerWeight (R*T L) κ (fun l => R • z l)
  let μ := Measure.pi (fun _ : Fin S.toList.length =>
    (volume : Measure (ℝ × ℝ)).restrict (Metric.closedBall 0 (T L/2)))
  let shifted (p : Y × X) := nativePositionHistoryPlacement A pick H root p.1 p.2
  let out (y : Y) : Ω :=
    let pos k := y (pick k).1 (.inl (pick k).2)
    Sum.elim (pos ∘ Sum.inr ∘ Sum.inr) (fun l => y (keepSource l).1 (.inr (keepSource l).2))
  let keep (p : Y × X) := out (shifted p)
  let C (p : Y × X) := nativeOrdinaryLabelledPlacementCovariance D g j L χ ψ
    (fun h => shifted p (pick (.inl h)).1 (.inl (pick (.inl h)).2))
    (fun h => shifted p (pick (.inr (.inl h))).1 (.inl (pick (.inr (.inl h))).2))
    (fun h => dirs (pick (.inl h)).1 (pick (.inl h)).2)
    (fun h => dirs (pick (.inr (.inl h))).1 (pick (.inr (.inl h))).2)
  let F (p : Y × X) := a * nativePositionHistoryDensity A (C p) S H.2.val
  let word := nativeMixedLabelledRestoredWordTest D g j L A e u S H.2.val pick χ ψ dirs keepSource anchor
  let sign (p : Y × X) := referenceUV_liftSign (referenceUV_wrapImages (T L) anchor (keep p))
  have hShift : Measurable shifted := nativePositionHistoryPlacement_measurable A pick H root
  have hY (i : Fin (r+1)) (l : Fin (f i) ⊕ Fin (src i)) :
      Measurable (fun y : Y => y i l) := (measurable_pi_apply l).comp (measurable_pi_apply i)
  have hKeep : Measurable keep := by
    apply Measurable.of_eval
    intro k
    cases k with
    | inl k => exact (hY (pick (.inr (.inr k))).1 (.inl (pick (.inr (.inr k))).2)).comp hShift
    | inr k => exact (hY (keepSource k).1 (.inr (keepSource k).2)).comp hShift
  have hSign : Measurable sign := (measurable_of_countable referenceUV_liftSign).comp
    ((referenceUV_wrapImages_measurable (T L) anchor).comp hKeep)
  have hNormSign (p : Y × X) : ‖sign p‖ₑ = 1 := referenceUV_liftSign_enorm _
  have hDens (p : Y × X) :
      referenceUV_markedDensity A id id e (C p) u S H.2.val = F p := by
    rw [referenceUV_markedDensity_eq_nativePositionHistoryDensity, mul_comm]
  have hSigned (p : Y × X) : word (fun _ => 1) (shifted p) = sign p * F p := by
    rw [← hDens p]
    simp only [word, nativeMixedLabelledRestoredWordTest, mul_one]
    rfl
  have hRaw (p : Y × X) : F p = sign p * word (fun _ => 1) (shifted p) := by
    rw [hSigned, ← mul_assoc]
    change _ = (referenceUV_liftSign _ * referenceUV_liftSign _) * _
    rw [TiltedIsing.Impl.RG.liftSign_mul_self, one_mul]
  obtain ⟨hWord, C₀, hC₀⟩ := mixedRestoredWordTest_measurable_bounded
    D g j L hL A e u S H.1.property H.2.val pick χ ψ dirs keepSource anchor
    (fun _ => 1) measurable_const 1 (fun _ => norm_one.le)
  have hF : Measurable F := by
    rw [show F = fun p => sign p * word (fun _ => 1) (shifted p) from funext hRaw]
    exact hSign.mul (hWord.comp hShift)
  haveI : ∀ _ : Fin S.toList.length, IsFiniteMeasure
      ((volume : Measure (ℝ × ℝ)).restrict (Metric.closedBall 0 (T L/2))) :=
    fun _ => isFiniteMeasure_restrict.mpr (isCompact_closedBall _ _).measure_ne_top
  haveI : IsFiniteMeasure (referenceUV_coefficientProduct U).variation :=
    referenceUV_coefficientProduct_finite U
  have hFi : Integrable F ((referenceUV_coefficientProduct U).variation.prod μ) := by
    refine Integrable.of_bound hF.aestronglyMeasurable C₀ (Filter.Eventually.of_forall fun p => ?_)
    have hs : ‖sign p‖ = 1 := by simpa using congrArg ENNReal.toReal (hNormSign p)
    rw [hRaw, norm_mul, hs, one_mul]
    exact hC₀ (shifted p)
  let : Nonempty (Fin t ⊕ Fin s) := ⟨anchor⟩
  have hW : Measurable W := (referenceUV_torusSteinerWeight_measurable _ _).comp
    (Measurable.of_eval fun l => (measurable_pi_apply l).const_smul R)
  have hIn (i : Fin (r+1)) : Measurable (fun y : (Fin (f i) ⊕ Fin (src i)) → ℝ × ℝ =>
      referenceUV_torusSteinerWeight (R*T L) κ (fun l => R • y l)) := by
    cases isEmpty_or_nonempty (Fin (f i) ⊕ Fin (src i))
    · have hY (y : (Fin (f i) ⊕ Fin (src i)) → ℝ × ℝ) : y = 0 := Subsingleton.elim _ _
      simp_rw [hY, measurable_const]
    · exact (referenceUV_torusSteinerWeight_measurable _ _).comp
        (Measurable.of_eval fun l => (measurable_pi_apply l).const_smul R)
  let B₀ := ‖a‖ₑ * (ENNReal.ofReal (B/R)^r *
    ENNReal.ofReal (((384/Real.pi^2)*R)^(q-r)) * ENNReal.ofReal ((2*R)^kCon))
  have hSection (y : Y) : (∫⁻ x, ‖F (y,x)‖ₑ * W (keep (y,x)) ∂μ) ≤
      (∏ i, referenceUV_torusSteinerWeight (R*T L) κ (fun l => R • y i l)) * B₀ := by
    let Wtest (z : Ω) := ((W z).toReal : ℂ)
    have hWnorm (z : Ω) : ‖Wtest z‖ₑ = W z := by
      have hz : W z ≠ ⊤ := ENNReal.ofReal_ne_top
      dsimp only [Wtest]
      rw [← ofReal_norm, Complex.norm_of_nonneg ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hz]
    have hWeight (z : Ω) : ‖Wtest z‖ₑ ≤ ENNReal.ofReal 1 * W z := by
      rw [hWnorm, ENNReal.ofReal_one, one_mul]
    have h := hWeighted i g j hz hL κ hκ hk A e u pick hb hw H root y keepSource anchor χ ψ
      dirs hdirs Wtest 1 zero_le_one hWeight
    dsimp only at h
    simp only [ENNReal.ofReal_one, one_mul] at h
    refine (le_of_eq ?_).trans (h.trans_eq ?_)
    · apply lintegral_congr
      intro x
      change _ = ‖Wtest (referenceUV_wrapReanchor (T L) anchor (keep (y,x))) *
        referenceUV_markedDensity A id id e (C (y,x)) u S H.2.val‖ₑ
      rw [hDens]
      conv_rhs => rw [enorm_mul, hWnorm]
      have hWrap : W (referenceUV_wrapReanchor (T L) anchor (keep (y,x))) = W (keep (y,x)) :=
        referencePlanar_scaledTorusSteinerWeight_wrap (T L) R κ anchor (keep (y,x))
      rw [hWrap]
      exact mul_comm _ _
    · rw [wickSpanningTrees_toList_length S H.1.property]
      dsimp only [B₀, a, kCon, R, T, D]
      ac_rfl
  have hRow : row = pinnedHistoryPushforward (referenceUV_coefficientProduct U) μ F keep := by
    simp only [row, nativePositionPlacedHistoryRow, nativePositionConnectedHistoryRow,
      wardAbsoluteShellGeometry, nativePositionShellGeometryT, one_mul, id_eq]
    rfl
  rw [hRow]
  exact ⟨(pinnedHistoryPushforward_spec _ μ F hF hFi keep hKeep).1,
    pinnedHistoryPushforward_weightedMass_le_of_section U μ F hF hFi keep hKeep
      _ hIn W hW B₀ hSection⟩

end TiltedIsing.Impl.RG.Weak51.WardMerger
