-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.LatticeMixedSignedWord
public import TiltedIsing.Impl.Reference.LabelledRestoredHaar
public import TiltedIsing.Impl.Reference.LatticeMixedPlacement
public import TiltedIsing.Impl.Reference.PositionShellPlacement
import all TiltedIsing.Impl.Reference.LatticeMixedSignedWord
import TiltedIsing.Impl.RG.TorusFirstStepImageLineLiftEquiv
import Mathlib.Tactic

/-! # Signed weighted coefficients with retained sources -/

public section

open MeasureTheory Set
open scoped BigOperators ENNReal

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Packet3 TiltedIsing.Impl.RG.Weak51
open TiltedIsing.Impl.Grassmann GMT20Parameters TwoBlock

/-- The weighted coefficient measure of one restored history with retained sources
tests exactly the signed, area-normalized finite-period history. Both
its Wick density and its output map use the central representatives of
the same selected lines (the proof of Theorem 5.17 [`thm:conditional-renormalized-trees`]). The same output map controls
a signed difference of two incoming tuples. -/
theorem selectedPositionTorusHistory_weightedCoefficient
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b) :
    ∃ B κ₀ : ℝ, 0 < B ∧ 0 < κ₀ ∧
      ∀ (i : W.weights × DressedSourceParameter s.val b) (g : ℂ) (j : ℕ),
      let D := packet7C3SelectedChart P i
      let c := packet7InitialRadius D
      let d := c/2
      let R := ((2 : ℝ)^j)⁻¹
      ‖nativeStepRatio D g j‖ ≤ 1/2 →
      ∀ {L : ℝ}, 0 < L →
      ∀ [Fact (0 < d*L)] [Fact (0 < R * (d*L))] (κ : ℝ), 0 ≤ κ → κ ≤ κ₀ →
      ∀ {r q t m s : ℕ} {f src : Fin (r+1) → ℕ}
      (A : GaussianOccurrenceFamily (Fin (r+1)) (q+q+t))
      (e : Fin t → GeneratorSpace m) (u : Finset (Fin (2*m)))
      (pick : Fin q ⊕ (Fin q ⊕ Fin t) ≃ Σ i, Fin (f i))
      (χ ψ : Fin q → Bool) (keepSource : Fin s → Σ i, Fin (src i)) (anchor : Fin t ⊕ Fin s)
      (dirs : ∀ i, Fin (f i) → List (Fin 2)) (_hdirs : ∀ i l, (dirs i l).length ≤ 2)
      (hb : A.blackVertex = fun i => (pick (.inl i)).1)
      (hw : A.whiteVertex = fun i => (pick (.inr (.inl i))).1)
      (H : JetKernelOneStepWickHistories A.blackVertex A.whiteVertex)
      (_hEven : ∀ i, Even (f i)) (_ht : Even t)
      (root : Fin (r+1)),
      let T := d*L
      let S := H.1.val
      let kCon := (∑ h : Fin q, (dirs (pick (.inl h)).1 (pick (.inl h)).2).length) +
        (∑ h : Fin q, (dirs (pick (.inr (.inl h))).1 (pick (.inr (.inl h))).2).length)
      let Ω := (Fin t ⊕ Fin s) → ℝ × ℝ
      let W (x : Ω) := referenceUV_torusSteinerWeight (R*T) κ (fun l => R • x l)
      let M (i : Fin (r+1)) (U : VectorMeasure ((Fin (f i) ⊕ Fin (src i)) → ℝ × ℝ) ℂ) :=
        ∫⁻ y, referenceUV_torusSteinerWeight (R*T) κ (fun l => R • y l) ∂U.variation
      let word := nativeMixedLabelledRestoredWordTest D g j L A e u S H.2.val pick χ ψ dirs keepSource anchor
      let B₀ := ‖(monomialBasis m).coord u (ExteriorAlgebra.ιMulti ℂ t e)‖ₑ *
        (ENNReal.ofReal (B/R)^r * ENNReal.ofReal (((384/Real.pi^2)*R)^(q-r)) *
          ENNReal.ofReal ((2*R)^kCon))
      let Inputs := ∀ i, VectorMeasure ((Fin (f i) ⊕ Fin (src i)) → ℝ × ℝ) ℂ
      ∃ coeff : Inputs → VectorMeasure Ω ℂ,
        (∀ U, coeff U =
          nativePositionPlacedHistoryRow (nativePositionShellGeometryT D g j L)
            A pick H root χ ψ dirs keepSource anchor U
            ((monomialBasis m).coord u (ExteriorAlgebra.ιMulti ℂ t e))) ∧
        (∀ (U : Inputs) [∀ i, IsFiniteMeasure (U i).variation],
          let ν := coeff U
          let τ := referenceUV_coefficientProduct (fun i => referenceUV_restoreCoefficient T (U i))
          IsFiniteMeasure ν.variation ∧
          (∫⁻ o, W o ∂ν.variation) ≤ (∏ i, M i (U i)) * B₀ ∧
          ∀ (F : Ω → ℂ), Measurable F → ∀ K : ℝ, (∀ y, ‖F y‖ ≤ K) →
            (∫ᵛ o, F o ∂[ContinuousLinearMap.mul ℝ ℂ; ν]) =
              ((T : ℂ)^2)⁻¹ * ∫ᵛ y, word F y ∂[ContinuousLinearMap.mul ℝ ℂ; τ]) ∧
        ∀ (U V : Inputs) [∀ i, IsFiniteMeasure (U i).variation]
          [∀ i, IsFiniteMeasure (V i).variation],
          (∫⁻ o, W o ∂(coeff U - coeff V).variation) ≤
            (∑ i, ∏ k, M k (if k = i then U k - V k else if k < i then U k else V k)) * B₀ := by
  classical
  obtain ⟨B, κ₀, hB, hκ₀, hWeighted⟩ := selectedLabelledPlacement_chartSection_retainedSources_le P
  refine ⟨B, κ₀, hB, hκ₀, ?_⟩
  intro i g j D c d R hz L hL _ _ κ hκ hk r q t m s f src A e u pick χ ψ keepSource anchor dirs hdirs hb hw H
    hEven ht root T S kCon Ω W M word B₀ Inputs
  let I := {i : Fin (r+1) // i ≠ root}
  let k := jetKernelOneStepParentLineIndex S H.1.property root
  let Y := ∀ i, (Fin (f i) ⊕ Fin (src i)) → ℝ × ℝ
  let X := Fin S.toList.length → ℝ × ℝ
  let mC := Measure.pi (fun _ : Fin S.toList.length =>
    (volume : Measure (ℝ × ℝ)).restrict (Metric.closedBall 0 (T/2)))
  let shifted (p₀ : Y × X) := nativePositionHistoryPlacement A pick H root p₀.1 p₀.2
  let out (y : Y) : Ω :=
    let pos k := y (pick k).1 (.inl (pick k).2)
    Sum.elim (pos ∘ Sum.inr ∘ Sum.inr) (fun l => y (keepSource l).1 (.inr (keepSource l).2))
  let keep (p₀ : Y × X) := referenceUV_wrapReanchor T anchor (out (shifted p₀))
  let G (p₀ : Y × X) := word (fun _ => 1) (shifted p₀)
  let coeff (U : Inputs) := pinnedHistoryPushforward (referenceUV_coefficientProduct U) mC G keep
  have hY (a : Fin (r+1)) (l : Fin (f a) ⊕ Fin (src a)) : Measurable (fun x : Y => x a l) := by
    have h : Measurable (fun x : Y => x a) := measurable_pi_apply a
    exact (measurable_pi_apply l).comp h
  have hShift : Measurable shifted := nativePositionHistoryPlacement_measurable A pick H root
  have hout : Measurable out := by
    apply Measurable.of_eval
    intro l
    cases l with
    | inl l => exact hY (pick (.inr (.inr l))).1 (.inl (pick (.inr (.inr l))).2)
    | inr l => exact hY (keepSource l).1 (.inr (keepSource l).2)
  have hkeep : Measurable keep :=
    (referenceUV_wrapReanchor_measurable T anchor).comp (hout.comp hShift)
  obtain ⟨hWord, C₀, hC₀⟩ := mixedRestoredWordTest_measurable_bounded
    D g j L hL A e u S H.1.property H.2.val pick χ ψ dirs keepSource anchor
    (fun _ => 1) measurable_const 1 (fun _ => norm_one.le)
  have hG : Measurable G := hWord.comp hShift
  haveI : ∀ _ : Fin S.toList.length, IsFiniteMeasure
      ((volume : Measure (ℝ × ℝ)).restrict (Metric.closedBall 0 (T/2))) :=
    fun _ => isFiniteMeasure_restrict.mpr (isCompact_closedBall _ _).measure_ne_top
  have hlen : H.1.val.toList.length = r := wickSpanningTrees_toList_length S H.1.property
  have hFactor (F : Ω → ℂ) (v : Y × X) :
      F (keep v) * G v = word F (shifted v) := by
    dsimp only [keep, G, word, nativeMixedLabelledRestoredWordTest, out, T, d, c]
    simp only [mul_one]
    ac_rfl
  let : Nonempty (Fin t ⊕ Fin s) := ⟨anchor⟩
  have hW : Measurable W := (referenceUV_torusSteinerWeight_measurable (R*T) κ).comp
    (Measurable.of_eval fun l => (measurable_pi_apply l).const_smul R)
  have hWfinite (y : Ω) : W y ≠ ⊤ := ENNReal.ofReal_ne_top
  have hsign (v : Y × X) :
      ‖referenceUV_liftSign (referenceUV_wrapImages T anchor (out (shifted v)))‖ₑ = 1 :=
    referenceUV_liftSign_enorm _
  have hTest (v : Y × X) :
      ‖G v‖ₑ * W (keep v) =
      ‖((W (keep v)).toReal : ℂ) * referenceUV_markedDensity A id id e
        (nativeOrdinaryLabelledPlacementCovariance D g j L χ ψ
          (fun h => shifted v (pick (.inl h)).1 (.inl (pick (.inl h)).2))
          (fun h => shifted v (pick (.inr (.inl h))).1 (.inl (pick (.inr (.inl h))).2))
          (fun h => dirs (pick (.inl h)).1 (pick (.inl h)).2)
          (fun h => dirs (pick (.inr (.inl h))).1 (pick (.inr (.inl h))).2)) u S H.2.val‖ₑ := by
    have hW₀ : ‖((W (keep v)).toReal : ℂ)‖ₑ = W (keep v) := by
      rw [← ofReal_norm, Complex.norm_of_nonneg ENNReal.toReal_nonneg,
        ENNReal.ofReal_toReal (hWfinite (keep v))]
    simp only [G, word, nativeMixedLabelledRestoredWordTest, enorm_mul, mul_one,
      hW₀]
    change (‖referenceUV_liftSign (referenceUV_wrapImages T anchor (out (shifted v)))‖ₑ * _) *
      W (keep v) = _
    rw [hsign, one_mul, mul_comm]
    rfl
  have hInWeight (a : Fin (r+1)) :
      Measurable (fun y : (Fin (f a) ⊕ Fin (src a)) → ℝ × ℝ =>
        referenceUV_torusSteinerWeight (R*T) κ (fun l => R • y l)) := by
    cases isEmpty_or_nonempty (Fin (f a) ⊕ Fin (src a))
    · have heq (y : (Fin (f a) ⊕ Fin (src a)) → ℝ × ℝ) : y = 0 := Subsingleton.elim _ _
      simp_rw [heq, measurable_const]
    · exact (referenceUV_torusSteinerWeight_measurable (R*T) κ).comp
        (Measurable.of_eval fun l => (measurable_pi_apply l).const_smul R)
  have hSection (y : Y) :
      (∫⁻ x, ‖G (y,x)‖ₑ * W (keep (y,x)) ∂mC) ≤
        (∏ i, referenceUV_torusSteinerWeight (R*T) κ (fun l => R • y i l)) * B₀ := by
    simp_rw [hTest]
    let F₀ (z : Ω) : ℂ := ((W z).toReal : ℂ)
    have hF₀ (z : Ω) : ‖F₀ z‖ₑ ≤ ENNReal.ofReal 1 * W z := by
      rw [← ofReal_norm, Complex.norm_of_nonneg ENNReal.toReal_nonneg,
        ENNReal.ofReal_toReal (hWfinite z), ENNReal.ofReal_one, one_mul]
    have h := hWeighted i g j hz hL κ hκ hk A e u pick hb hw H root y keepSource anchor χ ψ dirs hdirs
      F₀ 1 zero_le_one hF₀
    dsimp only at h
    simp only [ENNReal.ofReal_one, one_mul] at h
    refine (le_of_eq ?_).trans (h.trans_eq ?_)
    · apply lintegral_congr
      intro x
      rfl
    · rw [hlen]
      dsimp only [B₀, kCon, R, T, d, c, D]
      ac_rfl
  let row (U : Inputs) := nativePositionPlacedHistoryRow
    (nativePositionShellGeometryT D g j L) A pick H root χ ψ dirs keepSource anchor U
    ((monomialBasis m).coord u (ExteriorAlgebra.ιMulti ℂ t e))
  have hRow : row = coeff := by
    have hDensity (v : Y × X) :=
      referenceUV_markedDensity_eq_nativePositionHistoryDensity A
        (nativeOrdinaryLabelledPlacementCovariance D g j L χ ψ
          (fun i => shifted v (pick (.inl i)).1 (.inl (pick (.inl i)).2))
          (fun i => shifted v (pick (.inr (.inl i))).1 (.inl (pick (.inr (.inl i))).2))
          (fun i => dirs (pick (.inl i)).1 (pick (.inl i)).2)
          (fun i => dirs (pick (.inr (.inl i))).1 (pick (.inr (.inl i))).2)) e u S H.2.val
    funext U
    dsimp only [row, nativePositionPlacedHistoryRow, nativePositionConnectedHistoryRow, coeff]
    congr 1
    funext v
    dsimp only [G, word, nativeMixedLabelledRestoredWordTest, nativePositionShellGeometryT,
      out, Function.comp_apply]
    rw [mul_one]
    apply congrArg (fun z : ℂ => referenceUV_liftSign (referenceUV_wrapImages T anchor (out (shifted v))) * z)
    exact (mul_comm _ _).trans (hDensity v).symm
  refine ⟨row, fun _ => rfl, ?_⟩
  rw [hRow]
  constructor
  · intro U _ ν τ
    let μ := referenceUV_coefficientProduct U
    have : IsFiniteMeasure μ.variation := referenceUV_coefficientProduct_finite U
    have hGi : Integrable G (μ.variation.prod mC) :=
      Integrable.of_bound hG.aestronglyMeasurable C₀ (Filter.Eventually.of_forall fun v => hC₀ (shifted v))
    have hSpec := pinnedHistoryPushforward_spec μ mC G hG hGi keep hkeep
    refine ⟨hSpec.1, pinnedHistoryPushforward_weightedMass_le_of_section U mC G hG hGi keep
      hkeep _ hInWeight W hW B₀ hSection, ?_⟩
    intro F hF K hK
    rw [hSpec.2.2 F hF K hK]
    have hPin := nativeMixedLabelledRestoredWordTest_pair_eq_pinned hEven ht D g j L hL A e u
      S H.1.property H.2.val pick χ ψ dirs keepSource anchor F hF K hK root U
    rw [hPin]
    let L₀ : ℂ := (T : ℂ)^2
    let it := ContinuousLinearMap.mul ℝ ℂ
    let torus := ReferenceUVSquareTorus T
    let ZT (z : I → torus) (a : Fin (r+1)) :=
      referenceUV_squareCellLift T (if ha : a ≠ root then z ⟨a,ha⟩ else 0)
    let volT := Measure.pi (fun _ : I => (volume : Measure torus))
    let Fint (y : Y) := ∫ z, word F (fun a l => y a l + ZT z a) ∂volT
    have hcentral (y : Y) : Fint y = ∫ z, word F (shifted (y,z)) ∂mC := by
      rw [show Fint y = _ from nativeMixedLabelledRestoredWordTest_pinned_eq_central
        hEven ht D g j L hL A e u pick χ ψ dirs keepSource anchor H F hF K hK root y]
      exact integral_central_reindex_neg k T _
    have hcoeff : μ.Integrable Fint := by
      have hWord := (mixedRestoredWordTest_measurable_bounded D g j L hL A e u S
        H.1.property H.2.val pick χ ψ dirs keepSource anchor F hF K hK)
      obtain ⟨C₁, hC₁⟩ := hWord.2
      have hZT (a : Fin (r+1)) : Measurable (fun z => ZT z a) := by
        unfold ZT
        split_ifs with ha
        · exact (referenceUV_squareCellLift_measurable T).comp (measurable_pi_apply _)
        · exact measurable_const
      have hFs : Measurable (fun p : Y × (I → torus) => word F (fun a l => p.1 a l + ZT p.2 a)) :=
        hWord.1.comp (Measurable.of_eval fun a => Measurable.of_eval fun l =>
          ((hY a l).comp measurable_fst).add ((hZT a).comp measurable_snd))
      have hBound : ∀ y, ‖Fint y‖ ≤ C₁ * (volT univ).toReal := by
        intro y
        exact norm_integral_le_of_norm_le_const (ae_of_all _ fun _ => hC₁ _)
      exact Integrable.of_bound hFs.stronglyMeasurable.integral_prod_right.aestronglyMeasurable
        _ (ae_of_all _ hBound)
    have hL₀ : L₀ ≠ 0 :=
      pow_ne_zero _ (Complex.ofReal_ne_zero.mpr (mul_pos (half_pos (packet7Radius_pos D)) hL).ne')
    have heq (y : Y) : (∫ z, F (keep (y,z)) * G (y,z) ∂mC) = Fint y := by
      simp_rw [hFactor]
      exact (hcentral y).symm
    simp_rw [heq, integral_const_mul]
    change _ = L₀⁻¹ * ∫ᵛ y, L₀ * Fint y ∂[it; μ]
    rw [referenceUV_pair_const_mul μ Fint hcoeff L₀, ← mul_assoc, inv_mul_cancel₀ hL₀, one_mul]
  · intro U V _ _
    exact pinnedHistoryPushforward_weightedDifference_le_of_section U V mC G hG
      (fun _ => C₀) (integrable_const _) (fun v => hC₀ (shifted v)) keep hkeep
      _ hInWeight W hW B₀ hSection

/-- The signed torus history pairing and its variation estimates,
with the same existential interface used by the lattice adapters. -/
theorem selectedMixedLabelledHistory_weightedCoefficient
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b) :
    ∃ B κ₀ : ℝ, 0 < B ∧ 0 < κ₀ ∧
      ∀ (i : W.weights × DressedSourceParameter s.val b) (g : ℂ) (j : ℕ),
      let D := packet7C3SelectedChart P i
      let c := packet7InitialRadius D
      let d := c/2
      let R := ((2 : ℝ)^j)⁻¹
      ‖nativeStepRatio D g j‖ ≤ 1/2 →
      ∀ {L : ℝ}, 0 < L →
      ∀ [Fact (0 < d*L)] [Fact (0 < R * (d*L))] (κ : ℝ), 0 ≤ κ → κ ≤ κ₀ →
      ∀ {r q t m s : ℕ} {f src : Fin (r+1) → ℕ}
      (A : GaussianOccurrenceFamily (Fin (r+1)) (q+q+t))
      (e : Fin t → GeneratorSpace m) (u : Finset (Fin (2*m)))
      (pick : Fin q ⊕ (Fin q ⊕ Fin t) ≃ Σ i, Fin (f i))
      (χ ψ : Fin q → Bool) (keepSource : Fin s → Σ i, Fin (src i)) (anchor : Fin t ⊕ Fin s)
      (dirs : ∀ i, Fin (f i) → List (Fin 2)) (_hdirs : ∀ i l, (dirs i l).length ≤ 2)
      (hb : A.blackVertex = fun i => (pick (.inl i)).1)
      (hw : A.whiteVertex = fun i => (pick (.inr (.inl i))).1)
      (H : JetKernelOneStepWickHistories A.blackVertex A.whiteVertex)
      (_hEven : ∀ i, Even (f i)) (_ht : Even t)
      (root : Fin (r+1)),
      let T := d*L
      let S := H.1.val
      let kCon := (∑ h : Fin q, (dirs (pick (.inl h)).1 (pick (.inl h)).2).length) +
        (∑ h : Fin q, (dirs (pick (.inr (.inl h))).1 (pick (.inr (.inl h))).2).length)
      let Ω := (Fin t ⊕ Fin s) → ℝ × ℝ
      let W (x : Ω) := referenceUV_torusSteinerWeight (R*T) κ (fun l => R • x l)
      let M (i : Fin (r+1)) (U : VectorMeasure ((Fin (f i) ⊕ Fin (src i)) → ℝ × ℝ) ℂ) :=
        ∫⁻ y, referenceUV_torusSteinerWeight (R*T) κ (fun l => R • y l) ∂U.variation
      let word := nativeMixedLabelledRestoredWordTest D g j L A e u S H.2.val pick χ ψ dirs keepSource anchor
      let B₀ := ‖(monomialBasis m).coord u (ExteriorAlgebra.ιMulti ℂ t e)‖ₑ *
        (ENNReal.ofReal (B/R)^r * ENNReal.ofReal (((384/Real.pi^2)*R)^(q-r)) *
          ENNReal.ofReal ((2*R)^kCon))
      let Inputs := ∀ i, VectorMeasure ((Fin (f i) ⊕ Fin (src i)) → ℝ × ℝ) ℂ
      ∃ coeff : Inputs → VectorMeasure Ω ℂ,
        (∀ (U : Inputs) [∀ i, IsFiniteMeasure (U i).variation],
          let ν := coeff U
          let τ := referenceUV_coefficientProduct (fun i => referenceUV_restoreCoefficient T (U i))
          IsFiniteMeasure ν.variation ∧
          (∫⁻ o, W o ∂ν.variation) ≤ (∏ i, M i (U i)) * B₀ ∧
          ∀ (F : Ω → ℂ), Measurable F → ∀ K : ℝ, (∀ y, ‖F y‖ ≤ K) →
            (∫ᵛ o, F o ∂[ContinuousLinearMap.mul ℝ ℂ; ν]) =
              ((T : ℂ)^2)⁻¹ * ∫ᵛ y, word F y ∂[ContinuousLinearMap.mul ℝ ℂ; τ]) ∧
        ∀ (U V : Inputs) [∀ i, IsFiniteMeasure (U i).variation]
          [∀ i, IsFiniteMeasure (V i).variation],
          (∫⁻ o, W o ∂(coeff U - coeff V).variation) ≤
            (∑ i, ∏ k, M k (if k = i then U k - V k else if k < i then U k else V k)) * B₀ := by
  obtain ⟨B, κ₀, hB, hκ₀, H⟩ := selectedPositionTorusHistory_weightedCoefficient P
  refine ⟨B, κ₀, hB, hκ₀, ?_⟩
  intro i g j D c d R hz L hL _ _ κ hκ hk r q t m s f src A e u pick χ ψ keepSource anchor dirs hdirs hb hw Hrow
    hEven ht root
  obtain ⟨coeff, _, hCoeff⟩ :=
    H i g j hz hL κ hκ hk A e u pick χ ψ keepSource anchor dirs hdirs hb hw Hrow hEven ht root
  exact ⟨coeff, hCoeff⟩

end TiltedIsing.Impl.Reference.Packet7R1
