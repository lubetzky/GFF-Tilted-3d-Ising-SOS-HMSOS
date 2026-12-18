-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.PlanePrescribedLineMass
public import TiltedIsing.Impl.Reference.PlanePrescribedTrack
public import TiltedIsing.Impl.Reference.PositionPlanePlacementMass
import TiltedIsing.Impl.Reference.PlaneRatioResidualIntegral
import TiltedIsing.Impl.Reference.PositionPlaneLineMass
import TiltedIsing.Impl.Reference.PositionPlaneTrimMass
import TiltedIsing.Impl.Reference.LabelledHistoryMass
import all TiltedIsing.Impl.RG.CommonSignedTreeBoundsKernelSineWickRow
import all TiltedIsing.Impl.RG.ReferenceUVTorusShellTreeIntegral
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Tactic

/-! # Finite weighted mass of placed plane rows at a prescribed ratio -/

public section

namespace TiltedIsing.Impl.Reference.Packet7R1

open MeasureTheory
open TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Packet3 TiltedIsing.Impl.RG.Weak51
open TiltedIsing.Impl.Grassmann
open scoped ENNReal BigOperators

private theorem enorm_nativePositionPlaneHistoryDensity_atRatio_le
    {V : Type*} [Fintype V] [LinearOrder V]
    (D : AdaptedInfraredCutoffData) (g : ℂ) (j : ℕ) {z : ℂ}
    (hz : ‖z‖ ≤ 1/4) (hg : ‖nativeStepRatio D g j‖ ≤ 1/4)
    {q n : ℕ} (A : GaussianOccurrenceFamily V (q+q+n))
    (χ ψ : Fin q → Bool) (u v : Fin q → ℝ × ℝ) (d e : Fin q → List (Fin 2))
    (S : Finset (ForestPair V)) (H : ContractionHistory q S.toList.length) :
    let C := nativeSquarePlanarPlacementCovarianceAtRatio D z j χ ψ u v d e
    let r := ((2 : ℝ)^j)⁻¹
    let k := (∑ i, (d (contractionResidualBlack H i)).length) +
      (∑ i, (e (contractionResidualWhite H i)).length)
    ‖nativePositionHistoryDensity A C S H‖ₑ ≤
      ‖contractionCovarianceProduct C H‖ₑ *
        ENNReal.ofReal (5 * (((384/Real.pi^2)*r)^(q-S.toList.length) * (2*r)^k)) := by
  intro C r k
  let I := Set.Icc (fun _ : S => (0 : ℝ)) (fun _ => 1)
  let : IsFiniteMeasure (volume.restrict I) := ⟨by simp [I, Real.volume_Icc_pi]⟩
  let Cg := nativeSquarePlanarPlacementCovariance D g j χ ψ u v d e
  let G := ((384/Real.pi^2)*r)^(q-S.toList.length) * (2*r)^k
  have hres : ‖∫ t in I, (wickResidualMatrix S A.blackVertex A.whiteVertex C t H).det‖ ≤ 5 * G := by
    have hpoint (t : S → ℝ) :
        ‖(wickResidualMatrix S A.blackVertex A.whiteVertex C t H).det‖ ≤ 5 * G := by
      let a := (wickResidualMatrix S A.blackVertex A.whiteVertex C t H).det
      let b := (wickResidualMatrix S A.blackVertex A.whiteVertex Cg t H).det
      change ‖a‖ ≤ 5 * G
      have hab : ‖a-b‖ ≤ 8 * G * ‖z-nativeStepRatio D g j‖ :=
        norm_nativeSquarePlanarResidualDet_sub_le D j hz hg χ ψ u v d e S
          A.blackVertex A.whiteVertex t H
      have hb : ‖b‖ ≤ G := norm_nativePositionPlaneResidualDet_le D g j
        (hg.trans (by norm_num)) χ ψ u v d e S A.blackVertex A.whiteVertex t H
      have hzDiff : ‖z-nativeStepRatio D g j‖ ≤ 1/2 :=
        (norm_sub_le _ _).trans (by linarith)
      have hG : 0 ≤ G := by
        dsimp [G, r]
        positivity
      calc
        ‖a‖ = ‖(a-b)+b‖ := by rw [sub_add_cancel]
        _ ≤ ‖a-b‖ + ‖b‖ := norm_add_le _ _
        _ ≤ 8 * G * ‖z-nativeStepRatio D g j‖ + G := add_le_add hab hb
        _ ≤ 5 * G := by nlinarith [mul_le_mul_of_nonneg_left hzDiff (show 0 ≤ 8*G by positivity)]
    have h := norm_integral_le_of_norm_le_const (μ := volume.restrict I)
      (Filter.Eventually.of_forall hpoint)
    simpa [I, Real.volume_Icc_pi, Measure.real, G] using h
  have hsign : ‖A.wickSign‖ = 1 := by
    obtain ⟨ε, hε⟩ := A.wickSign_is_unit_sign
    rw [hε]
    exact firstTree_unitSign_norm ε
  unfold nativePositionHistoryDensity
  rw [← ofReal_norm, norm_mul, norm_mul, norm_mul, hsign, firstTree_unitSign_norm, one_mul, one_mul]
  rw [ENNReal.ofReal_mul (norm_nonneg _), ofReal_norm]
  exact mul_le_mul' le_rfl (ENNReal.ofReal_le_ofReal hres)

private theorem selectedPositionPlaneHistoryAtRatio_section_le
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b) :
    ∃ B κ₀ : ℝ, 0 < B ∧ 0 < κ₀ ∧
      ∀ (i : W.weights × DressedSourceParameter s.val b) (g : ℂ) (j : ℕ) (z : ℂ),
        let D := packet7C3SelectedChart P i
        let r := ((2 : ℝ)^j)⁻¹
        ‖nativeStepRatio D g j‖ ≤ 1/4 → ‖z‖ ≤ 1/4 → ∀ κ : ℝ, 0 ≤ κ → κ ≤ κ₀ →
        ∀ {V : Type} [Fintype V] [LinearOrder V] {q n : ℕ}
          (A : GaussianOccurrenceFamily V (q+q+n)) (S : Finset (ForestPair V))
          (H : ContractionHistory q S.toList.length)
          (χ ψ : Fin q → Bool) (d e : Fin q → List (Fin 2)),
          let I := Fin S.toList.length
          let Bk := jetKernelOneStepHistoryBlackEmbedding H
          let Wk := jetKernelOneStepHistoryWhiteEmbedding H
          let Wgt (x : ℝ × ℝ) := ENNReal.ofReal (referenceUV_steinerEdgeWeight κ (r • x) 0)
          let ks (h : I) := (d (Bk h)).length + (e (Wk h)).length
          let kr := (∑ h, (d (contractionResidualBlack H h)).length) +
            (∑ l, (e (contractionResidualWhite H l)).length)
          (∀ h, ks h ≤ 4) →
          ∀ (u v : (I → ℝ × ℝ) → Fin q → ℝ × ℝ)
            (_hx : ∀ x h, v x (Wk h) - u x (Bk h) = x h)
            (F : (I → ℝ × ℝ) → ℂ) (M : ℝ≥0∞),
          (∀ x, ‖F x‖ₑ ≤ M * ∏ h, Wgt (x h)) →
          (∫⁻ x, ‖F x * nativePositionHistoryDensity A
            (nativeSquarePlanarPlacementCovarianceAtRatio D z j χ ψ (u x) (v x) d e) S H‖ₑ
              ∂Measure.pi (fun _ : I => (volume : Measure (ℝ × ℝ)))) ≤
            (∏ h : I, ENNReal.ofReal (B*r^(ks h)/r)) *
              (M * ENNReal.ofReal (5 * (((384/Real.pi^2)*r)^(q-S.toList.length) * (2*r)^kr))) := by
  classical
  obtain ⟨B, κ₀, hB, hκ₀, hLine⟩ := selectedPositionPlaneLineAtRatio_weightedMass_le P
  refine ⟨B, κ₀, hB, hκ₀, ?_⟩
  intro i g j z D r hg hz κ hκ hcap V _ _ q n A S H χ ψ d e I Bk Wk Wgt ks kr hd u v hx F M hF
  let C (x : I → ℝ × ℝ) := nativeSquarePlanarPlacementCovarianceAtRatio D z j χ ψ (u x) (v x) d e
  let C₀ (x : ℝ × ℝ) :=
    nativeSquarePlanarPlacementCovarianceAtRatio D z j χ ψ (fun _ => 0) (fun _ => x) d e
  let line (h : I) (x : ℝ × ℝ) := Wgt x * ‖C₀ x (Bk h) (Wk h)‖ₑ
  let R := ENNReal.ofReal (5 * (((384/Real.pi^2)*r)^(q-S.toList.length) * (2*r)^kr))
  have hcoord (x : I → ℝ × ℝ) (h : I) :
      C x (Bk h) (Wk h) = C₀ (x h) (Bk h) (Wk h) := by
    simp only [C, C₀, nativeSquarePlanarPlacementCovarianceAtRatio, Matrix.of_apply, hx, sub_zero]
  have hMeas (h : I) : Measurable (line h) := by
    have hP : Measurable (fun x => C₀ x (Bk h) (Wk h)) := by
      have hCov := measurable_nativeSquarePlanarPlacementCovarianceAtRatio D j
        (hz.trans_lt (by norm_num)) χ ψ d e
      exact (measurable_pi_apply _).comp ((measurable_pi_apply _).comp
        (hCov.comp (measurable_const.prodMk (Measurable.of_eval fun _ => measurable_id))))
    have hw : Measurable Wgt := by unfold Wgt referenceUV_steinerEdgeWeight; fun_prop
    exact hw.mul hP.enorm
  have hbound (x : I → ℝ × ℝ) :
      ‖F x * nativePositionHistoryDensity A (C x) S H‖ₑ ≤
        (∏ h, line h (x h)) * (M * R) := by
    rw [enorm_mul]
    refine (mul_le_mul' (hF x) (enorm_nativePositionPlaneHistoryDensity_atRatio_le
      D g j hz hg A χ ψ (u x) (v x) d e S H)).trans_eq ?_
    change (M * ∏ h, Wgt (x h)) * (‖contractionCovarianceProduct (C x) H‖ₑ * R) = _
    rw [← ofReal_norm, jetKernelOneStep_history_covariance_prod, norm_prod,
      ENNReal.ofReal_prod_of_nonneg (fun _ _ => norm_nonneg _)]
    simp only [ofReal_norm, line, Finset.prod_mul_distrib]
    have hProdEq : (∏ h : I, ‖C x (Bk h) (Wk h)‖ₑ) =
        ∏ h : I, ‖C₀ (x h) (Bk h) (Wk h)‖ₑ :=
      Finset.prod_congr rfl fun h _ => congrArg enorm (hcoord x h)
    change (M * ∏ h, Wgt (x h)) * ((∏ h : I, ‖C x (Bk h) (Wk h)‖ₑ) * R) = _
    rw [hProdEq]
    ac_rfl
  let μ : Measure (ℝ × ℝ) := volume
  have hProd : Measurable (fun x : I → ℝ × ℝ => ∏ h, line h (x h)) :=
    Finset.measurable_prod _ fun h _ => (hMeas h).comp (measurable_pi_apply h)
  calc
    _ ≤ ∫⁻ x, (∏ h, line h (x h)) * (M * R) ∂Measure.pi (fun _ : I => μ) :=
      lintegral_mono hbound
    _ ≤ _ := by
      rw [lintegral_mul_const _ hProd, referencePlanar_lintegral_pi_prod μ line hMeas]
      exact mul_le_mul' (Finset.prod_le_prod fun h _ =>
        hLine i j z (hz.trans (by norm_num)) κ hκ hcap χ ψ d e (Bk h) (Wk h) (hd h)) le_rfl

private theorem coefficientProduct_integrable_of_section
    {n : ℕ} {X : Fin n → Type*} [∀ i, MeasurableSpace (X i)]
    {Y Z : Type*} [MeasurableSpace Y] [MeasurableSpace Z]
    (U : ∀ i, VectorMeasure (X i) ℂ) [∀ i, IsFiniteMeasure (U i).variation]
    (μ : Measure Y) [SigmaFinite μ]
    (density : (∀ i, X i) × Y → ℂ) (hDensity : Measurable density)
    (keep : (∀ i, X i) × Y → Z) (hKeep : Measurable keep)
    (W : Z → ℝ≥0∞) (hW : Measurable W) (hOne : ∀ z, 1 ≤ W z)
    (Weight : ∀ i, X i → ℝ≥0∞) (hWeight : ∀ i, Measurable (Weight i))
    (hWin : ∀ i, (∫⁻ y, Weight i y ∂(U i).variation) < ⊤)
    (C : ℝ≥0∞) (hC : C < ⊤)
    (hSection : ∀ y, (∫⁻ x, ‖density (y,x)‖ₑ * W (keep (y,x)) ∂μ) ≤ (∏ i, Weight i (y i)) * C) :
    Integrable density ((referenceUV_coefficientProduct U).variation.prod μ) := by
  classical
  let τ := referenceUV_coefficientProduct U
  letI : IsFiniteMeasure τ.variation := referenceUV_coefficientProduct_finite U
  refine ⟨hDensity.aestronglyMeasurable, hasFiniteIntegral_iff_enorm.mpr ?_⟩
  calc
    _ ≤ ∫⁻ p, ‖density p‖ₑ * W (keep p) ∂(τ.variation.prod μ) :=
      lintegral_mono fun p => le_mul_of_one_le_right' (hOne (keep p))
    _ ≤ ∫⁻ y, (∏ i, Weight i (y i)) * C ∂τ.variation := by
      have hm : Measurable (fun p : (∀ i, X i) × Y => ‖density p‖ₑ * W (keep p)) :=
        hDensity.enorm.mul (hW.comp hKeep)
      rw [lintegral_prod _ hm.aemeasurable]
      exact lintegral_mono hSection
    _ ≤ ∫⁻ y, (∏ i, Weight i (y i)) * C ∂Measure.pi (fun i => (U i).variation) :=
      lintegral_mono' (referenceUV_coefficientProduct_variation_le U) le_rfl
    _ < ⊤ := by
      have hm := Finset.measurable_prod (f := fun i (y : ∀ i, X i) => Weight i (y i))
        Finset.univ fun i _ => (hWeight i).comp (measurable_pi_apply i)
      rw [lintegral_mul_const _ hm, lintegral_pi_mul _ _ hWeight]
      exact ENNReal.mul_lt_top (ENNReal.prod_lt_top fun i _ => hWin i) hC

/-- Finite input Steiner mass gives an integrable signed placed density
and finite weighted variation of its pushforward on the prescribed shell.
The generated ratio supplies a reference for the residual determinant. -/
theorem selectedPositionPlanePlacedHistoryAtRatio_weightedCoefficient
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b) :
    ∃ κ₀ : ℝ, 0 < κ₀ ∧
    ∀ (i : W.weights × DressedSourceParameter s.val b) (g : ℂ) (j : ℕ) (z : ℂ),
      let D := packet7C3SelectedChart P i
      let R := ((2 : ℝ)^j)⁻¹
      ‖nativeStepRatio D g j‖ ≤ 1/4 → ‖z‖ ≤ 1/4 → ∀ κ : ℝ, 0 ≤ κ → κ ≤ κ₀ →
      ∀ {r q t m : ℕ} {f src : Fin (r+1) → ℕ}
        (A : GaussianOccurrenceFamily (Fin (r+1)) (q+q+t))
        (pick : Fin q ⊕ (Fin q ⊕ Fin t) ≃ Σ i, Fin (f i))
        (_hb : A.blackVertex = fun i => (pick (.inl i)).1)
        (_hw : A.whiteVertex = fun i => (pick (.inr (.inl i))).1)
        (H : JetKernelOneStepWickHistories A.blackVertex A.whiteVertex)
        (root : Fin (r+1)) (χ ψ : Fin q → Bool)
        (dirs : ∀ i, Fin (f i) → List (Fin 2)), (∀ i l, (dirs i l).length ≤ 2) →
        (∀ i, Nonempty (Fin (f i) ⊕ Fin (src i))) →
        ∀ (keepSource : Fin m → Σ i, Fin (src i)) (anchor : Fin t ⊕ Fin m)
          (U : ∀ i, VectorMeasure ((Fin (f i) ⊕ Fin (src i)) → ℝ × ℝ) ℂ)
          [∀ i, IsFiniteMeasure (U i).variation] (factor : ℂ),
          let Win (i : Fin (r+1)) := ∫⁻ y, referencePlanar_steinerWeight κ (R • y) ∂(U i).variation
          (∀ i, Win i < ⊤) →
          let d (h : Fin q) := dirs (pick (.inl h)).1 (pick (.inl h)).2
          let e (h : Fin q) := dirs (pick (.inr (.inl h))).1 (pick (.inr (.inl h))).2
          let n := H.1.val.toList.length
          let placed (p : (∀ i, (Fin (f i) ⊕ Fin (src i)) → ℝ × ℝ) × (Fin n → ℝ × ℝ)) :=
            nativePositionHistoryPlacement A pick H root p.1 p.2
          let density p := nativePositionHistoryDensity A
            (nativeSquarePlanarPlacementCovarianceAtRatio D z j χ ψ
              (fun i => placed p (pick (.inl i)).1 (.inl (pick (.inl i)).2))
              (fun i => placed p (pick (.inr (.inl i))).1 (.inl (pick (.inr (.inl i))).2))
              d e) H.1.val H.2.val
          let ν := nativePositionPlacedHistoryRow (nativePositionShellGeometryPAtRatio D j z)
            A pick H root χ ψ dirs keepSource anchor U factor
          Measurable density ∧
          Integrable (fun p => factor * density p)
            ((referenceUV_coefficientProduct U).variation.prod volume) ∧
          (∫⁻ z, referencePlanar_steinerWeight κ (R • z) ∂ν.variation) < ⊤ := by
  classical
  obtain ⟨B, κ₀, _, hκ₀, hBound⟩ := selectedPositionPlaneHistoryAtRatio_section_le P
  refine ⟨κ₀, hκ₀, ?_⟩
  intro i g j z D R hg hz κ hκ hcap r q t m f src A pick hb hw H root χ ψ dirs hdirs hSlots
    keepSource anchor U _ factor Win hWin d e n place densityRaw ν
  let : Nonempty (Fin t ⊕ Fin m) := ⟨anchor⟩
  let Y := ∀ i, (Fin (f i) ⊕ Fin (src i)) → ℝ × ℝ
  let X := Fin n → ℝ × ℝ
  let Ω := (Fin t ⊕ Fin m) → ℝ × ℝ
  let placed (p : Y × X) := nativePositionHistoryPlacement A pick H root p.1 p.2
  let pos (p : Y × X) (l : Σ i, Fin (f i)) := placed p l.1 (.inl l.2)
  let u (p : Y × X) (h : Fin q) := pos p (pick (.inl h))
  let v (p : Y × X) (h : Fin q) := pos p (pick (.inr (.inl h)))
  let out (p : Y × X) : Ω := Sum.elim (fun h => pos p (pick (.inr (.inr h))))
    (fun l => placed p (keepSource l).1 (.inr (keepSource l).2))
  let keep (p : Y × X) := referenceUV_reanchor anchor (out p)
  let μ := Measure.pi fun _ : Fin n => (volume : Measure (ℝ × ℝ))
  let τ := referenceUV_coefficientProduct U
  let density (p : Y × X) := factor * nativePositionHistoryDensity A
    (nativeSquarePlanarPlacementCovarianceAtRatio D z j χ ψ (u p) (v p) d e) H.1.val H.2.val
  let Wout (z : Ω) := referencePlanar_steinerWeight κ (R • z)
  let Weight (i : Fin (r+1)) (y : (Fin (f i) ⊕ Fin (src i)) → ℝ × ℝ) :=
    referencePlanar_steinerWeight κ (R • y)
  let ks (h : Fin n) := (d (jetKernelOneStepHistoryBlackEmbedding H.2.val h)).length +
    (e (jetKernelOneStepHistoryWhiteEmbedding H.2.val h)).length
  let kr := (∑ h, (d (contractionResidualBlack H.2.val h)).length) +
    (∑ h, (e (contractionResidualWhite H.2.val h)).length)
  let C := ‖factor‖ₑ * (∏ h : Fin n, ENNReal.ofReal (B*R^(ks h)/R)) *
    ENNReal.ofReal (5 * (((384/Real.pi^2)*R)^(q-n) * (2*R)^kr))
  have hPlaced : Measurable placed :=
    nativePositionHistoryPlacement_measurable A pick H root
  have hPos (l : Σ i, Fin (f i)) : Measurable (fun p : Y × X => pos p l) :=
    (measurable_pi_apply (.inl l.2 : Fin (f l.1) ⊕ Fin (src l.1))).comp ((measurable_pi_apply l.1).comp hPlaced)
  have hOut : Measurable out := by
    apply Measurable.of_eval
    intro l
    cases l with
    | inl l => exact hPos (pick (.inr (.inr l)))
    | inr l =>
      let a := keepSource l
      exact (measurable_pi_apply (.inr a.2 : Fin (f a.1) ⊕ Fin (src a.1))).comp
        ((measurable_pi_apply a.1).comp hPlaced)
  have hKeep : Measurable keep := (referenceUV_reanchor_measurable anchor).comp hOut
  have hu : Measurable u := Measurable.of_eval fun l => hPos (pick (.inl l))
  have hv : Measurable v := Measurable.of_eval fun l => hPos (pick (.inr (.inl l)))
  have hUV : Measurable (fun p : Y × X => (u p, v p)) := hu.prodMk hv
  let Cov (p : (Fin q → ℝ × ℝ) × (Fin q → ℝ × ℝ)) : Matrix (Fin q) (Fin q) ℂ :=
    nativeSquarePlanarPlacementCovarianceAtRatio D z j χ ψ p.1 p.2 d e
  have hCov₀ : Measurable Cov := measurable_nativeSquarePlanarPlacementCovarianceAtRatio D j
    (hz.trans_lt (by norm_num)) χ ψ d e
  have hCov : Measurable (Cov ∘ fun p : Y × X => (u p, v p)) := hCov₀.comp hUV
  have hBBF : Measurable (nativePositionHistoryDensity A · H.1.val H.2.val) :=
    (continuous_nativePositionHistoryDensity A H.1.val H.1.property H.2.val).measurable
  have hRaw : Measurable densityRaw := by
    change Measurable (fun p : Y × X => nativePositionHistoryDensity A
      (Cov (u p, v p)) H.1.val H.2.val)
    exact hBBF.comp hCov
  have hDensity : Measurable density := by
    change Measurable (fun p : Y × X => factor * densityRaw p)
    exact measurable_const.mul hRaw
  have hWout : Measurable Wout :=
    (referencePlanar_steinerWeight_measurable κ).comp (Measurable.of_eval fun l => (measurable_pi_apply l).const_smul R)
  have hWeight (i : Fin (r+1)) : Measurable (Weight i) := by
    let := hSlots i
    exact (referencePlanar_steinerWeight_measurable κ).comp (Measurable.of_eval fun l => (measurable_pi_apply l).const_smul R)
  have hR : 0 < R := by dsimp [R]; positivity
  have hSection (y : Y) :
      (∫⁻ x, ‖density (y,x)‖ₑ * Wout (keep (y,x)) ∂μ) ≤ (∏ i, Weight i (y i)) * C := by
    as_aux_lemma =>
      let F (x : X) : ℂ := ((Wout (keep (y,x))).toReal : ℂ) * factor
      have hF (x : X) : ‖F x‖ₑ = Wout (keep (y,x)) * ‖factor‖ₑ := by
        have hFinite : Wout (keep (y,x)) ≠ ⊤ := ENNReal.ofReal_ne_top
        rw [enorm_mul, ← ofReal_norm, Complex.norm_of_nonneg ENNReal.toReal_nonneg,
          ENNReal.ofReal_toReal hFinite]
      have hBoundF (x : X) : ‖F x‖ₑ ≤ ((∏ i, Weight i (y i)) * ‖factor‖ₑ) *
          ∏ h : Fin n, ENNReal.ofReal (referenceUV_steinerEdgeWeight κ (R • x h) 0) := by
        rw [hF]
        have he : R • keep (y,x) = referenceUV_reanchor anchor (R • out (y,x)) := by
          funext l
          exact smul_sub R _ _
        have hReanchor : Wout (keep (y,x)) ≤ referencePlanar_steinerWeight κ (R • out (y,x)) := by
          unfold Wout
          rw [he]
          exact nativePositionPlanarSteinerWeight_reanchor_le κ hκ anchor _
        have hg := (nativePositionPlanarPlacement_geometry A pick hb hw H root keepSource anchor R κ hR hκ hSlots y x).2
        exact (mul_le_mul' (hReanchor.trans hg) le_rfl).trans_eq (by ac_rfl)
      have hOrder (h : Fin n) : ks h ≤ 4 := Nat.add_le_add (hdirs _ _) (hdirs _ _)
      have hDisp (x : X) (h : Fin n) :
          v (y,x) (jetKernelOneStepHistoryWhiteEmbedding H.2.val h) -
            u (y,x) (jetKernelOneStepHistoryBlackEmbedding H.2.val h) = x h :=
        (nativePositionPlanarPlacement_geometry A pick hb hw H root keepSource anchor R κ hR hκ hSlots y x).1 h
      have h := hBound i g j z hg hz κ hκ hcap A H.1.val H.2.val χ ψ d e hOrder
        (fun x => u (y,x)) (fun x => v (y,x)) hDisp
        F ((∏ i, Weight i (y i)) * ‖factor‖ₑ) hBoundF
      refine (le_of_eq ?_).trans (h.trans_eq ?_)
      · apply lintegral_congr
        intro x
        simp only [density, enorm_mul, hF, D]
        exact (mul_comm _ _).trans (mul_assoc _ _ _).symm
      · unfold C
        ac_rfl
  have hC : C < ⊤ := by
    unfold C
    apply ENNReal.mul_lt_top
    · exact ENNReal.mul_lt_top (lt_top_iff_ne_top.mpr enorm_ne_top)
        (ENNReal.prod_lt_top fun _ _ => ENNReal.ofReal_lt_top)
    · exact ENNReal.ofReal_lt_top
  have hν : ν = pinnedHistoryPushforward τ μ density keep := by
    as_aux_lemma =>
      change pinnedHistoryPushforward τ μ (fun p => 1 * density p) keep = _
      simp only [one_mul]
  have hOne (z : Ω) : 1 ≤ Wout z := referencePlanar_steinerWeight_one_le κ hκ _
  have hInt : Integrable density (τ.variation.prod μ) :=
    coefficientProduct_integrable_of_section U μ density hDensity keep hKeep
      Wout hWout hOne Weight hWeight hWin C hC hSection
  have hResult : IsFiniteMeasure (pinnedHistoryPushforward τ μ density keep).variation ∧
      (∫⁻ z, Wout z ∂(pinnedHistoryPushforward τ μ density keep).variation) ≤
        (∏ i, Win i) * C :=
    pinnedHistoryPushforward_finiteMass_of_section
      (X := fun i => (Fin (f i) ⊕ Fin (src i)) → ℝ × ℝ) (Y := X) (Z := Ω) U μ
      density hDensity keep hKeep Wout hWout hOne Weight hWeight hWin C hC hSection
  rw [← hν] at hResult
  have hWeighted : (∫⁻ z, Wout z ∂ν.variation) < ⊤ :=
    hResult.2.trans_lt (ENNReal.mul_lt_top (ENNReal.prod_lt_top fun i _ => hWin i) hC)
  change Measurable densityRaw ∧ Integrable density (τ.variation.prod μ) ∧ _
  exact ⟨hRaw, hInt, hWeighted⟩

end TiltedIsing.Impl.Reference.Packet7R1
