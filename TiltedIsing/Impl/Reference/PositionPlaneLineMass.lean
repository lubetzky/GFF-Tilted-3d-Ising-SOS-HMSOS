-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.PositionShellRows
public import TiltedIsing.Impl.Reference.SelectedOrdinaryLabelledSpanningMass
import TiltedIsing.Impl.Reference.SelectedOrdinaryLabelledHistoryMass
import TiltedIsing.Impl.RG.ReferencePlanarNoncentralTreeMass
import all TiltedIsing.Impl.Reference.FreeRun
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.Tactic

/-! # Weighted line mass in the plane position shell -/

public section
open Filter MeasureTheory
open scoped ENNReal Topology BigOperators

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Packet3 TiltedIsing.Impl.RG.Weak51
open TiltedIsing.Impl.Grassmann

/-- The same selected derivative line budget applies on the full plane.
The central square grows to exhaust the plane while every fixed
displacement has the differentiated native covariance limit. -/
theorem selectedPositionPlaneLine_weightedMass_le
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b) :
    ∃ B κ₀ : ℝ, 0 < B ∧ 0 < κ₀ ∧
      ∀ (i : W.weights × DressedSourceParameter s.val b) (g : ℂ) (j : ℕ),
        let D := packet7C3SelectedChart P i
        let r := ((2 : ℝ)^j)⁻¹
        ‖nativeStepRatio D g j‖ ≤ 1/2 → ∀ κ : ℝ, 0 ≤ κ → κ ≤ κ₀ →
        ∀ {q : ℕ} (χ ψ : Fin q → Bool) (d e : Fin q → List (Fin 2))
          (h k : Fin q), (d h).length + (e k).length ≤ 4 →
          (∫⁻ x : ℝ × ℝ, ENNReal.ofReal (referenceUV_steinerEdgeWeight κ (r • x) 0) *
            ‖nativeSquarePlanarPlacementCovariance D g j χ ψ (fun _ => 0) (fun _ => x) d e h k‖ₑ) ≤
              ENNReal.ofReal (B * r^((d h).length + (e k).length) / r) := by
  obtain ⟨B, κ₀, hB, hκ₀, hLine⟩ := selectedOrdinaryLabelledPlacement_centralMass_le P
  refine ⟨B, κ₀, hB, hκ₀, ?_⟩
  intro i g j D r hz κ hκ hcap q χ ψ d e h k hd
  let a := packet7InitialRadius D / 2
  let L (n : ℕ) : ℝ := (n : ℝ) + 1
  have hL (n : ℕ) : 0 < L n := by dsimp [L]; positivity
  have hAt : Tendsto L atTop atTop :=
    tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop
  have ha : 0 < a := half_pos (packet7Radius_pos D)
  have hSide : Tendsto (fun n => a * L n / 2) atTop atTop := by
    convert (tendsto_const_mul_atTop_of_pos (half_pos ha)).2 hAt using 1
    ext n
    ring
  let box (n : ℕ) := Metric.closedBall (0 : ℝ × ℝ) (a * L n / 2)
  let weight (x : ℝ × ℝ) := ENNReal.ofReal (referenceUV_steinerEdgeWeight κ (r • x) 0)
  let rowT (n : ℕ) (x : ℝ × ℝ) :=
    weight x * ‖nativeOrdinaryLabelledPlacementCovariance D g j (L n) χ ψ
      (fun _ => 0) (fun _ => x) d e h k‖ₑ
  let rowP (x : ℝ × ℝ) :=
    weight x * ‖nativeSquarePlanarPlacementCovariance D g j χ ψ (fun _ => 0) (fun _ => x) d e h k‖ₑ
  have hMeas (n : ℕ) : Measurable (rowT n) := by
    have hv : Continuous (fun x : ℝ × ℝ => (fun _ : Fin q => (0 : ℝ × ℝ), fun _ : Fin q => x)) :=
      continuous_const.prodMk (continuous_pi fun _ => continuous_id)
    have hc := continuous_nativeOrdinaryLabelledPlacementCovariance D g j (hL n) χ ψ d e h k
    have hw : Measurable weight := by
      unfold weight referenceUV_steinerEdgeWeight
      fun_prop
    exact hw.mul (hc.comp hv).enorm.measurable
  have hLim (x : ℝ × ℝ) : Tendsto (fun n => (box n).indicator (rowT n) x) atTop (𝓝 (rowP x)) := by
    have hM := (tendsto_nativeSquarePlacementCovariance D g j hz χ ψ
      (fun _ => 0) (fun _ => x) d e).comp hAt
    have hEntry := (continuous_apply k).tendsto _ |>.comp
      ((continuous_apply h).tendsto _ |>.comp hM)
    have hRow : Tendsto (fun n => rowT n x) atTop (𝓝 (rowP x)) :=
      ENNReal.Tendsto.const_mul ((continuous_enorm.tendsto _).comp hEntry) (Or.inr ENNReal.ofReal_ne_top)
    refine hRow.congr' ?_
    filter_upwards [hSide.eventually_ge_atTop (dist x 0)] with n hn
    exact (Set.indicator_of_mem (Metric.mem_closedBall.mpr hn) _).symm
  change (∫⁻ x, rowP x) ≤ _
  calc
    _ = ∫⁻ x, liminf (fun n => (box n).indicator (rowT n) x) atTop :=
      lintegral_congr fun x => (hLim x).liminf_eq.symm
    _ ≤ liminf (fun n => ∫⁻ x, (box n).indicator (rowT n) x) atTop :=
      lintegral_liminf_le fun n => (hMeas n).indicator Metric.isClosed_closedBall.measurableSet
    _ ≤ _ := by
      apply liminf_le_of_frequently_le'
      exact (Eventually.of_forall fun n => by
        rw [lintegral_indicator Metric.isClosed_closedBall.measurableSet]
        exact hLine i g j hz (hL n) κ hκ hcap χ ψ d e h k hd
          (fun _ _ => 0) (fun x _ => x) sub_zero).frequently

/-- The complete interpolated minor keeps the torus Gram bound under the
fixed-placement plane limit, with the derivative factors on the unused slots. -/
theorem norm_nativePositionPlaneResidualDet_le
    {V : Type*} [Fintype V] [LinearOrder V]
    (D : AdaptedInfraredCutoffData) (g : ℂ) (j : ℕ) (hz : ‖nativeStepRatio D g j‖ ≤ 1/2)
    {q : ℕ} (χ ψ : Fin q → Bool) (u v : Fin q → ℝ × ℝ) (d e : Fin q → List (Fin 2))
    (S : Finset (ForestPair V)) (b w : Fin q → V) (t : S → ℝ)
    (H : ContractionHistory q S.toList.length) :
    let C := nativeSquarePlanarPlacementCovariance D g j χ ψ u v d e
    let r := ((2 : ℝ)^j)⁻¹
    let k := (∑ i, (d (contractionResidualBlack H i)).length) +
      (∑ i, (e (contractionResidualWhite H i)).length)
    ‖(wickResidualMatrix S b w C t H).det‖ ≤
      ((384/Real.pi^2)*r)^(q-S.toList.length) * (2*r)^k := by
  intro C r k
  let det (M : Matrix (Fin q) (Fin q) ℂ) := (wickResidualMatrix S b w M t H).det
  have hDet : Continuous det := by
    apply Continuous.matrix_det
    apply continuous_matrix
    intro i j
    unfold wickResidualMatrix
    apply continuous_const.mul
    exact (continuous_apply _).comp (continuous_apply _)
  have hLim := ((hDet.norm.tendsto C).comp (tendsto_nativeSquarePlacementCovariance D g j hz χ ψ u v d e))
  apply le_of_tendsto hLim
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with L hL
  exact norm_nativeOrdinaryLabelled_residualDet_le D g j hL hz χ ψ u v d e S b w t H

/-- The plane history density uses the full signed interpolation integral.
Taking its norm pays the tree lines and the residual Gram factor. -/
theorem enorm_nativePositionPlaneHistoryDensity_le
    {V : Type*} [Fintype V] [LinearOrder V]
    (D : AdaptedInfraredCutoffData) (g : ℂ) (j : ℕ) (hz : ‖nativeStepRatio D g j‖ ≤ 1/2)
    {q n : ℕ} (A : GaussianOccurrenceFamily V (q+q+n))
    (χ ψ : Fin q → Bool) (u v : Fin q → ℝ × ℝ) (d e : Fin q → List (Fin 2))
    (S : Finset (ForestPair V)) (H : ContractionHistory q S.toList.length) :
    let C := nativeSquarePlanarPlacementCovariance D g j χ ψ u v d e
    let r := ((2 : ℝ)^j)⁻¹
    let k := (∑ i, (d (contractionResidualBlack H i)).length) +
      (∑ i, (e (contractionResidualWhite H i)).length)
    ‖nativePositionHistoryDensity A C S H‖ₑ ≤
      ‖contractionCovarianceProduct C H‖ₑ *
        ENNReal.ofReal (((384/Real.pi^2)*r)^(q-S.toList.length) * (2*r)^k) := by
  intro C r k
  let I := Set.Icc (fun _ : S => (0 : ℝ)) (fun _ => 1)
  let : IsFiniteMeasure (volume.restrict I) := ⟨by simp [I, Real.volume_Icc_pi]⟩
  have hres : ‖∫ t in I, (wickResidualMatrix S A.blackVertex A.whiteVertex C t H).det‖ ≤
      ((384/Real.pi^2)*r)^(q-S.toList.length) * (2*r)^k := by
    have h := norm_integral_le_of_norm_le_const (μ := volume.restrict I)
      (Eventually.of_forall fun t =>
        norm_nativePositionPlaneResidualDet_le D g j hz χ ψ u v d e S
          A.blackVertex A.whiteVertex t H)
    simpa [C, r, k, I, Real.volume_Icc_pi, Measure.real] using h
  have hsign : ‖A.wickSign‖ = 1 := by
    obtain ⟨ε, hε⟩ := A.wickSign_is_unit_sign
    rw [hε]
    exact firstTree_unitSign_norm ε
  unfold nativePositionHistoryDensity
  rw [← ofReal_norm, norm_mul, norm_mul, norm_mul, hsign, firstTree_unitSign_norm, one_mul, one_mul]
  rw [ENNReal.ofReal_mul (norm_nonneg _), ofReal_norm]
  exact mul_le_mul' le_rfl (ENNReal.ofReal_le_ofReal hres)

/-- The signed plane BBF density at one placed history is integrable in
the selected-line coordinates against a test bounded by the product of
the line weights. The spatial reserve remains at the incoming scale. -/
theorem selectedPositionPlaneHistory_section_le
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b) :
    ∃ B κ₀ : ℝ, 0 < B ∧ 0 < κ₀ ∧
      ∀ (i : W.weights × DressedSourceParameter s.val b) (g : ℂ) (j : ℕ),
        let D := packet7C3SelectedChart P i
        let r := ((2 : ℝ)^j)⁻¹
        ‖nativeStepRatio D g j‖ ≤ 1/2 → ∀ κ : ℝ, 0 ≤ κ → κ ≤ κ₀ →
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
            (nativeSquarePlanarPlacementCovariance D g j χ ψ (u x) (v x) d e) S H‖ₑ
              ∂Measure.pi (fun _ : I => (volume : Measure (ℝ × ℝ)))) ≤
            (∏ h : I, ENNReal.ofReal (B*r^(ks h)/r)) *
              (M * ENNReal.ofReal (((384/Real.pi^2)*r)^(q-S.toList.length) * (2*r)^kr)) := by
  classical
  obtain ⟨B, κ₀, hB, hκ₀, hLine⟩ := selectedPositionPlaneLine_weightedMass_le P
  refine ⟨B, κ₀, hB, hκ₀, ?_⟩
  intro i g j D r hz κ hκ hcap V _ _ q n A S H χ ψ d e I Bk Wk Wgt ks kr hd u v hx F M hF
  let C (x : I → ℝ × ℝ) := nativeSquarePlanarPlacementCovariance D g j χ ψ (u x) (v x) d e
  let C₀ (x : ℝ × ℝ) :=
    nativeSquarePlanarPlacementCovariance D g j χ ψ (fun _ => 0) (fun _ => x) d e
  let line (h : I) (x : ℝ × ℝ) := Wgt x * ‖C₀ x (Bk h) (Wk h)‖ₑ
  let R := ENNReal.ofReal (((384/Real.pi^2)*r)^(q-S.toList.length) * (2*r)^kr)
  have hcoord (x : I → ℝ × ℝ) (h : I) :
      C x (Bk h) (Wk h) = C₀ (x h) (Bk h) (Wk h) := by
    simp only [C, C₀, nativeSquarePlanarPlacementCovariance, Matrix.of_apply, hx, sub_zero]
  have hMeas (h : I) : Measurable (line h) := by
    let L (k : ℕ) : ℝ := (k : ℝ) + 1
    have hL (k : ℕ) : 0 < L k := by dsimp [L]; positivity
    have hAt : Tendsto L atTop atTop := tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop
    let cT (k : ℕ) (x : ℝ × ℝ) := nativeOrdinaryLabelledPlacementCovariance D g j (L k) χ ψ
      (fun _ => 0) (fun _ => x) d e (Bk h) (Wk h)
    have hT (k : ℕ) : Measurable (cT k) := by
      let f (x : ℝ × ℝ) : (Fin q → ℝ × ℝ) × (Fin q → ℝ × ℝ) := (fun _ => 0, fun _ => x)
      have hf : Continuous f := continuous_const.prodMk (continuous_pi fun _ => continuous_id)
      exact ((continuous_nativeOrdinaryLabelledPlacementCovariance D g j (hL k)
        χ ψ d e (Bk h) (Wk h)).comp hf).measurable
    have hP : Measurable (fun x => C₀ x (Bk h) (Wk h)) := by
      apply measurable_of_tendsto_metrizable hT
      apply tendsto_pi_nhds.mpr
      intro x
      have hM := (tendsto_nativeSquarePlacementCovariance D g j hz χ ψ
        (fun _ => 0) (fun _ => x) d e).comp hAt
      exact ((continuous_apply _).tendsto _).comp (((continuous_apply _).tendsto _).comp hM)
    have hw : Measurable Wgt := by unfold Wgt referenceUV_steinerEdgeWeight; fun_prop
    exact hw.mul hP.enorm
  have hbound (x : I → ℝ × ℝ) :
      ‖F x * nativePositionHistoryDensity A (C x) S H‖ₑ ≤
        (∏ h, line h (x h)) * (M * R) := by
    rw [enorm_mul]
    refine (mul_le_mul' (hF x) (enorm_nativePositionPlaneHistoryDensity_le
      D g j hz A χ ψ (u x) (v x) d e S H)).trans_eq ?_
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
        hLine i g j hz κ hκ hcap χ ψ d e (Bk h) (Wk h) (hd h)) le_rfl

end TiltedIsing.Impl.Reference.Packet7R1
