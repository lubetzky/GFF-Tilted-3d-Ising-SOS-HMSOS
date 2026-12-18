-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.PlanePrescribedHistoryMass
public import TiltedIsing.Impl.Reference.PlanePrescribedLineDifference
import TiltedIsing.Impl.Reference.PlaneRatioResidualIntegral
import TiltedIsing.Impl.Reference.PositionPlaneLineMass
import TiltedIsing.Impl.RG.ReferencePlanarNoncentralTreeMass
import TiltedIsing.Impl.RG.ReferencePlanarGaussianMarkedLines
import Mathlib.Tactic

/-! # Ratio variation of the signed plane history density -/

public section

open MeasureTheory
open scoped ENNReal BigOperators

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Packet3 TiltedIsing.Impl.RG.Weak51

/-- A ratio change in a single signed history charges one selected line or the
residual determinant. The integrated bound retains all derivative powers. -/
theorem selectedPositionPlaneHistoryAtRatio_section_sub_le
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b) :
    ∃ B κ₀ : ℝ, 0 < B ∧ 0 < κ₀ ∧
      ∀ (i : W.weights × DressedSourceParameter s.val b) (g : ℂ) (j : ℕ) (z z' : ℂ),
        let D := packet7C3SelectedChart P i
        let r := ((2 : ℝ)^j)⁻¹
        ‖nativeStepRatio D g j‖ ≤ 1/4 → ‖z‖ ≤ 1/4 → ‖z'‖ ≤ 1/4 →
        ∀ κ : ℝ, 0 ≤ κ → κ ≤ κ₀ →
        ∀ {V : Type} [Fintype V] [LinearOrder V] {q n : ℕ}
          (A : GaussianOccurrenceFamily V (q+q+n)) (S : Finset (ForestPair V))
          (hS : S ∈ wickSpanningTrees (V := V))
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
          let density a x := nativePositionHistoryDensity A
            (nativeSquarePlanarPlacementCovarianceAtRatio D a j χ ψ (u x) (v x) d e) S H
          (∫⁻ x, ‖F x * (density z x - density z' x)‖ₑ
              ∂Measure.pi (fun _ : I => (volume : Measure (ℝ × ℝ)))) ≤
            (∏ h : I, ENNReal.ofReal (B*r^(ks h)/r)) *
              (M * ENNReal.ofReal ((5*S.toList.length+8) * ‖z-z'‖ *
                (((384/Real.pi^2)*r)^(q-S.toList.length) * (2*r)^kr))) := by
  classical
  obtain ⟨B₁, κ₁, hB₁, hκ₁, hLine⟩ := selectedPositionPlaneLineAtRatio_weightedMass_le P
  obtain ⟨B₂, κ₂, hB₂, hκ₂, hDiff⟩ := selectedPositionPlaneLineAtRatio_weightedMass_sub_le P
  let B := B₁+B₁+B₂
  refine ⟨B, min κ₁ κ₂, by dsimp [B]; positivity, lt_min hκ₁ hκ₂, ?_⟩
  intro i g j z z' D r hg hz hz' κ hκ hcap V _ _ q n A S hS H χ ψ d e I Bk Wk Wgt ks kr
    hd u v hx F M hF density
  by_cases heq : z = z'
  · simp [heq]
  let δ := ‖z-z'‖
  have hδ : 0 < δ := norm_pos_iff.mpr (sub_ne_zero.mpr heq)
  have hr : 0 < r := by dsimp [r]; positivity
  let C a x := nativeSquarePlanarPlacementCovarianceAtRatio D a j χ ψ (u x) (v x) d e
  let L a (h : I) (x : ℝ × ℝ) :=
    nativeSquarePlanarPlacementCovarianceAtRatio D a j χ ψ (fun _ => 0) (fun _ => x) d e (Bk h) (Wk h)
  let E (h : I) (x : ℝ × ℝ) := ‖L z h x‖ + ‖L z' h x‖ + δ⁻¹ * ‖L z h x-L z' h x‖
  let line (h : I) (x : ℝ × ℝ) := Wgt x * ENNReal.ofReal (E h x)
  let G := ((384/Real.pi^2)*r)^(q-S.toList.length) * (2*r)^kr
  have hG : 0 ≤ G := by dsimp [G]; positivity
  have hE (h x) : 0 ≤ E h x := by dsimp [E]; positivity
  have hCoord (a : ℂ) (x : I → ℝ × ℝ) (h : I) : C a x (Bk h) (Wk h) = L a h (x h) := by
    simp only [C, L, nativeSquarePlanarPlacementCovarianceAtRatio, Matrix.of_apply, hx, sub_zero]
  have hMeasL (a : ℂ) (ha : ‖a‖ ≤ 1/4) (h : I) : Measurable (L a h) := by
    have hCov := measurable_nativeSquarePlanarPlacementCovarianceAtRatio D j
      (ha.trans_lt (by norm_num)) χ ψ d e
    exact (measurable_pi_apply _).comp ((measurable_pi_apply _).comp
      (hCov.comp (measurable_const.prodMk (Measurable.of_eval fun _ => measurable_id))))
  have hW : Measurable Wgt := by unfold Wgt referenceUV_steinerEdgeWeight; fun_prop
  have hMeas (h : I) : Measurable (line h) :=
    hW.mul (((hMeasL z hz h).norm.add (hMeasL z' hz' h).norm).add
      (measurable_const.mul ((hMeasL z hz h).sub (hMeasL z' hz' h)).norm)).ennreal_ofReal
  have hLineMass (h : I) : (∫⁻ x, line h x) ≤ ENNReal.ofReal (B*r^(ks h)/r) := by
    have hL := hLine i j z (hz.trans (by norm_num)) κ hκ (hcap.trans (min_le_left ..))
      χ ψ d e (Bk h) (Wk h) (hd h)
    have hL' := hLine i j z' (hz'.trans (by norm_num)) κ hκ (hcap.trans (min_le_left ..))
      χ ψ d e (Bk h) (Wk h) (hd h)
    have hD := hDiff i j z z' hz hz' κ hκ (hcap.trans (min_le_right ..))
      χ ψ d e (Bk h) (Wk h) (hd h)
    let w (a : ℂ) := fun x => Wgt x * ‖L a h x‖ₑ
    let wD := fun x => Wgt x * ‖L z h x - L z' h x‖ₑ
    have hWD : Measurable wD := hW.mul ((hMeasL z hz h).sub (hMeasL z' hz' h)).enorm
    have hLsplit : line h = fun x => w z x + w z' x + wD x * ENNReal.ofReal δ⁻¹ := by
      funext x
      simp only [line, E, w, wD, ENNReal.ofReal_add (norm_nonneg _) (norm_nonneg _),
        ENNReal.ofReal_add (add_nonneg (norm_nonneg _) (norm_nonneg _))
          (mul_nonneg (inv_nonneg.mpr hδ.le) (norm_nonneg _)),
        ENNReal.ofReal_mul (inv_nonneg.mpr hδ.le), ofReal_norm]
      rw [mul_add, mul_add]
      congr 1
      ac_rfl
    have hw (a : ℂ) (ha : ‖a‖ ≤ 1/4) : Measurable (w a) :=
      hW.mul (hMeasL a ha h).enorm
    have hIntegral :
        (∫⁻ x, line h x) = ((∫⁻ x, w z x) + (∫⁻ x, w z' x)) +
          (∫⁻ x, wD x) * ENNReal.ofReal δ⁻¹ := by
      rw [hLsplit]
      calc
        _ = (∫⁻ x, w z x + w z' x) + (∫⁻ x, wD x * ENNReal.ofReal δ⁻¹) :=
          lintegral_add_left (f := fun x => w z x + w z' x) ((hw z hz).add (hw z' hz')) _
        _ = _ := by rw [lintegral_add_left (hw z hz), lintegral_mul_const _ hWD]
    rw [hIntegral]
    refine (add_le_add (add_le_add hL hL') (mul_le_mul' hD le_rfl)).trans_eq ?_
    rw [← ENNReal.ofReal_mul (by positivity : 0 ≤ B₂*r^(ks h)/r*δ)]
    have hCancel : B₂*r^(ks h)/r*δ * δ⁻¹ = B₂*r^(ks h)/r := by field_simp
    rw [hCancel, ← ENNReal.ofReal_add (by positivity) (by positivity),
      ← ENNReal.ofReal_add (by positivity) (by positivity)]
    congr 1
    dsimp only [B]
    ring
  let residual a (x : I → ℝ × ℝ) :=
    ∫ t in Set.Icc (fun _ : S => (0 : ℝ)) (fun _ => 1),
      (wickResidualMatrix S A.blackVertex A.whiteVertex (C a x) t H).det
  have hResidualBase (x : I → ℝ × ℝ) : ‖residual (nativeStepRatio D g j) x‖ ≤ G := by
    let J := Set.Icc (fun _ : S => (0 : ℝ)) (fun _ => 1)
    let : IsFiniteMeasure (volume.restrict J) := ⟨by simp [J, Real.volume_Icc_pi]⟩
    have h := norm_integral_le_of_norm_le_const (μ := volume.restrict J)
      (Filter.Eventually.of_forall (fun t => norm_nativePositionPlaneResidualDet_le D g j
        (hg.trans (by norm_num)) χ ψ (u x) (v x) d e S A.blackVertex A.whiteVertex t H))
    change ‖∫ t in J, (wickResidualMatrix S A.blackVertex A.whiteVertex
      (nativeSquarePlanarPlacementCovariance D g j χ ψ (u x) (v x) d e) t H).det‖ ≤ G
    simpa [J, Real.volume_Icc_pi, Measure.real, G, r, kr] using h
  have hResidual (x : I → ℝ × ℝ) : ‖residual z' x‖ ≤ 5*G := by
    have h := norm_nativeSquarePlanarResidualIntegral_sub_le D j hz' hg χ ψ (u x) (v x)
      d e hS A.blackVertex A.whiteVertex H
    change ‖residual z' x - residual (nativeStepRatio D g j) x‖ ≤
      8*G*‖z'-nativeStepRatio D g j‖ at h
    have hn : ‖z'-nativeStepRatio D g j‖ ≤ 1/2 := (norm_sub_le _ _).trans (by linarith)
    calc
      _ ≤ ‖residual z' x - residual (nativeStepRatio D g j) x‖ +
          ‖residual (nativeStepRatio D g j) x‖ := by
        conv_lhs => rw [← sub_add_cancel (residual z' x) (residual (nativeStepRatio D g j) x)]
        exact norm_add_le _ _
      _ ≤ 8*G*‖z'-nativeStepRatio D g j‖ + G := add_le_add h (hResidualBase x)
      _ ≤ _ := by nlinarith [mul_le_mul_of_nonneg_left hn (show 0 ≤ 8*G by positivity)]
  let K := ENNReal.ofReal ((5*S.toList.length+8) * δ * G)
  have hDensity (x : I → ℝ × ℝ) : ‖density z x - density z' x‖ₑ ≤
      (∏ h : I, ENNReal.ofReal (E h (x h))) * K := by
    have hProd (a : ℂ) : contractionCovarianceProduct (C a x) H = ∏ h : I, L a h (x h) := by
      rw [jetKernelOneStep_history_covariance_prod]
      exact Finset.prod_congr rfl fun h _ => hCoord a x h
    have hE₁ (h : I) : ‖L z h (x h)‖ ≤ E h (x h) := by
      dsimp [E]
      nlinarith [show 0 ≤ δ⁻¹ * ‖L z h (x h) - L z' h (x h)‖ by positivity, norm_nonneg (L z' h (x h))]
    have hE₂ (h : I) : ‖L z' h (x h)‖ ≤ E h (x h) := by
      dsimp [E]
      nlinarith [show 0 ≤ δ⁻¹ * ‖L z h (x h) - L z' h (x h)‖ by positivity, norm_nonneg (L z h (x h))]
    have hED (h : I) : ‖L z h (x h) - L z' h (x h)‖ ≤ δ * E h (x h) := by
      unfold E
      rw [mul_add, ← mul_assoc, mul_inv_cancel₀ hδ.ne', one_mul]
      exact le_add_of_nonneg_left (by positivity)
    have hProdD := referencePlanar_norm_prod_sub_le_sum_marked Finset.univ
      (fun h : I => L z h (x h)) (fun h => L z' h (x h)) (fun h => E h (x h)) (fun _ => δ)
      (fun _ _ => hδ.le) (fun h _ => hE₁ h) (fun h _ => hE₂ h) (fun h _ => hED h)
    have hProdZ : ‖∏ h : I, L z h (x h)‖ ≤ ∏ h, E h (x h) := by
      rw [norm_prod]
      exact Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) (fun h _ => hE₁ h)
    have h := norm_nativePositionHistoryDensity_sub_atRatio_le D j hz hz' A χ ψ (u x) (v x) d e hS H
    change ‖density z x - density z' x‖ ≤
      ‖contractionCovarianceProduct (C z x) H - contractionCovarianceProduct (C z' x) H‖ *
        ‖residual z' x‖ + ‖contractionCovarianceProduct (C z x) H‖ * (8*G*δ) at h
    rw [hProd z, hProd z'] at h
    unfold K
    rw [← ofReal_norm, ← ENNReal.ofReal_prod_of_nonneg (fun h _ => hE h _), ← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal (h.trans ?_)
    have hD := mul_le_mul hProdD (hResidual x) (norm_nonneg _) (by positivity : 0 ≤ (∑ _ : I, δ) * ∏ h, E h (x h))
    have hZ := mul_le_mul_of_nonneg_right hProdZ (by positivity : 0 ≤ 8*G*δ)
    refine (add_le_add hD hZ).trans_eq ?_
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      show Fintype.card I = S.toList.length from Fintype.card_fin _]
    ring
  have hPoint (x : I → ℝ × ℝ) : ‖F x * (density z x - density z' x)‖ₑ ≤
      (∏ h, line h (x h)) * (M * K) := by
    rw [enorm_mul]
    refine (mul_le_mul' (hF x) (hDensity x)).trans_eq ?_
    dsimp only [line]
    rw [Finset.prod_mul_distrib]
    ac_rfl
  have hProdMeas : Measurable (fun x : I → ℝ × ℝ => ∏ h, line h (x h)) :=
    Finset.measurable_prod _ fun h _ => (hMeas h).comp (measurable_pi_apply h)
  refine (lintegral_mono hPoint).trans ?_
  rw [lintegral_mul_const _ hProdMeas, referencePlanar_lintegral_pi_prod volume line hMeas]
  exact mul_le_mul' (Finset.prod_le_prod fun h _ => hLineMass h) le_rfl

end TiltedIsing.Impl.Reference.Packet7R1
