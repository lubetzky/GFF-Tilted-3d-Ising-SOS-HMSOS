-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CoefficientRgPhysicalMovingCutoffScaledJets
import all TiltedIsing.Impl.RG.CoefficientRgPhysicalMovingCutoffScaledJets
import Mathlib.Tactic

/-! # Moving cutoff derivative bounds for a common Gevrey profile -/

public section

namespace TiltedIsing.Impl.RG

open scoped ContDiff

/-- Periodizing the two adapted bumps preserves the common Gevrey jet bound.
The radius accounts for the operator norm of the rescaled chart matrices. -/
theorem coefficientRgMovingCutoff_GevreyTwo_of_commonProfile
    (χ : ℝ × ℝ → ℝ) (hχ : IsGevreyTwo χ) :
    ∃ C R : ℝ, 0 < C ∧ 0 < R ∧
      ∀ {ι : Type*} (F : ι → DressedDispersionSourceFastFamily) {T : ℝ},
        0 ≤ T →
        (∀ i, (F i).source.chart.chi = χ) →
        (∀ i, 2 * (dressedSourceChartControl (F i).source).matrixBound /
          (F i).s₀.val ≤ T) →
        (∀ i (y : DressedSourceParameter (F i).s₀.val (F i).bStar),
          ContDiff ℝ ∞ (fun q => (physicalDispersionCutoff (sourceFastSetup (F i) y) q : ℂ))) ∧
        ∀ i (y : DressedSourceParameter (F i).s₀.val (F i).bStar) n q,
          ‖iteratedFDeriv ℝ n
            (fun k => (physicalDispersionCutoff (sourceFastSetup (F i) y) k : ℂ)) q‖ ≤
            C * (R * (T + 1)) ^ n * (Nat.factorial n : ℝ) ^ 2 := by
  obtain ⟨hχsmooth, C, R, hC, hR, hχjet⟩ :=
    isGevreyTwo_ofReal hχ
  refine ⟨2 * C, R, by positivity, hR, ?_⟩
  intro ι F T hT hprofile hchart
  classical
  let I := (i : ι) × DressedSourceParameter (F i).s₀.val (F i).bStar
  let S (p : I) := (F p.1).toSmall
  let P (p : I) := sourceFastSetup (F p.1) p.2
  let M (p : I) := dressedDispersionFamilyCoordinateMatrix
    (S p).source.chart (S p).s₀ p.2.val
  let L (p : I) := ((S p).s₀.val⁻¹ : ℝ) • dressedChartMatrixApplyCLM (M p)
  have hL (p : I) : ‖L p‖ ≤ T := by
    let C := dressedSourceChartControl (S p).source
    have hs : (S p).s₀.val ≤ C.scaleBound :=
      (S p).s₀_small.trans ((dressedDispersionSourceSmallScale_spec _).2.1.trans
        (dressedSourceContinuityEpsilon_spec _).2.1)
    have hb : (S p).bStar ≤ C.scaleBound :=
      (S p).bStar_small.trans ((dressedDispersionSourceSmallScale_spec _).2.1.trans
        (dressedSourceContinuityEpsilon_spec _).2.1)
    have hm := dressedChartMatrixApplyCLM_opNorm_le (M p) C.matrixBound
      C.matrixBound_pos.le (C.coordinateEntriesBound (S p).s₀.val (S p).s₀.property hs
        (S p).bStar (S p).bStar_pos hb p.2.val p.2.property)
    calc
      ‖L p‖ ≤ (S p).s₀.val⁻¹ * (2 * C.matrixBound) := by
        simpa only [L, norm_smul, Real.norm_eq_abs,
          abs_of_nonneg (inv_nonneg.mpr (S p).s₀.property.le)] using
          mul_le_mul_of_nonneg_left hm (inv_nonneg.mpr (S p).s₀.property.le)
      _ = 2 * C.matrixBound / (S p).s₀.val := by rw [div_eq_mul_inv, mul_comm]
      _ ≤ T := hchart p.1
  let f (p : I) (q : ℝ × ℝ) := (physicalDispersionAdaptedCutoff (P p) q : ℂ)
  have hf : f = fun p q => (χ (L p q) : ℂ) := by
    funext p q
    change (physicalDispersionAdaptedCutoff (sourceFastSetup (F p.1) p.2) q : ℂ) = _
    rw [fastAdaptedCutoff_eq, dressedDispersionFamilyAdaptedCutoff, hprofile p.1]
    congr 2
    change ((dressedChartMatrixApply (M p) q).1 / (S p).s₀.val,
      (dressedChartMatrixApply (M p) q).2 / (S p).s₀.val) =
        ((S p).s₀.val⁻¹ : ℝ) • dressedChartMatrixApplyCLM (M p) q
    rw [dressedChartMatrixApplyCLM_apply]
    ext <;> simp [div_eq_mul_inv, smul_eq_mul] <;> ring
  let B := R * (T + 1)
  have hB : 0 < B := mul_pos hR (by positivity)
  have hsm (p : I) : ContDiff ℝ ∞ (f p) := by
    rw [hf]
    exact ContDiff.comp_continuousLinearMap (g := L p) hχsmooth
  have hjet (p : I) (n : ℕ) (q : ℝ × ℝ) :
      ‖iteratedFDeriv ℝ n (f p) q‖ ≤ C * B ^ n * (Nat.factorial n : ℝ) ^ 2 := by
    rw [hf]
    change ‖iteratedFDeriv ℝ n ((fun q => (χ q : ℂ)) ∘ L p) q‖ ≤ _
    rw [ContinuousLinearMap.iteratedFDeriv_comp_right (L p)
      (hχsmooth.of_le (by simp)) q le_rfl]
    calc
      _ ≤ ‖iteratedFDeriv ℝ n (fun q => (χ q : ℂ)) (L p q)‖ *
          ∏ _k : Fin n, ‖L p‖ := ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _
      _ ≤ _ := by
        simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
        have hpow : ‖L p‖ ^ n ≤ (T + 1) ^ n :=
          pow_le_pow_left₀ (norm_nonneg _) ((hL p).trans (by linarith)) _
        calc
          _ ≤ (C * R ^ n * (Nat.factorial n : ℝ) ^ 2) * (T + 1) ^ n :=
            mul_le_mul (hχjet n (L p q)) hpow (by positivity) (by positivity)
          _ = _ := by dsimp [B]; rw [mul_pow]; ring
  choose radius hRadius hRpi hsupp using fun i => fastAdaptedCutoff_support (F i)
  let plus (p : I) := physicalDispersionPlusCenter (P p)
  let minus (p : I) := physicalDispersionMinusCenter (P p)
  obtain ⟨hplus, hbplus⟩ := uniformGevreyTwo_periodicChartDifference f plus C B
    (fun p => radius p.1) hC hB (fun p => hRadius p.1) (fun p => hRpi p.1) hsm hjet
    (fun p q hq => hsupp p.1 p.2 q hq)
  obtain ⟨hminus, hbminus⟩ := uniformGevreyTwo_periodicChartDifference f minus C B
    (fun p => radius p.1) hC hB (fun p => hRadius p.1) (fun p => hRpi p.1) hsm hjet
    (fun p q hq => hsupp p.1 p.2 q hq)
  have heq (p : I) : (fun k => (physicalDispersionCutoff (P p) k : ℂ)) =
      (fun k => f p (physicalTorusChartDifference k (plus p))) +
      (fun k => f p (physicalTorusChartDifference k (minus p))) := by
    funext k
    simp [physicalDispersionCutoff, plus, minus, f,
      physicalDispersionPlusCenter, physicalDispersionMinusCenter,
      physicalDispersionPoint, physicalDispersionPlusPoint]
  refine ⟨?_, ?_⟩
  · intro i y
    let p : I := ⟨i, y⟩
    change ContDiff ℝ ∞ (fun k => (physicalDispersionCutoff (P p) k : ℂ))
    rw [heq p]
    exact (hplus p).add (hminus p)
  · intro i y n k
    let p : I := ⟨i, y⟩
    change ‖iteratedFDeriv ℝ n (fun q => (physicalDispersionCutoff (P p) q : ℂ)) k‖ ≤ _
    rw [heq p, iteratedFDeriv_add ((hplus p).of_le (by simp)) ((hminus p).of_le (by simp))]
    exact (norm_add_le _ _).trans ((add_le_add (hbplus p n k) (hbminus p n k)).trans_eq (by ring))

end TiltedIsing.Impl.RG
