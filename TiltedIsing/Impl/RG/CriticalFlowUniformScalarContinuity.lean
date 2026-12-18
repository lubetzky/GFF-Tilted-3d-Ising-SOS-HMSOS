-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CriticalFlowMovingForcing
import TiltedIsing.Impl.RG.CriticalFlowReferenceTerminal
import TiltedIsing.Impl.RG.GeneralFamilyMovingChartPhysicalJets
import TiltedIsing.Impl.RG.CoefficientRgPhysicalS2Chart
import TiltedIsing.Impl.RG.CoefficientRgSampledTuningChartNorm
import Mathlib.Tactic

/-! # A common continuity radius for the selected charts -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Weak51

private theorem packetFour_det_le_of_opNorm
    (A : (ℝ × ℝ) →L[ℝ] ℝ × ℝ) {M : ℝ} (hM : 0 ≤ M) (hA : ‖A‖ ≤ M) :
    |LinearMap.det A.toLinearMap| ≤ 2 * M ^ 2 := by
  let B := Module.Basis.finTwoProd ℝ
  let T := A.toLinearMap.toMatrix B B
  have hentry (i j : Fin 2) : |T i j| ≤ M := by
    dsimp only [T]
    rw [LinearMap.toMatrix_apply]
    have hv : ‖B j‖ = 1 := by
      fin_cases j <;> simp [B, Module.Basis.finTwoProd, LinearEquiv.finTwoArrow, Prod.norm_def]
    have hcoord (z : ℝ × ℝ) : |B.repr z i| ≤ ‖z‖ := by
      fin_cases i
      · exact norm_fst_le z
      · exact norm_snd_le z
    exact (hcoord _).trans (((A.le_opNorm (B j)).trans_eq (by rw [hv, mul_one])).trans hA)
  rw [← LinearMap.det_toMatrix B, Matrix.det_fin_two]
  change |T 0 0 * T 1 1 - T 0 1 * T 1 0| ≤ _
  refine (abs_sub _ _).trans ?_
  rw [abs_mul, abs_mul]
  calc
    _ ≤ M * M + M * M :=
      add_le_add (mul_le_mul (hentry 0 0) (hentry 1 1) (abs_nonneg _) hM)
        (mul_le_mul (hentry 0 1) (hentry 1 0) (abs_nonneg _) hM)
    _ = _ := by ring

/-- The ratio and field-strength readouts are continuous on every moving
ball of the member, on a radius chosen before the weight.
The common chart bounds control the normalized determinant and the
kinetic denominator in the reference comparison (the proof of Lemma 5.28 [`lem:critical-data-moving-dispersion`]). -/
theorem physicalPacketFour_uniformScalarContinuity_of_supportBound
    (support : ℝ) (hsupport : 0 < support) :
    ∃ S > 0, ∀ (W : CoefficientRgCompactLiquidWeightSet)
      (s : {x : ℝ // 0 < x}) (b : ℝ) (P : VacuumPacketOneMember W support s b),
      s.val ≤ S → ∃ e > 0, ∀ i : W.weights,
        let Y := DressedSourceParameter s.val b
        let D (y : Y) := physicalNativeShellChart (movingNativeChart (P.O i y))
        ∀ {X : Type} [TopologicalSpace X] (f : X → Y), Continuous f →
          ∀ (l : X → ℕ → ℝ), (∀ k, Continuous fun x => l x k) → (∀ x k, |l x k| ≤ e) →
          let R x := criticalCausalNormalization (criticalCanonicalNormalizationJet (D (f x)) (l x))
          (∀ j, Continuous fun x => (R x).z j) ∧ ∀ j, Continuous fun x => (R x).Z j := by
  classical
  obtain ⟨Sa,m,C,hSa,hm,hC,hShell⟩ := physicalPacketFour_referenceShellBounds_before_member support hsupport
  obtain ⟨I,M,Sb,_,_,_,_,hI,hM,hSb,_,_,_,_,hChart⟩ :=
    movingNativeCorrection_physicalJets_of_supportBound support hsupport
  refine ⟨min Sa Sb,lt_min hSa hSb,?_⟩
  intro W s b P hs
  by_cases hW : Nonempty W.weights
  · obtain ⟨i₀⟩ := hW
    let Y := DressedSourceParameter s.val b
    let U := Σ _ : W.weights, Y
    let B := Metric.closedBall (0 : ℝ) 1
    let X := U × (ℕ → B)
    let y₀ : Y := ⟨0, by simpa [physicalChartParameterNorm] using mul_nonneg P.hb.le s.property.le⟩
    let x₀ : X := (⟨i₀,y₀⟩, fun _ => ⟨0, Metric.mem_closedBall_self zero_le_one⟩)
    let D₀ (u : U) := physicalNativeShellChart (movingNativeChart (P.O u.1 u.2))
    let D (x : X) := D₀ x.1
    have hScale (x : X) : (D x).shell.dStar = movingNativeScale s :=
      congrArg movingNativeScale (show (P.O x.1.1 x.1.2).shell.dStar = s from (P.chart x.1.1 x.1.2).1)
    have hA : Continuous fun x => (D x).A.toContinuousLinearMap := by
      refine (continuous_sigma (f := fun u : U => (D₀ u).A.toContinuousLinearMap) ?_).comp continuous_fst
      intro i
      exact (coefficientRgSampledChartOperators_continuous_of_joint
        (fun y : Y => D₀ ⟨i,y⟩) (physicalPacketFour_outerChart_continuous P i).2.1).1
    have hBounds (x : X) : ‖(D x).A.symm.toContinuousLinearMap‖ ≤ I ∧
        ‖(D x).A.toContinuousLinearMap‖ ≤ M :=
      let h := hChart x.1.1.val (P.fast x.1.1) rfl (P.support_eq x.1.1).le
        (hs.trans (min_le_right _ _)) x.1.2 (P.O x.1.1 x.1.2) (P.chart x.1.1 x.1.2)
      ⟨h.1,h.2.1⟩
    let Δ (x : X) := |LinearMap.det (D x).A.toLinearEquiv.toLinearMap|
    have hΔ : Continuous Δ := (ContinuousLinearMap.continuous_det.comp hA).abs
    have hΔpos : 0 < Δ x₀ := abs_pos.mpr (D x₀).A.toLinearEquiv.isUnit_det'.ne_zero
    let δ := (2 * I^2)⁻¹ / (2 * M^2)
    have hδ : 0 < δ := by dsimp only [δ]; positivity
    have hRatio (x : X) : δ ≤ Δ x / Δ x₀ :=
      (div_le_div_of_nonneg_left (by positivity : 0 ≤ (2 * I^2)⁻¹) hΔpos
        (packetFour_det_le_of_opNorm _ hM.le (hBounds x₀).2)).trans
        (div_le_div_of_nonneg_right
          (coefficientRgAdaptedChart_det_lower_of_inverseNorm _ hI (hBounds x).1) hΔpos.le)
    have hBudget (x : X) := hShell W s b P (hs.trans (min_le_left _ _)) x.1.1 x.1.2
    obtain ⟨e,he,hCont⟩ := coefficientRgSampledCanonicalNormalization_continuous_of_chart D x₀
      (fun x => (hScale x).trans (hScale x₀).symm) (fun _ => rfl) C hC hδ hm
      (fun x => (hBudget x).1) (fun x z k hz => (hBudget x).2 z k hz)
      (hΔ.div_const _) hRatio
    let l₀ (x : X) (k : ℕ) : ℝ := e * (x.2 k).val
    have hl₀ (k : ℕ) : Continuous fun x => l₀ x k :=
      (continuous_subtype_val.comp ((continuous_apply k).comp continuous_snd)).const_mul e
    have hSmall (x : X) (k : ℕ) : |l₀ x k| ≤ e := by
      have hx := (x.2 k).property
      change dist (x.2 k).val 0 ≤ 1 at hx
      rw [Real.dist_eq, sub_zero] at hx
      simpa only [l₀, abs_mul, abs_of_pos he, mul_one] using mul_le_mul_of_nonneg_left hx he.le
    obtain ⟨hz,hZ⟩ := hCont l₀ hl₀ hSmall
    refine ⟨e,he,?_⟩
    intro i Y' D' X' _ f hf l hl hSmall' R
    let a (x : X') (k : ℕ) : B := ⟨l x k / e, by
      simpa [B, Metric.mem_closedBall, Real.dist_eq, abs_div, abs_of_pos he, div_le_iff₀ he]
        using hSmall' x k⟩
    let F (x : X') : X := (⟨i, f x⟩, a x)
    have ha (k : ℕ) : Continuous fun x => a x k :=
      continuous_induced_rng.mpr (show Continuous ((fun b : B => b.val) ∘ fun x => a x k) from
        (hl k).div_const e)
    have hi : Continuous (@Sigma.mk W.weights (fun _ => Y) i) := continuous_sigmaMk
    have hF : Continuous F := (hi.comp hf).prodMk (continuous_pi ha)
    have heval (x : X') : l₀ (F x) = l x := by
      funext k
      change e * (l x k / e) = l x k
      field_simp
    exact ⟨fun j => ((hz j).comp hF).congr fun x => by
       change (criticalCausalNormalization (criticalCanonicalNormalizationJet (D' (f x)) (l₀ (F x)))).z j = _
       rw [heval],
      fun j => ((hZ j).comp hF).congr fun x => by
       change (criticalCausalNormalization (criticalCanonicalNormalizationJet (D' (f x)) (l₀ (F x)))).Z j = _
       rw [heval]⟩
  · exact ⟨1,one_pos,fun i => (hW ⟨i⟩).elim⟩

end TiltedIsing.Impl.RG.Packet3
