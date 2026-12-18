-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CoefficientRgFixedZeroC3MatchedAssembly
public import TiltedIsing.Impl.Transfer.LastModeF54SampledCompactChartBounds
import all TiltedIsing.Impl.Transfer.LastModeStoppedDeterminantCompactGeometry
import all TiltedIsing.Impl.Transfer.LastModeMovingUniformShellBounds
import TiltedIsing.Impl.Transfer.LastModeStoppedDeterminantSupportLower
import TiltedIsing.Impl.Transfer.LastModeMovingSmoothQuadrature
import TiltedIsing.Impl.Transfer.DeletedDeterminantDressedUpper
import Mathlib.Tactic

/-! # Compact exact-zero dispersion and determinant bounds on the C.3 profile -/

public section

namespace TiltedIsing.Impl.RG.Weak51

open Dimers Lozenge Transfer Packet3
open TiltedIsing.Impl.Reference.GMT17NativeShell (unitProfile)
open scoped ContDiff Topology

/-- A uniform global lower bound by distance to the two moving zeros. -/
theorem rgDressedFourierDispersion_globalLower_of_kasteleynScaleFloorC3
    {I : Type*} (K : Set NormalizedLiquidWeight) (hK : IsCompact K) (w : I → K)
    (F : I → DressedDispersionSourceExactZeroFamily) (s : ℝ) (hs : 0 < s)
    (hscale : ∀ i, s ≤ (F i).s₀.1)
    (hchart : ∀ i, (F i).source.chart = (kasteleynDressedDispersionSourceDataC3 (w i).val.toLiquidHoneycombWeights).chart) :
    ∃ c > 0, ∀ i (z : DressedSourceParameter (F i).s₀.1 (F i).bStar) q,
      let P := (F i).physicalSetup z
      c * min (dist q (rgFourierProjection (physicalDispersionPlusCenter P)))
        (dist q (rgFourierProjection (physicalDispersionMinusCenter P))) ≤
        ‖rgDressedFourierDispersion P q‖ := by
  obtain ⟨d, hd, hplateau⟩ := witnessMoving_barePlateau_uniform (fun i => (F i).toFast) s hs hscale
  obtain ⟨a, ha, hbare⟩ := rgBareFourierDispersion_globalLower_uniform K hK
  let c := min s (a * (d / 2) / Real.pi)
  have hsqrt : Real.sqrt 2 ≤ 2 := by rw [Real.sqrt_le_left (by norm_num)]; norm_num
  have hdist (k p : ℝ × ℝ) :
      ‖physicalTorusChartDifference k p‖ = dist (rgFourierProjection k) (rgFourierProjection p) := by
    rw [← lastModeCenteredMomentum_projection_sub, lastModeCenteredMomentum_norm_sub]
  refine ⟨c, lt_min hs (by positivity), ?_⟩
  intro i z q P
  obtain ⟨k, rfl⟩ := rgFourierProjection_surjective q
  rw [rgDressedFourierDispersion_projection]
  let p₁ := physicalDispersionPlusCenter P
  let p₂ := physicalDispersionMinusCenter P
  let v₁ := physicalTorusChartDifference k p₁
  let v₂ := physicalTorusChartDifference k p₂
  let r := min (dist (rgFourierProjection k) (rgFourierProjection p₁))
    (dist (rgFourierProjection k) (rgFourierProjection p₂))
  change c * r ≤ ‖physicalDressedDispersion P k‖
  by_cases h₁ : physicalDispersionAdaptedCutoff P v₁ = 0
  · by_cases h₂ : physicalDispersionAdaptedCutoff P v₂ = 0
    · let v := (w i).val.toLiquidHoneycombWeights
      have hμ : P.mu = kasteleynSymbol v := by
        funext x
        change (F i).source.chart.D.μ (physicalPlaneToComplex x) = _
        simpa only [hchart i, kasteleynDressedDispersionSourceDataC3,
          kasteleynDressedDispersionSourceData, kasteleynFamilyChart] using kasteleynBareDispersion_plane v x
      have hcut : physicalDispersionCutoff P k = 0 := by
        change physicalDispersionAdaptedCutoff P v₁ + physicalDispersionAdaptedCutoff P v₂ = 0
        rw [h₁, h₂, add_zero]
      have hbareDistance (j : Fin 2) :
          d / 2 ≤ dist (rgFourierProjection k)
            (rgFourierProjection (Complex.equivRealProd ((F i).source.chart.p j))) := by
        by_contra! h
        let p := Complex.equivRealProd ((F i).source.chart.p j)
        let v := physicalTorusChartDifference k p
        have hv : momentumNorm v < d := by
          have hh := (momentumNorm_le_sqrt_two_mul_productNorm v).trans
            (mul_le_mul_of_nonneg_right hsqrt (norm_nonneg v))
          rw [show ‖v‖ = _ from hdist k p] at hh
          linarith
        obtain ⟨m, n, hk⟩ := physicalTorusChartDifference_reconstruct_shell k p
        change k = p + v + _ at hk
        have hc : physicalDispersionCutoff P (p + v) = 1 := by
          fin_cases j
          · exact (hplateau i z v hv).1
          · exact (hplateau i z v hv).2
        rw [hk, physicalDispersionCutoff_periodic, hc] at hcut
        exact one_ne_zero hcut
      have hplus : Complex.equivRealProd ((F i).source.chart.p 0) = liquidRootPlus v := by
        simp [v, hchart i, kasteleynDressedDispersionSourceDataC3,
          kasteleynDressedDispersionSourceData, kasteleynFamilyChart, kasteleynFamilyPoint, physicalPlaneToComplex, Complex.equivRealProd]
      have hminus : Complex.equivRealProd ((F i).source.chart.p 1) = liquidRootMinus v := by
        simp [v, hchart i, kasteleynDressedDispersionSourceDataC3,
          kasteleynDressedDispersionSourceData, kasteleynFamilyChart, kasteleynFamilyPoint, physicalPlaneToComplex, Complex.equivRealProd]
      have hmin := le_min (hbareDistance 0) (hbareDistance 1)
      rw [hplus, hminus] at hmin
      have hb := (mul_le_mul_of_nonneg_left hmin ha.le).trans (hbare (w i).val (w i).property k)
      have hr : r ≤ Real.pi := by
        have hh : ∀ t : AddCircle (2 * Real.pi), ‖t‖ ≤ Real.pi := fun t => by
          simpa only [abs_of_pos Real.two_pi_pos, mul_div_cancel_left₀ _ (by norm_num : (2 : ℝ) ≠ 0)]
            using (AddCircle.norm_le_half_period (2 * Real.pi) (x := t) Real.two_pi_pos.ne')
        apply (min_le_left _ _).trans
        rw [dist_eq_norm, Prod.norm_def]
        exact max_le (hh _) (hh _)
      have hdress : physicalDressedDispersion P k = P.mu k := by
        change P.mu k - (physicalDispersionAdaptedCutoff P v₁ : ℂ) * physicalDispersionJetPlus P v₁ -
          (physicalDispersionAdaptedCutoff P v₂ : ℂ) * physicalDispersionJetMinus P v₂ = _
        simp [h₁, h₂]
      calc
        c * r ≤ (a * (d / 2) / Real.pi) * Real.pi :=
          mul_le_mul (min_le_right _ _) hr (le_min dist_nonneg dist_nonneg) (by positivity)
        _ = a * (d / 2) := div_mul_cancel₀ _ Real.pi_ne_zero
        _ ≤ _ := by rw [hdress, hμ]; exact hb
    · obtain ⟨m, n, hk⟩ := physicalTorusChartDifference_reconstruct_shell k p₂
      have h := stoppedDeterminant_minusSupport_lower_of_scaleFloor (F i) s hs (hscale i) z v₂ h₂
      change s * momentumNorm v₂ ≤ ‖physicalDressedDispersion P (p₂ + v₂)‖ at h
      have hr : r ≤ momentumNorm v₂ :=
        (min_le_right _ _).trans ((hdist k p₂).symm.le.trans (momentumProductNorm_le v₂))
      refine (mul_le_mul (min_le_left _ _) hr (le_min dist_nonneg dist_nonneg) hs.le).trans ?_
      rw [hk, physicalDressedDispersion_periodic]
      exact h
  · obtain ⟨m, n, hk⟩ := physicalTorusChartDifference_reconstruct_shell k p₁
    have h := rgDressedDispersion_plusSupport_lower_of_scaleFloor (F i) s hs (hscale i) z v₁ h₁
    change s * momentumNorm v₁ ≤ ‖physicalDressedDispersion P (p₁ + v₁)‖ at h
    have hr : r ≤ momentumNorm v₁ :=
      (min_le_left _ _).trans ((hdist k p₁).symm.le.trans (momentumProductNorm_le v₁))
    refine (mul_le_mul (min_le_left _ _) hr (le_min dist_nonneg dist_nonneg) hs.le).trans ?_
    rw [hk, physicalDressedDispersion_periodic]
    exact h

/-- Common derivative bounds for dressed dispersions above a positive outer scale. -/
theorem rgDressedFourierDispersion_jets_of_kasteleynScaleFloorC3
    {I : Type*} {K : Set NormalizedLiquidWeight} (w : I → K)
    (F : I → DressedDispersionSourceExactZeroFamily) (s : ℝ) (hs : 0 < s)
    (hscale : ∀ i, s ≤ (F i).s₀.1)
    (hchart : ∀ i, (F i).source.chart = (kasteleynDressedDispersionSourceDataC3 (w i).val.toLiquidHoneycombWeights).chart) :
    ∃ J > 0, ∀ i (z : DressedSourceParameter (F i).s₀.1 (F i).bStar) k (j : ℕ), j ≤ 3 →
      ‖iteratedFDeriv ℝ j (physicalDressedDispersion ((F i).physicalSetup z)) k‖ ≤ J :=
  rgDressedFourierDispersion_jets_of_scaleFloor_and_bareJets
    F s hs hscale unitProfile TiltedIsing.Impl.Reference.GMT17Native.unitProfile_gevrey
    (fun i => by rw [hchart i]; rfl) 3 (by norm_num) (fun i z n k _ => by
      have hf : ((F i).physicalSetup z).mu = kasteleynSymbol (w i).val.toLiquidHoneycombWeights := by
        funext x
        change (F i).source.chart.D.μ (physicalPlaneToComplex x) = _
        simpa only [hchart i, kasteleynDressedDispersionSourceDataC3,
          kasteleynDressedDispersionSourceData, kasteleynFamilyChart] using
          kasteleynBareDispersion_plane (w i).val.toLiquidHoneycombWeights x
      rw [hf]
      exact lastMode_kasteleynSymbol_iteratedFDeriv_le_three _ n k)

set_option backward.isDefEq.respectTransparency false in
/-- Compact chart, curvature and active dispersion bounds on the C.3 charts. -/
theorem lastMode_sampledCompactDispersionBounds_of_scaleFloorC3
    (K : Set NormalizedLiquidWeight) (hK : IsCompact K)
    (F : K → DressedDispersionSourceExactZeroFamily) (s : ℝ) (hs : 0 < s)
    (hscale : ∀ w, s ≤ (F w).s₀.val)
    (hchart : ∀ w, (F w).source.chart = (kasteleynDressedDispersionSourceDataC3 w.val.toLiquidHoneycombWeights).chart) :
    ∃ I U c A B : ℝ, 0 < I ∧ 0 < U ∧ 0 < c ∧ 0 < A ∧ 0 < B ∧
      ∀ (w : K) (a : DressedSourceParameter (F w).s₀.val (F w).bStar)
        (D : AdaptedInfraredCutoffData),
      D.A = dressedSourceAdaptedCoordinateEquiv (F w).toSmall a →
      D.shell.D = physicalDressedDispersion ((F w).physicalSetup a) →
      (D.shell.p 0 = physicalDispersionPlusCenter ((F w).physicalSetup a) ∧
       D.shell.p 1 = physicalDispersionMinusCenter ((F w).physicalSetup a)) →
      ‖D.A.symm.toContinuousLinearMap‖ ≤ I ∧ ‖D.A.toContinuousLinearMap‖ ≤ U ∧
      ∀ (ν : Fin 2) (q : ℝ × ℝ),
        c * momentumNorm q ≤ ‖linearDispersion D.shell ν q‖ ∧
        ‖D.shell.differential ν‖ ≤ B ∧
        ‖iteratedFDeriv ℝ 2 D.shell.D q‖ ≤ A ∧
        ‖localDispersion D.shell ν q - linearDispersion D.shell ν q‖ ≤
          A * momentumNorm q ^ 2 ∧
        ∀ j, adaptedInfraredCutoff D j q ≠ 0 →
          c * momentumNorm q ≤ ‖localDispersion D.shell ν q‖ := by
  obtain ⟨c₀, hc₀, hlower⟩ := rgDressedFourierDispersion_globalLower_of_kasteleynScaleFloorC3
    K hK id F s hs hscale hchart
  obtain ⟨A, hA, hjet⟩ := rgDressedFourierDispersion_jets_of_kasteleynScaleFloorC3
    id F s hs hscale hchart
  let M := (8 * s)⁻¹
  have hM : 0 < M := by dsimp only [M]; positivity
  let I := 8 * M
  let U := 2 * M
  let c := min c₀ (I⁻¹) / Real.sqrt 2
  let B := Real.sqrt 2 * U
  have hi : 0 < I := by dsimp only [I]; positivity
  have hu : 0 < U := by dsimp only [U]; positivity
  have hTwo : 0 < Real.sqrt 2 := Real.sqrt_pos.2 (by norm_num)
  have hc : 0 < c := div_pos (lt_min hc₀ (inv_pos.mpr hi)) hTwo
  refine ⟨I, U, c, A, B, hi, hu, hc, hA, mul_pos hTwo hu, ?_⟩
  intro w a D hAeq hSymbol hCenter
  let m := (dressedSourceChartControl (F w).source).matrixBound
  have hm : 0 < m := (dressedSourceChartControl (F w).source).matrixBound_pos
  have hfast : (F w).s₀.val ≤ dressedSourceFastScale (F w).source := (F w).toFast.s₀_small
  have hcap : s ≤ 1 / (8 * m * ((dressedSourcePointEstimate (F w).source).pointBound + 1)) :=
    (hscale w).trans (hfast.trans
      (by simpa only [m, one_div] using (dressedSourceFastScale_spec (F w).source).2.2.2.1))
  have hmM : m ≤ M := by
    have hp := (dressedSourcePointEstimate (F w).source).pointBound_pos
    have h := (le_div_iff₀ (by positivity : 0 <
      8 * m * ((dressedSourcePointEstimate (F w).source).pointBound + 1))).mp hcap
    dsimp only [M]
    rw [inv_eq_one_div, le_div_iff₀ (by positivity)]
    nlinarith only [h, mul_nonneg (mul_nonneg hs.le hm.le) hp.le]
  have hInv : ‖D.A.symm.toContinuousLinearMap‖ ≤ I := by
    rw [hAeq]
    refine (dressedSourceAdaptedCoordinateEquiv_inverse_norm_le (F w).toSmall a).trans ?_
    rw [dressedSourceAdaptedLinearLowerConstant, inv_inv]
    change 2 * (4 * m) ≤ I
    dsimp only [I]
    linarith only [hmM]
  have hLin : ‖D.A.toContinuousLinearMap‖ ≤ U := by
    rw [hAeq]
    exact ((F w).toSmall.adaptedCoordinateEquiv_norm_le a).trans
      (mul_le_mul_of_nonneg_left hmM (by norm_num))
  have hjet' (x : ℝ × ℝ) : ‖iteratedFDeriv ℝ 2 D.shell.D x‖ ≤ A := by
    rw [hSymbol]
    exact hjet w a x 2 (by norm_num)
  refine ⟨hInv, hLin, ?_⟩
  intro ν q
  refine ⟨?_, ?_, hjet' q, ?_, ?_⟩
  · rw [adaptedLinearDispersion_norm]
    have hqin : ‖q‖ ≤ I * momentumNorm (D.A q) := by
      calc
        ‖q‖ = ‖D.A.symm (D.A q)‖ := by rw [D.A.symm_apply_apply]
        _ ≤ ‖D.A.symm.toContinuousLinearMap‖ * ‖D.A q‖ :=
          D.A.symm.toContinuousLinearMap.le_opNorm _
        _ ≤ _ := mul_le_mul hInv (momentumProductNorm_le _) (norm_nonneg _) hi.le
    have hmc : c * momentumNorm q ≤ I⁻¹ * ‖q‖ := by
      calc
        _ ≤ c * (Real.sqrt 2 * ‖q‖) :=
          mul_le_mul_of_nonneg_left (momentumNorm_le_sqrt_two_mul_productNorm _) hc.le
        _ = min c₀ (I⁻¹) * ‖q‖ := by dsimp only [c]; field_simp
        _ ≤ _ := mul_le_mul_of_nonneg_right (min_le_right _ _) (norm_nonneg _)
    exact hmc.trans (by simpa only [inv_mul_cancel_left₀ hi.ne'] using
      mul_le_mul_of_nonneg_left hqin (inv_nonneg.mpr hi.le))
  · apply ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg hTwo.le hu.le)
    intro v
    change ‖linearDispersion D.shell ν v‖ ≤ B * ‖v‖
    rw [adaptedLinearDispersion_norm]
    calc
      _ ≤ Real.sqrt 2 * ‖D.A v‖ := momentumNorm_le_sqrt_two_mul_productNorm _
      _ ≤ Real.sqrt 2 * (U * ‖v‖) := mul_le_mul_of_nonneg_left
        ((D.A.toContinuousLinearMap.le_opNorm v).trans
          (mul_le_mul_of_nonneg_right hLin (norm_nonneg _))) hTwo.le
      _ = _ := by dsimp only [B]; ring
  · have ht := infrared_quadratic_taylor_bound D.shell.D_gevreyTwo.1 A hA.le hjet' (D.shell.p ν) q
    rw [D.shell.zero, sub_zero, (D.shell.hasDifferential ν).fderiv] at ht
    exact ht.trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (norm_nonneg _) (momentumProductNorm_le _) 2) hA.le)
  · intro j hχ
    let k := rgFourierProjection (D.shell.p ν + q)
    have hz := hlower w a k
    change c₀ * min (dist k (rgFourierProjection (physicalDispersionPlusCenter ((F w).physicalSetup a))))
      (dist k (rgFourierProjection (physicalDispersionMinusCenter ((F w).physicalSetup a)))) ≤ _ at hz
    rw [← hCenter.1, ← hCenter.2, lastMode_adaptedSupport_nearerCenter D j ν q hχ,
      rgDressedFourierDispersion_projection, ← hSymbol] at hz
    refine le_trans ?_ hz
    calc
      _ ≤ c * (Real.sqrt 2 * ‖q‖) :=
        mul_le_mul_of_nonneg_left (momentumNorm_le_sqrt_two_mul_productNorm _) hc.le
      _ = min c₀ (I⁻¹) * ‖q‖ := by dsimp only [c]; field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_right (min_le_left _ _) (norm_nonneg _)

/-- Two-sided deleted determinant comparison on the exact stopped pair. -/
theorem sampledDeletedDeterminant_comparison_of_scaleFloorC3
    (W : Set NormalizedLiquidWeight) (hW : IsCompact W)
    (F : W → DressedDispersionSourceExactZeroFamily) (s H : ℝ) (hs : 0 < s) (hH : 0 < H)
    (hscale : ∀ w, s ≤ (F w).s₀.val)
    (hchart : ∀ w, (F w).source.chart = (kasteleynDressedDispersionSourceDataC3 w.val.toLiquidHoneycombWeights).chart) :
    ∃ C > 0, ∃ N₀ : ℕ,
      ∀ (w : W) (a : DressedSourceParameter (F w).s₀.val (F w).bStar),
        let P := (F w).physicalSetup a
        let pPlus := rgFourierProjection (physicalDispersionPlusCenter P)
        let pMinus := rgFourierProjection (physicalDispersionMinusCenter P)
        let Dk := rgDressedFourierDispersion P
        ∀ (T : RGTorusShape), rgTorusShapeNorm T ≤ H → N₀ ≤ T.scale →
        ∀ (y : Fin 3 → ℂ) (kp km : FourierTorus),
        let B := rgKasteleynModeBasis T.basis
        let θ := rgKasteleynModeShift T y
        IsNearestRgMomentum B θ pPlus kp → IsNearestRgMomentum B θ pMinus km →
        let det := deletedDeterminant B θ Dk kp km
        let M := (T.scale : ℝ)^2 * Real.exp (rgTorusVolume T * dispersionPressure Dk)
        C⁻¹ * M ≤ ‖det‖ ∧ ‖det‖ ≤ C * M := by
  obtain ⟨c, hc, hlow⟩ := rgDressedFourierDispersion_globalLower_of_kasteleynScaleFloorC3
    W hW id F s hs hscale hchart
  obtain ⟨J, hJ, hjet⟩ := rgDressedFourierDispersion_jets_of_kasteleynScaleFloorC3 id F s hs hscale hchart
  let I := Σ w : W, DressedSourceParameter (F w).s₀.val (F w).bStar
  let P (i : I) := (F i.1).physicalSetup i.2
  have hsmooth (i : I) : ContDiff ℝ 3 (physicalDressedDispersion (P i)) := by
    obtain ⟨_, _, _, _, h, _⟩ := (F i.1).toSmall.physicalDressedDispersion_uniformGevreyTwo
    exact (h i.2).of_le (by simp)
  have hhi (i : I) := rgDressedFourierDispersion_globalUpper_of_fderivBound (P i)
    hJ.le ((hsmooth i).differentiable (by norm_num))
    (fun k => by simpa [P] using hjet i.1 i.2 k 1 (by norm_num))
    ((rgDressedFourierDispersion_zero_iff (F i.1) i.2 _).2 (Or.inl rfl))
    ((rgDressedFourierDispersion_zero_iff (F i.1) i.2 _).2 (Or.inr rfl))
  obtain ⟨C, hC, N, hdet⟩ := rgDressedDeletedDeterminant_comparison_of_commonBounds P H hH
    (show 0 < 2 * s by positivity) hc hJ.le hJ
    (fun i => rgDressedFourierDispersion_separation_of_scaleFloor (F i.1) s (hscale i.1) i.2)
    (fun i q => hlow i.1 i.2 q) hhi
    (fun i => rgDressedFourierDispersion_continuous (F i.1) i.2) hsmooth
    (fun i => hjet i.1 i.2)
  refine ⟨C, hC, N, ?_⟩
  intro w a P' pp pm Dk T hT hN y kp km B θ hp hm det M
  have h := hdet ⟨w, a⟩ (rgKasteleynModeTorus T)
    ((rgKasteleynModeTorus_shapeNorm T).trans_le hT) hN θ kp km hp hm
  dsimp only at h
  have hv : rgTorusVolume (rgKasteleynModeTorus T) = rgTorusVolume T :=
    rgKasteleynModeBasis_volume T.basis
  rw [hv] at h
  exact h

end TiltedIsing.Impl.RG.Weak51
