-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.LastModeStoppedDeterminantKasteleyn
public import TiltedIsing.Impl.Transfer.WitnessMovingCompactPlateau
import TiltedIsing.Impl.Transfer.LastModeStoppedDeterminantSupportLower
import TiltedIsing.Impl.Transfer.LastModeMovingSmoothQuadrature
import Mathlib.Tactic

/-! # Uniform stopped determinant from exact-zero chart geometry -/

public section

namespace TiltedIsing.Impl.Transfer

open RG Dimers Lozenge
open scoped ContDiff

private theorem stoppedDeterminant_minusSupport_lower_of_scaleFloor
    (F : DressedDispersionSourceExactZeroFamily) (s : ℝ) (hs : 0 < s) (hsF : s ≤ F.s₀.1)
    (z : DressedSourceParameter F.s₀.1 F.bStar) (q : ℝ × ℝ)
    (hcut : physicalDispersionAdaptedCutoff (F.physicalSetup z) q ≠ 0) :
    s * momentumNorm q ≤
      ‖physicalDressedDispersion (F.physicalSetup z) (physicalDispersionMinusCenter (F.physicalSetup z) + q)‖ := by
  let P := F.physicalSetup z
  have hnorm : momentumNorm (-q) = momentumNorm q := by
    simp [momentumNorm]
  have hlin : physicalDispersionCoordinateMap P (-q) = -physicalDispersionCoordinateMap P q := by
    change ((physicalDispersionLinearPlus P (-q)).re, (physicalDispersionLinearPlus P (-q)).im) = _
    rw [← physicalDispersionLinearPlusCLM_apply, map_neg, physicalDispersionLinearPlusCLM_apply]
    simp [physicalDispersionCoordinateMap]
  have heven : physicalDispersionAdaptedCutoff P (-q) = physicalDispersionAdaptedCutoff P q := by
    unfold physicalDispersionAdaptedCutoff
    rw [hlin]
    apply P.chiRadial
    simp [momentumNorm, neg_div]
  have h := rgDressedDispersion_plusSupport_lower_of_scaleFloor F s hs hsF z (-q)
    (fun hzero => hcut (heven.symm.trans hzero))
  have hcenter : physicalDispersionMinusCenter P = -physicalDispersionPlusCenter P := by
    simp [physicalDispersionMinusCenter, physicalDispersionPlusCenter, physicalDispersionPoint]
  have hconj := dressedDispersionSourceFamily_dressedConjugation F.toSmall.toSourceFamily z
    (physicalDispersionMinusCenter P + q)
  change physicalDressedDispersion P (-(physicalDispersionMinusCenter P + q)) =
    star (physicalDressedDispersion P (physicalDispersionMinusCenter P + q)) at hconj
  rw [show -(physicalDispersionMinusCenter P + q) = physicalDispersionPlusCenter P + (-q) by
    rw [neg_add, hcenter, neg_neg]] at hconj
  rw [hnorm, hconj, norm_star] at h
  exact h

/-- A shared outer-scale floor gives a uniform lower bound by distance
to the two moving zeros on the entire Fourier torus. Inside either
support use the exact-zero curvature and transition estimates. Outside
both supports the original symbol lies above a common bare sublevel
(Lemma 5.26 [`lem:dressed-dispersion-family`]; the proof of Lemma 5.26 [`lem:dressed-dispersion-family`], and the proof of Lemma 5.38 [`lem:deleted-determinant-comparison`]). -/
theorem rgDressedFourierDispersion_globalLower_of_kasteleynScaleFloor
    {I : Type*} (K : Set NormalizedLiquidWeight) (hK : IsCompact K) (w : I → K)
    (F : I → DressedDispersionSourceExactZeroFamily) (s : ℝ) (hs : 0 < s)
    (hscale : ∀ i, s ≤ (F i).s₀.1)
    (hchart : ∀ i, (F i).source.chart = kasteleynFamilyChart (w i).val.toLiquidHoneycombWeights) :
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
        simpa only [hchart i, kasteleynFamilyChart] using kasteleynBareDispersion_plane v x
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
        simp [v, hchart i, kasteleynFamilyChart, kasteleynFamilyPoint, physicalPlaneToComplex, Complex.equivRealProd]
      have hminus : Complex.equivRealProd ((F i).source.chart.p 1) = liquidRootMinus v := by
        simp [v, hchart i, kasteleynFamilyChart, kasteleynFamilyPoint, physicalPlaneToComplex, Complex.equivRealProd]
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

/-- The physical dispersion jets have a common bound over the normalized
Kasteleyn charts with a common positive outer-scale floor
(the proof of Lemma 5.38 [`lem:deleted-determinant-comparison`]). -/
theorem rgDressedFourierDispersion_jets_of_kasteleynScaleFloor
    {I : Type*} {K : Set NormalizedLiquidWeight} (w : I → K)
    (F : I → DressedDispersionSourceExactZeroFamily) (s : ℝ) (hs : 0 < s)
    (hscale : ∀ i, s ≤ (F i).s₀.1)
    (hchart : ∀ i, (F i).source.chart = kasteleynFamilyChart (w i).val.toLiquidHoneycombWeights) :
    ∃ J > 0, ∀ i (z : DressedSourceParameter (F i).s₀.1 (F i).bStar) k (j : ℕ), j ≤ 3 →
      ‖iteratedFDeriv ℝ j (physicalDressedDispersion ((F i).physicalSetup z)) k‖ ≤ J :=
  rgDressedFourierDispersion_jets_of_scaleFloor_and_bareJets
    F s hs hscale honeycombShellCutoff honeycombShellCutoff_gevreyTwo
    (fun i => by simp [hchart i, kasteleynFamilyChart]) 3 (by norm_num) (fun i z n k _ => by
      have hf : ((F i).physicalSetup z).mu = kasteleynSymbol (w i).val.toLiquidHoneycombWeights := by
        funext x
        change (F i).source.chart.D.μ (physicalPlaneToComplex x) = _
        simpa only [hchart i, kasteleynFamilyChart] using
          kasteleynBareDispersion_plane (w i).val.toLiquidHoneycombWeights x
      rw [hf]
      exact lastMode_kasteleynSymbol_iteratedFDeriv_le_three _ n k)

/-- The same two-sided bound applies to the actual stopped pair for
every exact-zero member in the compact Kasteleyn chart family. The common
outer-scale floor precedes the matched member, torus and twist
(Lemma 5.38 [`lem:deleted-determinant-comparison`]). -/
theorem lastMode_stoppedDeletedDeterminant_comparison_of_kasteleynScaleFloor
    {I : Type*} (K : Set NormalizedLiquidWeight) (hK : IsCompact K) (w : I → K)
    (F : I → DressedDispersionSourceExactZeroFamily) (s H : ℝ) (hs : 0 < s) (hH : 0 < H)
    (hscale : ∀ i, s ≤ (F i).s₀.1)
    (hchart : ∀ i, (F i).source.chart = kasteleynFamilyChart (w i).val.toLiquidHoneycombWeights) :
    ∃ C > 0, ∃ N₀ : ℕ,
      ∀ i (z : DressedSourceParameter (F i).s₀.1 (F i).bStar)
        {β δ : ℝ} {Dk : FourierTorus → ℂ}
        (M : LastModeMatchedDispersion β (w i).val.toLiquidHoneycombWeights Dk δ),
        M.physical = (F i).physicalSetup z →
        ∀ {T : RGTorusShape} {y : Fin 3 → ℂ} (S : LastModeMovingCoordinates T y),
          rgTorusShapeNorm T ≤ H → N₀ ≤ T.scale →
          (∀ flavor, IsNearestRgMomentum (rgKasteleynModeBasis T.basis) (rgKasteleynModeShift T y)
            (rgFourierProjection (M.infrared.shell.p flavor)) (S.mode flavor)) →
          let Dt := deletedDeterminant (rgKasteleynModeBasis T.basis) (rgKasteleynModeShift T y)
            Dk (S.mode 0) (S.mode 1)
          let W := (T.scale : ℝ) ^ 2 * Real.exp (rgTorusVolume T * dispersionPressure Dk)
          C⁻¹ * W ≤ ‖Dt‖ ∧ ‖Dt‖ ≤ C * W := by
  obtain ⟨c, hc, hlow⟩ := rgDressedFourierDispersion_globalLower_of_kasteleynScaleFloor
    K hK w F s hs hscale hchart
  obtain ⟨J, hJ, hjet⟩ := rgDressedFourierDispersion_jets_of_kasteleynScaleFloor w F s hs hscale hchart
  have hsmooth i z : ContDiff ℝ 3 (physicalDressedDispersion ((F i).physicalSetup z)) := by
    obtain ⟨_, _, _, _, h, _⟩ := (F i).toSmall.physicalDressedDispersion_uniformGevreyTwo
    exact (h z).of_le (by simp)
  obtain ⟨C, hC, N₀, hdet⟩ := lastMode_stoppedDeletedDeterminant_comparison_of_commonBounds
    F H hH (show 0 < 2 * s by positivity) hc hJ
    (fun i z => rgDressedFourierDispersion_separation_of_scaleFloor (F i) s (hscale i) z)
    hlow hsmooth hjet
  refine ⟨C, hC, N₀, ?_⟩
  intro i z β δ Dk M hP T y S hshape hN hnear
  exact hdet i z M hP S hshape hN hnear

end TiltedIsing.Impl.Transfer
