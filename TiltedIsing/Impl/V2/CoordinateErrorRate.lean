-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.QuantitativeCoordinateChangePalmMoment
import all TiltedIsing.Impl.Transfer.QuantitativeCoordinateChangePalmMoment
public import TiltedIsing.Impl.Transfer.QuantitativeCoordinateChangeCenteringSource
import TiltedIsing.Impl.Transfer.QuantitativeCoordinateErrorNode

/-! # Quantitative Palm and shared coordinate-change estimates -/

public section

namespace TiltedIsing.Impl.Transfer

open MeasureTheory
open TiltedIsing.Impl.Lozenge

/-- The normalized Palm tail of localized square energy, using the logarithmic pointwise
moment in the proof of Proposition 6.6 [`prop:physical-height-transfer`]. -/
theorem coordinateChangeLocalizedHeightEnergy_palm_log_tail
    (L : StationaryErgodicLozengeLaw) (hvar : HmsosDiagonalHeightSecondMoment L) :
    ∃ C' : ℝ, 0 ≤ C' ∧ ∀ R u : ℝ, 0 ≤ R → 0 < u →
      (L.measure.restrict coordinateChangePalmRootEvent).real
        {M | u ≤ coordinateChangeLocalizedHeightEnergy L R M} /
        lozengeOrientationDensity L 2 ≤ 4 * C' * R ^ 2 * Real.log (2 + 2 * R) / u := by
  let : IsProbabilityMeasure L.measure := L.probability
  obtain ⟨_, C', _, hC', _, _, hPalm, _⟩ := lem_diagonal_height_second_moment L hvar
  refine ⟨C', hC', ?_⟩
  intro R u hR hu
  let μ := L.measure.restrict coordinateChangePalmRootEvent
  let ν := volume.restrict (Metric.closedBall (0 : DiagonalPoint) R)
  let f : DiagonalPoint × PlaneHoneycombMatching → ℝ :=
    fun p => |coordinateChangeCenteredHeight L p.2 p.1| ^ 2
  let ρ := lozengeOrientationDensity L 2
  let c := ρ * C' * Real.log (2 + 2 * R)
  have hρ : 0 < ρ := L.density_positive 2
  have hc : 0 ≤ c :=
    mul_nonneg (mul_nonneg hρ.le hC') (Real.log_nonneg (by linarith))
  let : IsFiniteMeasure ν :=
    ⟨by rw [Measure.restrict_apply_univ]; exact (isCompact_closedBall _ _).measure_lt_top⟩
  have hf : Integrable f (ν.prod μ) :=
    coordinateChangeCenteredHeight_sq_integrableOnFiniteProduct L R hR μ
  have henergy : Integrable (coordinateChangeLocalizedHeightEnergy L R) μ := by
    change Integrable (fun M => ∫ t, coordinateChangeCenteredHeight L M t ^ 2 ∂ν) μ
    have hswap : Integrable (fun p : PlaneHoneycombMatching × DiagonalPoint =>
        |coordinateChangeCenteredHeight L p.1 p.2| ^ 2) (μ.prod ν) := hf.swap
    simpa only [sq_abs] using hswap.integral_prod_left
  have hpoint (t : DiagonalPoint) (ht : t ∈ Metric.closedBall (0 : DiagonalPoint) R) :
      (∫ M, f (t, M) ∂μ) ≤ c := by
    have htlength : coordinateLength t ≤ 2 * R := by
      have h := Metric.mem_closedBall.mp ht
      simp only [dist_zero_right, Prod.norm_def, Real.norm_eq_abs, max_le_iff] at h
      unfold coordinateLength
      linarith [h.1, h.2]
    have hlog : Real.log (2 + coordinateLength t) ≤ Real.log (2 + 2 * R) :=
      Real.log_le_log (by unfold coordinateLength; positivity) (by linarith)
    have hnormalized : (∫ M, f (t, M) ∂μ) / ρ = coordinateChangePalmGSecondMoment L t := by
      simp [f, μ, ρ, coordinateChangePalmGSecondMoment, coordinateChangeCenteredHeight,
        quantitativeCoordinateChangeG, coordinateChangeAlpha]
    calc
      _ ≤ coordinateChangePalmGSecondMoment L t * ρ := (div_le_iff₀ hρ).mp hnormalized.le
      _ ≤ (C' * Real.log (2 + 2 * R)) * ρ :=
        mul_le_mul_of_nonneg_right ((hPalm t).trans (mul_le_mul_of_nonneg_left hlog hC')) hρ.le
      _ = c := by dsimp [c]; ring
  have hmean : (∫ M, coordinateChangeLocalizedHeightEnergy L R M ∂μ) ≤
      c * (4 * R ^ 2) := by
    calc
      _ = ∫ p, f p ∂(ν.prod μ) := by
        simpa [f, coordinateChangeLocalizedHeightEnergy, ν] using (integral_prod_symm f hf).symm
      _ = ∫ t, ∫ M, f (t, M) ∂μ ∂ν := integral_prod f hf
      _ ≤ ∫ _t : DiagonalPoint, c ∂ν := by
        refine integral_mono_ae hf.integral_prod_left (integrable_const _) ?_
        filter_upwards [ae_restrict_mem (μ := volume) measurableSet_closedBall] with t ht
        exact hpoint t ht
      _ = c * ν.real Set.univ := by rw [integral_const, smul_eq_mul, mul_comm]
      _ ≤ c * (4 * R ^ 2) :=
        mul_le_mul_of_nonneg_left (coordinateChangeDiagonalBall_volume_real_le R hR) hc
  have hscaled : Integrable (fun M => coordinateChangeLocalizedHeightEnergy L R M / u) μ :=
    henergy.div_const u
  have hmarkov := hscaled.measure_le_integral
    (Filter.Eventually.of_forall fun M => div_nonneg (integral_nonneg fun _ => sq_nonneg _) hu.le)
    (s := {M | u ≤ coordinateChangeLocalizedHeightEnergy L R M})
    (fun M hM => (le_div_iff₀ hu).2 (by simpa using hM))
  rw [integral_div] at hmarkov
  have hbound := hmarkov.trans
    (ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right hmean hu.le))
  have hreal := ENNReal.toReal_mono ENNReal.ofReal_ne_top hbound
  rw [ENNReal.toReal_ofReal (div_nonneg (by positivity) hu.le)] at hreal
  calc
    _ ≤ (c * (4 * R ^ 2) / u) / ρ := div_le_div_of_nonneg_right hreal hρ.le
    _ = _ := by dsimp [c]; field_simp [hρ.ne', hu.ne']

/-- On a shared localization event, the centered error is bounded simultaneously for all
unit-Lipschitz zero-total tests supported in the fixed compact set (the proof of Proposition 6.6 [`prop:physical-height-transfer`]). -/
theorem coordinateChangeCenteredError_le_of_sharedLocalization
    (L : StationaryErgodicLozengeLaw) (K : Set DiagonalPoint) (hK : IsCompact K) :
    ∃ B : ℝ, 0 ≤ B ∧
      ∀ (M : PlaneHoneycombMatching) (k : ℕ+) (C : ℝ), 0 ≤ C →
        M ∈ physicalPalmSection →
        coordinateChangeSharedLocalizationEvent L M K (k : ℝ) (C * (k : ℝ)) →
        ∀ F : DiagonalPoint → ℝ,
          HasCompactSupport F → (∫ x, F x = 0) →
          (∀ x, x ∉ K → F x = 0) → LipschitzWith 1 F →
          |TiltedIsing.testPairing (coordinateChangePalmReferenceHeightMeasure L) k
              (coordinateChangeProductTest F) (physicalPalmReferenceHeight M) -
            coordinateChangeReferenceIntegral M (coordinateChangeAlpha L) F (k : ℝ)| ≤
            (B + coordinateChangeLocalizedHeightEnergy L (C * (k : ℝ)) M / (k : ℝ) ^ 2) /
              (k : ℝ) := by
  obtain ⟨R, hcenter⟩ := st_cc_center_of_continuous L K hK 1 zero_le_one
  let B :=
    (|lozengeOrientationDensity L 0 / lozengeOrientationDensity L 2| +
      |lozengeOrientationDensity L 1 / lozengeOrientationDensity L 2|) *
        (1 / 2) * ((2 * R + 3 : ℕ) : ℝ) ^ 2
  refine ⟨B, by dsimp [B]; positivity, ?_⟩
  intro M k C hC hM hshared F hcompact hzero hsupport hLip
  have hk : 0 < (k : ℝ) := by exact_mod_cast k.pos
  have hLip' (x y : DiagonalPoint) :
      |F x - F y| ≤ 1 * max |x.1 - y.1| |x.2 - y.2| := by
    simpa [Real.dist_eq, Prod.dist_eq] using hLip.dist_le_mul x y
  have hlocal := coordinateChangeSharedLocalizationEvent_implies_testEvent
    L M K (k : ℝ) (C * (k : ℝ)) F hsupport hshared
  have herr := eq_coordinate_error_second_moment_of_continuous
    L M hM F (k : ℝ) 1 C hLip.continuous hcompact hzero hk zero_le_one hC hLip' hlocal
  have hcent := hcenter M F hLip.continuous hcompact hzero hsupport hLip' k
  let physical := TiltedIsing.testPairing (coordinateChangePalmReferenceHeightMeasure L) k
    (coordinateChangeProductTest F) (physicalPalmReferenceHeight M)
  let base := coordinateChangePhysicalBaseIntegral M (coordinateChangeAlpha L) F (k : ℝ)
  let diagonal := coordinateChangeReferenceIntegral M (coordinateChangeAlpha L) F (k : ℝ)
  change |physical - diagonal| ≤ _
  calc
    _ = |(physical - base) + (base - diagonal)| := by ring_nf
    _ ≤ |physical - base| + |base - diagonal| := abs_add_le _ _
    _ ≤ B / (k : ℝ) + (1 / (k : ℝ) ^ 3) *
        coordinateChangeLocalizedHeightEnergy L (C * (k : ℝ)) M :=
      add_le_add (by simpa [B, physical, base, abs_sub_comm] using hcent)
        (by simpa [coordinateChangeLocalizedHeightEnergy, base, diagonal] using herr)
    _ = _ := by field_simp

end TiltedIsing.Impl.Transfer
