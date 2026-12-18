-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.HeightCovarianceGlue
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorHeightCovarianceStatement
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorHeightMoment
import TiltedIsing.Impl.Transfer.HmsosSchwartzCellCovariance
import TiltedIsing.Impl.Transfer.HmsosLeafFullFieldTightness
import TiltedIsing.Impl.Transfer.HmsosMilestoneBLeaves
import Mathlib.Tactic

/-!
# The height covariance statement from the scalar spectral density

`Packet8HeightCovarianceAt` (the four clauses of the joint-law statement) from the scalar spectral
density `CenteredHeightScalarSpectralDensity` of the integer diagonal height law, and, composed with
the glue file, from an edge spectral density and its low-momentum expansion. The second-moment
clause is derived from the lattice logarithmic variance via the 
`packet8HeightSecondMoment_of_logarithmicVariance`.
-/

@[expose] public section

namespace TiltedIsing.Impl.RG

open Lozenge Transfer TiltedIsing.Impl.Height MeasureTheory Filter Topology
open scoped SchwartzMap

noncomputable section

local notation "Plane" => HeightTestPlane

/-- The second moment of the centered coefficient height at a lattice point is the second moment
of the coordinate-change height at that point. -/
theorem integral_sq_centeredHeight_eq (ν : StationaryErgodicLozengeLaw) (x : ℤ × ℤ) :
    ∫ h, (coefficientRgCenteredHeight (hmsosDiagonalHeightLaw ν) x h) ^ 2
        ∂(hmsosDiagonalHeightLaw ν : Measure (ℤ × ℤ → ℤ)) =
      coordinateChangeGSecondMoment ν (diagonalPointOfHexCoord x) := by
  have hm : Measurable (fun h : ℤ × ℤ → ℤ => (coefficientRgCenteredHeight
      (hmsosDiagonalHeightLaw ν) x h) ^ 2) := by
    unfold coefficientRgCenteredHeight
    exact ((Measurable.of_discrete.comp (measurable_pi_apply _)).sub measurable_const).pow_const 2
  rw [hmsosDiagonalHeightLaw_toMeasure,
    integral_map measurable_matchingHeightField.aemeasurable hm.aestronglyMeasurable]
  unfold coordinateChangeGSecondMoment
  refine integral_congr_ae (ae_of_all _ fun M => ?_)
  beta_reduce
  rw [quantitativeCoordinateChangeG_lattice_centered, sq_abs]
  unfold coefficientRgCenteredHeight
  rw [hmsosDiagonalHeightLaw_integral]

/-- Coordinates `(u₁, u₂) ↦ (u₁, u₂)` from `ℝ × ℝ` to the Euclidean plane. -/
private def pairToPlane : (ℝ × ℝ) ≃ₗ[ℝ] Plane :=
  (LinearEquiv.finTwoArrow ℝ ℝ).symm.trans (WithLp.linearEquiv 2 ℝ (Fin 2 → ℝ)).symm

private theorem pairToPlane_apply (u : ℝ × ℝ) : pairToPlane u = WithLp.toLp 2 ![u.1, u.2] := rfl

/-- The lattice logarithmic variance (`CoefficientRgLogHeightVariance`) with positive amplitude
gives the second-moment bound of `HmsosDiagonalHeightSecondMoment`. -/
theorem hmsosDiagonalHeightSecondMoment_of_logHeightVariance (ν : StationaryErgodicLozengeLaw)
    {a : ℝ} {AD Ld : Plane ≃ₗ[ℝ] Plane} (ha : 0 < a)
    (hvar : CoefficientRgLogHeightVariance (hmsosDiagonalHeightLaw ν) a AD Ld) :
    HmsosDiagonalHeightSecondMoment ν := by
  obtain ⟨C, hC, hx⟩ := hvar
  have hdet : LinearMap.det AD.toLinearMap ≠ 0 := by
    have := LinearEquiv.isUnit_det' AD
    exact this.ne_zero
  have hdetpos : 0 < |LinearMap.det AD.toLinearMap| := abs_pos.2 hdet
  set c : ℝ := a / (Real.pi * |LinearMap.det AD.toLinearMap|) with hc
  have hc0 : 0 < c := by positivity
  let iT : DiagonalPoint ≃L[ℝ] DiagonalPoint :=
    (pairToPlane.trans (Ld.trans pairToPlane.symm)).toContinuousLinearEquiv
  refine packet8HeightSecondMoment_of_logarithmicVariance ν
    ⟨a, |LinearMap.det AD.toLinearMap|, iT, C + c, ha, hdetpos, by positivity, fun x => ?_⟩
  obtain ⟨-, hb⟩ := hx x
  rw [integral_sq_centeredHeight_eq] at hb
  set v : Plane := Ld (WithLp.toLp 2 (fun i => if i = 0 then (x.1 : ℝ) else (x.2 : ℝ))) with hv
  have hpt : (WithLp.toLp 2 (fun i : Fin 2 => if i = 0 then (x.1 : ℝ) else (x.2 : ℝ)) : Plane) =
      pairToPlane (diagonalPointOfHexCoord x) := by
    rw [pairToPlane_apply]
    ext i; fin_cases i <;> simp [diagonalPointOfHexCoord]
  have hiT : iT (diagonalPointOfHexCoord x) = pairToPlane.symm v := by
    simp only [iT, hv, hpt]; rfl
  set s : ℝ := ‖iT (diagonalPointOfHexCoord x)‖ with hs
  set t : ℝ := ‖v‖ with ht
  have hs0 : 0 ≤ s := norm_nonneg _
  have hv0 : pairToPlane.symm v = (v 0, v 1) := by
    apply Prod.ext <;> simp [pairToPlane, LinearEquiv.finTwoArrow]
  have hsv : s = max |v 0| |v 1| := by
    rw [hs, hiT, hv0, Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs]
  have hst : s ≤ t := by
    rw [hsv]
    exact max_le (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le v 0)
      (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le v 1)
  have hts : t ≤ 2 * s := by
    have h0 : |v 0| ≤ s := hsv ▸ le_max_left _ _
    have h1 : |v 1| ≤ s := hsv ▸ le_max_right _ _
    rw [ht, EuclideanSpace.norm_eq, Real.sqrt_le_left (by positivity)]
    simp only [Fin.sum_univ_two, Real.norm_eq_abs, sq_abs]
    nlinarith [abs_nonneg (v 0), abs_nonneg (v 1), sq_abs (v 0), sq_abs (v 1),
      mul_self_le_mul_self (abs_nonneg (v 0)) h0, mul_self_le_mul_self (abs_nonneg (v 1)) h1]
  have hl1 : Real.log (2 + s) ≤ Real.log (2 + t) :=
    Real.log_le_log (by positivity) (by linarith)
  have hl2 : Real.log (2 + t) ≤ Real.log 2 + Real.log (2 + s) := by
    rw [← Real.log_mul (by norm_num) (by positivity)]
    exact Real.log_le_log (by positivity) (by nlinarith)
  have hlog2 : Real.log 2 ≤ 1 := by
    have := Real.log_two_lt_d9; linarith
  rw [abs_le] at hb ⊢
  have e1 : c * Real.log (2 + s) ≤ c * Real.log (2 + t) := mul_le_mul_of_nonneg_left hl1 hc0.le
  have e2 : c * Real.log (2 + t) ≤ c * (Real.log 2 + Real.log (2 + s)) :=
    mul_le_mul_of_nonneg_left hl2 hc0.le
  have e3 : c * Real.log 2 ≤ c := by nlinarith
  constructor <;> nlinarith [hb.1, hb.2]

/-- **D1.** The four clauses (`Packet8HeightCovarianceAt`) from the scalar spectral density of
the integer diagonal height law of `ν` at the dispersion `AD`. -/
theorem packet8HeightCovarianceAt_of_scalarSpectralDensity (ν : StationaryErgodicLozengeLaw)
    {d : Plane → ℝ} {a : ℝ} {AD : Plane ≃ₗ[ℝ] Plane}
    (hs : CenteredHeightScalarSpectralDensity (hmsosDiagonalHeightLaw ν) d a AD) :
    Packet8HeightCovarianceAt ν AD := by
  obtain ⟨Ld, hLd, hlog, hcov, -⟩ :=
    hmsosDiagonalHeightMomentsAndExhaustionTightness_of_scalarSpectralDensity ν hs
  have hmom := hmsosDiagonalHeightSecondMoment_of_logHeightVariance ν hs.amplitude_pos hlog
  obtain ⟨d', hm, -, hs'⟩ := exists_borel_scalarSpectralDensity_of_scalarSpectralDensity hs
  refine ⟨a, Ld, hcov, hlog, ?_, hmom⟩
  intro F G hF hG
  refine ⟨fun k => ?_,
    schwartzCellTestCovariance_tendsto_fourier_of_scalarSpectralDensity hs F G hF hG⟩
  have h1 := (schwartzCellTestVariance_of_measurable_scalarSpectralDensity hs' hm k F hF).1
  have h2 := (schwartzCellTestVariance_of_measurable_scalarSpectralDensity hs' hm k G hG).1
  exact h1.integrable_mul h2

/-- **T1 from T4.** The clause for `ν` at the dispersion `AD` from the bulk response data, the
edge spectral density, and the low-momentum expansion `EdgeSpectralExpansion` (the one named
input). -/
theorem packet8HeightCovarianceAt_of_edgeExpansion {ν : StationaryErgodicLozengeLaw}
    (B : CoefficientRgBulkSourceResponseData ν)
    {F : Fin 3 → Fin 3 → UnitAddTorus (Fin 2) → ℂ} (hF : EdgeSpectralDensity ν F)
    (AD : Plane ≃ₗ[ℝ] Plane)
    (hexp : EdgeSpectralExpansion (fun p r s => F r s (momentumTorusPoint p)) AD) :
    Packet8HeightCovarianceAt ν AD := by
  obtain ⟨d, a, hs⟩ := hmsosDiagonalHeightScalarSpectralDensity_of_edgeExpansion B hF AD hexp
  exact packet8HeightCovarianceAt_of_scalarSpectralDensity ν hs

end

end TiltedIsing.Impl.RG
