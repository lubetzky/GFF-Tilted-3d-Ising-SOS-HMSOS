-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.V2.AffineAverage
import TiltedIsing.Impl.RG.HeightCovarianceGlue
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic

public section

namespace TiltedIsing.V2

open MeasureTheory Set
open TiltedIsing.Impl.Height TiltedIsing.Impl.Lozenge
open TiltedIsing.Impl.RG TiltedIsing.Impl.Transfer

local notation "Plane" => EuclideanSpace ℝ (Fin 2)
local notation "e" => coordinateChangeEuclideanProductMeasurableEquiv

private theorem coordinateChangeRescale_eq_inv_smul (k : ℝ) (t : DiagonalPoint) :
    coordinateChangeRescale k t = k⁻¹ • t := by
  ext <;> simp [coordinateChangeRescale, div_eq_mul_inv, mul_comm]

private theorem diagonalProduct_finrank : Module.finrank ℝ DiagonalPoint = 2 := by
  change Module.finrank ℝ (ℝ × ℝ) = 2
  rw [Module.finrank_prod, Module.finrank_self]

/-- Pairing the surface in the frozen Euclidean coordinates amounts to scaling its argument. -/
theorem affinePairingV2_1_eq_integral
    (ν : StationaryErgodicLozengeLaw) (k : ℕ+) (f : Plane → ℝ)
    (M : PlaneHoneycombMatching) :
    affinePairingV2_1 ν k f M =
      ∫ u : Plane, quantitativeCoordinateChangeG ν M ((k : ℝ) • e u) * f u := by
  let g : DiagonalPoint → ℝ := fun t =>
    quantitativeCoordinateChangeG ν M ((k : ℝ) • t) * f ((e).symm t)
  have hk : (0 : ℝ) < k := by exact_mod_cast k.pos
  have hscale (t : DiagonalPoint) :
      quantitativeCoordinateChangeG ν M t * f ((e).symm (coordinateChangeRescale k t)) =
        g ((k : ℝ)⁻¹ • t) := by
    rw [coordinateChangeRescale_eq_inv_smul]
    simp only [g, smul_smul, mul_inv_cancel₀ hk.ne', one_smul]
  unfold affinePairingV2_1 hmsosDiagonalSurfaceInterpolationPairing
  simp only [Function.comp_apply, hscale]
  rw [Measure.integral_comp_inv_smul volume g, diagonalProduct_finrank, smul_eq_mul,
    abs_of_nonneg (sq_nonneg _)]
  rw [← mul_assoc, ← mul_pow, inv_mul_cancel₀ hk.ne', one_pow, one_mul]
  simpa [g] using (coordinateChangeEuclideanProduct_measurePreserving.integral_comp' g).symm

/-- The average of the backward diagonal translates of a test at mesh size (1/k). -/
@[expose] noncomputable def affineTranslateAverageV2_1
    (k : ℕ+) (f : Plane → ℝ) (u : Plane) : ℝ :=
  ∫ r in (0 : ℝ)..1, f ((e).symm (e u - (r / (k : ℝ), r / (k : ℝ))))

private theorem centered_affineCellHeightV2_1
    (ν : StationaryErgodicLozengeLaw) (k : ℕ+) (M : PlaneHoneycombMatching) (u : Plane) :
    affineCellHeightV2_1 ν M ((k : ℝ) • e u) =
      coefficientRgCenteredHeight (hmsosDiagonalHeightLaw ν) (heightSpectralCellSite k u)
        (matchingHeight M) := by
  have hcoord : e u = (u 0, u 1) := rfl
  rw [hcoord]
  have hsite : (⌊(((k : ℝ) • (u 0, u 1)) : DiagonalPoint).1⌋,
      ⌊(((k : ℝ) • (u 0, u 1)) : DiagonalPoint).2⌋) = heightSpectralCellSite k u := by
    simp [heightSpectralCellSite, smul_eq_mul, mul_comm]
  unfold affineCellHeightV2_1
  rw [hsite, quantitativeCoordinateChangeG_lattice_centered, coefficientRgCenteredHeight,
    hmsosDiagonalHeightLaw_integral]

/-- A diagonal translate of the cell field moves to the test under the pairing integral. -/
theorem affinePairingV2_1_eq_testPairing_translateAverage_of_integrable
    (ν : StationaryErgodicLozengeLaw) (k : ℕ+) (f : Plane → ℝ)
    (M : PlaneHoneycombMatching)
    (hF : Integrable (fun p : DiagonalPoint × ℝ =>
      affineCellHeightV2_1 ν M ((k : ℝ) • (p.1 + (p.2 / (k : ℝ), p.2 / (k : ℝ)))) *
        f ((e).symm p.1)) (volume.prod (volume.restrict (Ioc 0 1))))
    (hB : Integrable (fun p : DiagonalPoint × ℝ =>
      affineCellHeightV2_1 ν M ((k : ℝ) • p.1) *
        f ((e).symm (p.1 - (p.2 / (k : ℝ), p.2 / (k : ℝ)))))
      (volume.prod (volume.restrict (Ioc 0 1)))) :
    affinePairingV2_1 ν k f M =
      testPairing (hmsosDiagonalHeightLaw ν : Measure _) k (affineTranslateAverageV2_1 k f)
        (matchingHeight M) := by
  let Δ (r : ℝ) : DiagonalPoint := (r / (k : ℝ), r / (k : ℝ))
  let C (t : DiagonalPoint) : ℝ := affineCellHeightV2_1 ν M ((k : ℝ) • t)
  let F (t : DiagonalPoint) : ℝ := f ((e).symm t)
  let G (t : DiagonalPoint) : ℝ := ∫ r in Ioc (0 : ℝ) 1, F (t - Δ r)
  have hk : (k : ℝ) ≠ 0 := by exact_mod_cast k.ne_zero
  have hs (t : DiagonalPoint) (r : ℝ) :
      (k : ℝ) • (t + Δ r) = (k : ℝ) • t + (r, r) := by
    rw [smul_add]
    congr 1
    ext <;> simp [Δ, smul_eq_mul, div_eq_mul_inv, mul_left_comm, hk]
  have hG (u : Plane) : G (e u) = affineTranslateAverageV2_1 k f u := by
    rw [affineTranslateAverageV2_1, intervalIntegral.integral_of_le zero_le_one]
  have hstart : affinePairingV2_1 ν k f M =
      ∫ t : DiagonalPoint, quantitativeCoordinateChangeG ν M ((k : ℝ) • t) * F t := by
    rw [affinePairingV2_1_eq_integral]
    simpa [F] using coordinateChangeEuclideanProduct_measurePreserving.integral_comp'
      (fun t => quantitativeCoordinateChangeG ν M ((k : ℝ) • t) * F t)
  have hforward (t : DiagonalPoint) :
      quantitativeCoordinateChangeG ν M ((k : ℝ) • t) * F t =
        ∫ r in Ioc (0 : ℝ) 1, C (t + Δ r) * F t := by
    rw [quantitativeCoordinateChangeG_eq_diagonalAverageV2_1,
      intervalIntegral.integral_of_le zero_le_one, ← integral_mul_const]
    simp only [C, hs]
  have hshift (r : ℝ) :
      (∫ t : DiagonalPoint, C (t + Δ r) * F t) =
        ∫ t : DiagonalPoint, C t * F (t - Δ r) := by
    let tr := MeasurableEquiv.addRight (Δ r)
    have htr : MeasurePreserving tr volume volume := measurePreserving_add_right volume (Δ r)
    simpa [tr] using htr.integral_comp' (fun t => C t * F (t - Δ r))
  have hint : Integrable (fun t => C t * G t) := by
    convert hB.integral_prod_left using 1
    funext t
    exact (integral_const_mul (C t) (fun r => F (t - Δ r))).symm
  calc
    affinePairingV2_1 ν k f M = ∫ t : DiagonalPoint, C t * G t := by
      rw [hstart]
      simp_rw [hforward]
      rw [integral_integral_swap hF]
      simp_rw [hshift]
      rw [← integral_integral_swap hB]
      simp_rw [G, ← integral_const_mul]
    _ = ∫ u : Plane, C (e u) * affineTranslateAverageV2_1 k f u := by
      simpa only [hG] using
        (coordinateChangeEuclideanProduct_measurePreserving.integral_comp'
          (fun t => C t * G t)).symm
    _ = _ := by
      have hI := coordinateChangeEuclideanProduct_measurePreserving.integrable_comp_of_integrable hint
      change Integrable (fun u : Plane => C (e u) * G (e u)) at hI
      simp only [C, hG, centered_affineCellHeightV2_1] at hI
      simp only [C, centered_affineCellHeightV2_1]
      simpa only [testPairing, smul_eq_mul, coefficientRgCenteredHeight,
        heightTestCell_eq_hmsosTestCell, hmsosTestCell] using integral_heightSpectralCellSite k
        (affineTranslateAverageV2_1 k f)
        (fun x => coefficientRgCenteredHeight (hmsosDiagonalHeightLaw ν) x (matchingHeight M))
        (by simpa only [smul_eq_mul] using hI)

end TiltedIsing.V2

end
