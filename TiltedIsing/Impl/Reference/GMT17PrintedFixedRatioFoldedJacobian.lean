-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PrintedFixedRatioTaylorMatchingLine
public import TiltedIsing.Impl.RG.CriticalFlowFixedDispersionStatement
public import TiltedIsing.Impl.RG.CoefficientRgReferenceWickRoutedSpectrum
import all TiltedIsing.Impl.Reference.GMT17NativeChartSampler
import TiltedIsing.Impl.Reference.GMT17NativeChartScaleIndependence
import TiltedIsing.Impl.RG.ReferenceLatticeGMT20Bridge
import Mathlib.Tactic

/-! # Linear change of variables from cell to physical Taylor momenta -/

public section

namespace TiltedIsing.Impl.Reference.GMT17Printed

open GMT17Native TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Packet3

/-- The signed cell Fourier coordinate gives the common native
relative momentum. The inverse uses the two checkerboard generators. -/
@[expose] noncomputable def foldedCellToNativeMomentum : (ℝ × ℝ) ≃ₗ[ℝ] (ℝ × ℝ) where
  toFun q := -chartCellMomentum q
  invFun p := (-(p.1 + p.2), -(p.1 - p.2))
  left_inv q := by apply Prod.ext <;> dsimp [chartCellMomentum] <;> ring
  right_inv p := by apply Prod.ext <;> dsimp [chartCellMomentum] <;> ring
  map_add' p q := by apply Prod.ext <;> dsimp [chartCellMomentum] <;> ring
  map_smul' c q := by apply Prod.ext <;> dsimp [chartCellMomentum, smul_eq_mul] <;> ring

private theorem foldedCellToNativeMomentum_det :
    foldedCellToNativeMomentum.toLinearMap.det = -(1 / 2 : ℝ) := by
  rw [← LinearMap.det_toMatrix (Module.Basis.finTwoProd ℝ), Matrix.det_fin_two]
  simp only [LinearMap.toMatrix_apply, Module.Basis.finTwoProd_zero, Module.Basis.finTwoProd_one]
  norm_num [foldedCellToNativeMomentum, chartCellMomentum]

/-- The cell-to-physical momentum map used by the positive-shell
covariance, with both the native dilation and the physical adaptation
(the proof of Lemma 5.23 [`lem:reference-localization-comparison`]). -/
@[expose] noncomputable def foldedCellToPhysicalMomentum (D : AdaptedInfraredCutoffData) :
    (ℝ × ℝ) ≃ₗ[ℝ] (ℝ × ℝ) :=
  let c := 3 * D.shell.dStar.val / Real.pi
  let hc : c ≠ 0 := (div_pos (mul_pos (by norm_num) D.shell.dStar.property) Real.pi_pos).ne'
  (foldedCellToNativeMomentum.trans (LinearEquiv.smulOfNeZero ℝ (ℝ × ℝ) c hc)).trans D.A.toLinearEquiv.symm

/-- The absolute determinant of the actual map is the loop Jacobian
from cell to physical momenta. Its reciprocal carries a factor two
from the cell basis and the determinant of the adapted chart. -/
theorem foldedCellToPhysicalMomentum_abs_det (D : AdaptedInfraredCutoffData) :
    |(foldedCellToPhysicalMomentum D).toLinearMap.det| =
      (3 * D.shell.dStar.val / Real.pi) ^ 2 / (2 * |D.A.toLinearEquiv.toLinearMap.det|) := by
  let c := 3 * D.shell.dStar.val / Real.pi
  have hc : 0 < c := div_pos (mul_pos (by norm_num) D.shell.dStar.property) Real.pi_pos
  have hΔ := abs_ne_zero.mpr D.A.toLinearEquiv.isUnit_det'.ne_zero
  change |LinearMap.det (D.A.toLinearEquiv.symm.toLinearMap.comp
    ((c • LinearMap.id).comp foldedCellToNativeMomentum.toLinearMap))| =
      c ^ 2 / (2 * |D.A.toLinearEquiv.toLinearMap.det|)
  rw [LinearMap.det_comp, LinearMap.det_comp, foldedCellToNativeMomentum_det,
    LinearMap.det_smul, LinearMap.det_id, LinearEquiv.det_coe_symm]
  simp only [Module.finrank_prod, Module.finrank_self, Nat.reduceAdd, mul_one, abs_mul,
    abs_inv, abs_neg, abs_of_pos (show 0 < (1 / 2 : ℝ) by norm_num), abs_pow, abs_of_pos hc]
  field_simp

/-- The two chirality factors and the cell-to-physical Jacobian
convert a physical local quartic of size delta times the canonical
quartic into twice that canonical coefficient per cell. -/
theorem foldedTaylorJacobian_quartic_units (D : AdaptedInfraredCutoffData) (u : ℂ) :
    let c := 3 * D.shell.dStar.val / Real.pi
    let Δ := |D.A.toLinearEquiv.toLinearMap.det|
    let J := |(foldedCellToPhysicalMomentum D).toLinearMap.det|
    (J : ℂ) / (((Complex.I * (c : ℂ)) / 2) * ((-Complex.I * (c : ℂ)) / 2)) *
      ((Δ : ℂ) * u) = 2 * u := by
  intro c Δ J
  have hc : 0 < c := div_pos (mul_pos (by norm_num) D.shell.dStar.property) Real.pi_pos
  have hΔ : (Δ : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (abs_ne_zero.mpr D.A.toLinearEquiv.isUnit_det'.ne_zero)
  have hJ : J = c ^ 2 / (2 * Δ) := foldedCellToPhysicalMomentum_abs_det D
  have hprod : ((Complex.I * (c : ℂ)) / 2) * ((-Complex.I * (c : ℂ)) / 2) =
      (c : ℂ) ^ 2 / 4 := by
    calc
      _ = -(Complex.I * Complex.I) * ((c : ℂ)^2 / 4) := by ring
      _ = _ := by rw [Complex.I_mul_I, neg_neg, one_mul]
  rw [hJ, hprod]
  push_cast
  field_simp [Complex.ofReal_ne_zero.mpr hc.ne', hΔ]
  ring

/-- The linear map on loop variables, expressed in cycles per lattice
unit on both carriers. -/
@[expose] noncomputable def foldedCellToPhysicalFrequency (D : AdaptedInfraredCutoffData) :
    ReferenceSamplingPlane ≃L[ℝ] ReferenceSamplingPlane :=
  (referencePairCoordinates.trans (foldedCellToPhysicalMomentum D).toContinuousLinearEquiv).trans
    referencePairCoordinates.symm

/-- The change of variables on the loop carrier acts on angular momenta
by the same map as the retained field arguments. -/
theorem foldedCellToPhysicalFrequency_angular (D : AdaptedInfraredCutoffData)
    (q : ReferenceSamplingPlane) :
    referenceWickAngularMomentum (foldedCellToPhysicalFrequency D q) =
      foldedCellToPhysicalMomentum D (referenceWickAngularMomentum q) := by
  unfold referenceWickAngularMomentum
  rw [map_smul, map_neg, map_smul, map_neg, map_smul, map_neg]
  change _ • -(referencePairCoordinates (referencePairCoordinates.symm _)) = _
  rw [referencePairCoordinates.apply_symm_apply]
  rfl

/-- Moving to cycles per lattice unit on both sides leaves the absolute
determinant of the change of variables unchanged. -/
theorem foldedCellToPhysicalFrequency_abs_det (D : AdaptedInfraredCutoffData) :
    |(foldedCellToPhysicalFrequency D).toLinearEquiv.toLinearMap.det| =
      |(foldedCellToPhysicalMomentum D).toLinearMap.det| := by
  let C := referencePairCoordinates.toLinearEquiv
  exact congrArg abs (LinearMap.det_conj (foldedCellToPhysicalMomentum D).toLinearMap C.symm)

/-- Every point in the positive folded receiver plateau maps inside
the physical plateau at the same shell. The factor from the scalar
dilation cancels the two profiles' different outer radii. -/
theorem foldedCellToPhysicalMomentum_mem_samplingPlateau
    (D : AdaptedInfraredCutoffData) (E : InfraredShellData) {j : ℕ} (hj : 1 ≤ j)
    (q : ℝ × ℝ) (hq : momentumNorm q ≤ chartCellSamplingRadius E j) :
    momentumNorm (foldedCellToPhysicalMomentum D q) ≤ jetEnlargedSamplingRadius D j := by
  let p := -chartCellMomentum q
  let c := 3 * D.shell.dStar.val / Real.pi
  have hc : 0 < c := div_pos (mul_pos (by norm_num) D.shell.dStar.property) Real.pi_pos
  have hq' : momentumNorm p ≤ (2 * Real.pi / 3) / (2 : ℝ) ^ j := by
    apply le_of_mul_le_mul_left _ (by positivity : 0 < Real.sqrt 2)
    rw [← chartCellMomentum_norm q, ← mul_div_assoc, ← GMT17Native.chartCellSamplingRadius_eq_native E hj]
    exact hq
  let x := foldedCellToPhysicalMomentum D q
  let v : ℂ := ⟨x.1, x.2⟩
  have hv : v ∈ jetAdaptedLowRegion D j := by
    change momentumNorm (D.A x) ≤ _
    rw [show D.A x = c • p from D.A.apply_symm_apply (c • p),
      referenceLattice_momentumNorm_smul hc]
    calc
      _ ≤ c * ((2 * Real.pi / 3) / 2 ^ j) := mul_le_mul_of_nonneg_left hq' hc.le
      _ = 2 * infraredScale D.shell j := by
        unfold c infraredScale
        field_simp
  have h := jetAdaptedLowRegion_subset_enlargedBall D j hv
  rw [Metric.mem_closedBall, dist_zero_right, jetComplexCoordinates_norm] at h
  exact h

/-- Selecting the native profile commutes with an eligible resize and
the resulting chart is fixed by selecting the profile again. -/
theorem physicalNativeShellChart_resize_fixed (D : AdaptedInfraredCutoffData)
    (s : {x : ℝ // 0 < x}) (hs : s.val ≤ (physicalNativeShellChart D).shell.dStar.val) :
    physicalNativeShellChart (criticalResizeCutoff (physicalNativeShellChart D) s hs) =
      criticalResizeCutoff (physicalNativeShellChart D) s hs := rfl

/-- The folded line on an eligible resize uses the very multiplier
of the canonical physical pairing. The phase and one-half factor are
displayed before the independent loop momentum integrals. -/
theorem foldedTaylorMultiplier_eq_physicalResize (D : AdaptedInfraredCutoffData)
    (s : {x : ℝ // 0 < x}) (hs : s.val ≤ (physicalNativeShellChart D).shell.dStar.val)
    (z : ℕ → ℝ) (j : ℕ) (w : Fin 2) (q : ℝ × ℝ) :
    let A := criticalResizeCutoff (physicalNativeShellChart D) s hs
    let d := criticalHalfCutoff A
    let G := criticalCausalShells d (criticalMatchingShell d (adaptedInfraredCutoff A 0) true)
      z (criticalCumulativeNormalization z) true j
    let c := 3 * A.shell.dStar.val / Real.pi
    printedFixedRatioFoldedCausalTaylorMultiplier A z j w q =
      Complex.exp (((-chartCellMomentum q).1 : ℝ) * Complex.I) / 2 *
        (((if w = 0 then Complex.I else -Complex.I) * (c : ℂ)) *
          G w (foldedCellToPhysicalMomentum A q)) := by
  intro A d G c
  have ha : physicalNativeShellChart A = A := physicalNativeShellChart_resize_fixed D s hs
  dsimp only [printedFixedRatioFoldedCausalTaylorMultiplier]
  rw [ha]
  rfl

end TiltedIsing.Impl.Reference.GMT17Printed
