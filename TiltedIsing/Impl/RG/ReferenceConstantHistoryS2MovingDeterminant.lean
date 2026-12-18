-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferenceConstantHistoryS2MovingBase
import Mathlib.LinearAlgebra.Basis.Fin
import Mathlib.Tactic

/-! # A common positive determinant for the physical moving charts -/

public section

namespace TiltedIsing.Impl.RG

/-- The determinant reserve obtained from the uniform bound on the entries of
the inverse chart matrix (the proof of Lemma 5.26 [`lem:dressed-dispersion-family`]; the proof of Lemma 5.28 [`lem:critical-data-moving-dispersion`]).
It depends on the witnessed source, independently of the outer scale and chart parameter. -/
@[expose] noncomputable def criticalMovingReferenceDetMin
    (W : DressedSourceWitnessedData) : ℝ :=
  (2 * (dressedSourceChartControl W).matrixBound ^ 2)⁻¹

/-- The common determinant reserve is positive. -/
theorem criticalMovingReferenceDetMin_pos (W : DressedSourceWitnessedData) :
    0 < criticalMovingReferenceDetMin W := by
  have hM := (dressedSourceChartControl W).matrixBound_pos
  unfold criticalMovingReferenceDetMin
  positivity

/-- Statement (the proof of Lemma 5.26 [`lem:dressed-dispersion-family`]; the proof of Lemma 5.28 [`lem:critical-data-moving-dispersion`]).
The physical chart ties identify `D.A` with the real coordinates of the
dressed plus differential at the same `y`. The source witness gives an inverse
matrix with bounded entries throughout the parameter ball for all the allowed
outer scales. Multiplicativity of the determinant gives the stated lower bound
on `|det A_y|`. -/
theorem criticalMovingReferenceDetMin_le_of_physicalChart
    (F : DressedDispersionSourceFastFamily)
    (y : DressedSourceParameter F.s₀.val F.bStar)
    (D : AdaptedInfraredCutoffData) (hchart : S2PhysicalChart F y D) :
    criticalMovingReferenceDetMin F.source ≤ |D.A.toLinearEquiv.toLinearMap.det| := by
  let P := sourceFastSetup F y
  let C := dressedSourceChartControl F.source
  let A := dressedDispersionFamilyCoordinateMatrix F.source.chart F.s₀ y.val
  let N := dressedChartInverseMatrix
    (dressedDispersionFamilyChartCoefficient F.source.chart F.s₀ y.val)
  have hscale : dressedSourceFastScale F.source ≤ C.scaleBound :=
    (dressedSourceFastScale_spec F.source).2.1.trans
      ((dressedDispersionSourceSmallScale_spec F.source).2.1.trans
        (dressedSourceContinuityEpsilon_spec F.source).2.1)
  have hs := F.s₀_small.trans hscale
  have hb := F.bStar_small.trans hscale
  have hentries (i j : Fin 2) : |N i j| ≤ C.matrixBound :=
    C.inverseEntriesBound F.s₀.val F.s₀.property hs F.bStar F.bStar_pos hb y.val y.property i j
  have hleft : N * A = 1 :=
    C.inverseLeftIdentity F.s₀.val F.s₀.property hs F.bStar F.bStar_pos hb y.val y.property
  have hdet := congrArg Matrix.det hleft
  rw [Matrix.det_mul, Matrix.det_one] at hdet
  have habs : |N.det| * |A.det| = 1 := by rw [← abs_mul, hdet, abs_one]
  have hM : 0 < C.matrixBound := C.matrixBound_pos
  have hN : |N.det| ≤ 2 * C.matrixBound ^ 2 := by
    rw [Matrix.det_fin_two]
    calc
      _ ≤ |N 0 0| * |N 1 1| + |N 0 1| * |N 1 0| := by
        simpa only [abs_mul] using abs_sub (N 0 0 * N 1 1) (N 0 1 * N 1 0)
      _ ≤ C.matrixBound * C.matrixBound + C.matrixBound * C.matrixBound :=
        add_le_add (mul_le_mul (hentries 0 0) (hentries 1 1) (abs_nonneg _) hM.le)
          (mul_le_mul (hentries 0 1) (hentries 1 0) (abs_nonneg _) hM.le)
      _ = _ := by ring
  let B := Module.Basis.finTwoProd ℝ
  have hA : D.A.toLinearEquiv.toLinearMap.toMatrix B B = A := by
    have hcoord (q : ℝ × ℝ) : D.A q = physicalDispersionCoordinateMap P q :=
      hchart.2.2.2.2.1 q
    have hcoeff : physicalDispersionLinearCoefficient P =
        dressedDispersionFamilyChartCoefficient F.source.chart F.s₀ y.val := rfl
    ext i j
    rw [LinearMap.toMatrix_apply]
    change B.repr (D.A (B j)) i = A i j
    rw [hcoord]
    fin_cases i <;> fin_cases j <;>
      simp [A, B, Module.Basis.finTwoProd, LinearEquiv.finTwoArrow, hcoeff,
        physicalDispersionCoordinateMap, physicalDispersionLinearPlus,
        dressedDispersionFamilyCoordinateMatrix, dressedChartCoordinateMatrix]
  rw [← LinearMap.det_toMatrix B, hA]
  change (2 * C.matrixBound ^ 2)⁻¹ ≤ |A.det|
  apply (inv_le_iff_one_le_mul₀' (by positivity : 0 < 2 * C.matrixBound ^ 2)).mpr
  rw [← habs]
  exact mul_le_mul_of_nonneg_right hN (abs_nonneg _)

/-- Statement (the proof of Lemma 5.28 [`lem:critical-data-moving-dispersion`]).
The family consists of the physical outer charts at fixed weights and on the
same parameter ball. The chart at zero is the S2 base. The radius and bound are
in reference units `ε` and `C` before the determinant transfer, and in
physical units `ε * Δmin` and `C / Δmin` afterwards. The source witness fixes
`Δmin`. The pre-normalization graph comparison still supplies `hscale`. -/
theorem criticalMovingReferenceBeta_uniform_of_S2_and_physicalScaling
    (S2 : TiltedIsing.Impl.RG.S2) (w : LiquidHoneycombWeights)
    (F : DressedDispersionSourceFastFamily)
    (hsource : F.source.toDressedDispersionSourceData = kasteleynDressedDispersionSourceData w)
    (D : DressedSourceParameter F.s₀.val F.bStar → AdaptedInfraredCutoffData)
    (hchart : ∀ y, S2PhysicalChart F y (D y))
    (B₀ : ℝ → ℕ → ℝ)
    (hscale : ∀ y t j,
      let Δ := |(D y).A.toLinearEquiv.toLinearMap.det|
      normalizedPureReferenceBeta (D y) (fun _ => t) j = Δ * B₀ (t / Δ) j) :
    let Δmin := criticalMovingReferenceDetMin F.source
    ∃ ε C : ℝ, 0 < ε ∧ 0 < C ∧
      (∀ t, |t| ≤ ε → ∀ j, |B₀ t j| ≤ C * |t| ^ 2 * (2 : ℝ) ^ (-(1 / 2 : ℝ) * j)) ∧
      ∀ y t, |t| ≤ ε * Δmin → ∀ j,
        |normalizedPureReferenceBeta (D y) (fun _ => t) j| ≤
          (C / Δmin) * |t| ^ 2 * (2 : ℝ) ^ (-(1 / 2 : ℝ) * j) := by
  refine criticalMovingReferenceBeta_uniform_of_S2_and_physicalCharts
    S2 w F hsource D ?_ B₀ (criticalMovingReferenceDetMin F.source)
    (criticalMovingReferenceDetMin_pos F.source)
    (fun y => criticalMovingReferenceDetMin_le_of_physicalChart F y (D y) (hchart y)) hscale
  intro y
  obtain ⟨hs, hp, hd, hl, hA, hχ⟩ := hchart y
  exact ⟨hs, hp.symm, hd, hl, hA, hχ⟩

end TiltedIsing.Impl.RG
