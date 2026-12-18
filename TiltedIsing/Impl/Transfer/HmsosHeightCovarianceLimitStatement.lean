-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.HmsosGffPhysicalTransferDiagonalStatement
public import TiltedIsing.Impl.Transfer.QuantitativeCoordinateChangeMoments
public import TiltedIsing.Impl.Height.LogKernelFourier
public import TiltedIsing.Impl.Transfer.QuantitativeCoordinateChangePalmConditioning
public import Mathlib.MeasureTheory.Measure.Tight

/-! # Second moments and tightness of the diagonal field

The law and the matched covariance and dispersion parameters are the data
of the surrounding RG application in the proof of Theorem 5.54 [`thm:height-spectral-density`]. This module expresses
the three conclusions of `cor:height-covariance-limit` at those data.
-/

@[expose] public section

namespace TiltedIsing.Impl.Transfer

open MeasureTheory Filter Topology
open TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Height
open scoped ComplexConjugate

noncomputable section

local notation "Plane" => EuclideanSpace ℝ (Fin 2)

/-- The cellwise test (X_k(F)) of the density-centered rooted height,
Corollary 5.57 [`cor:height-covariance-limit`]. -/
def diagonalHeightCovarianceTest (L : StationaryErgodicLozengeLaw) (k : ℕ+)
    (F : Plane → ℝ) (M : PlaneHoneycombMatching) : ℝ :=
  ∑' x : ℤ × ℤ, quantitativeCoordinateChangeG L M (diagonalPointOfHexCoord x) *
    coordinateChangePhysicalHeightCellTestIntegral k F x

/-- Tightness modulo constants in the local topology, Corollary 5.57 [`cor:height-covariance-limit`].
The measured fields realize all pinned test and rectangle observations of
the same cellwise height. -/
def DiagonalHeightCovarianceTight (L : StationaryErgodicLozengeLaw) : Prop :=
  ∀ s : ℝ, 1 < s → ∀ η : HmsosUnitTest,
    ∃ X : ℕ+ → PlaneHoneycombMatching → HmsosLocalSobolevField s η,
      (∀ k, AEMeasurable (X k) L.measure) ∧
      (∀ k M f, hmsosFieldObservationValue (X k M) f =
        diagonalHeightCovarianceTest L k (hmsosCenteredObservationTest η f) M) ∧
      IsTightMeasureSet (Set.range (fun k => L.measure.map (X k)))

/-- The Fourier covariance with symbol `Q(p) = ‖AD p‖ ^ 2` and the
source Fourier measure, eq. (5.82) [`eq:height-covariance-limit`]. -/
def diagonalHeightFourierCovariance (aStar : ℝ) (AD : Plane ≃ₗ[ℝ] Plane)
    (F G : Plane → ℝ) : ℂ :=
  aStar * (∫ p, logKernelFourierTransform F p *
    conj (logKernelFourierTransform G p) / (‖AD p‖ ^ 2 : ℝ)) / ((2 * Real.pi) ^ 2 : ℝ)

/-- The full conclusion of Corollary 5.57 [`cor:height-covariance-limit`],
at its unconditioned diagonal law (L) and matched (a_*, A_D, A_D^{-T}).
The quadratic symbol is (Q(p)=|A_Dp|^2). -/
def HeightCovarianceLimitStatement (L : StationaryErgodicLozengeLaw) (aStar : ℝ)
    (AD Ld : Plane ≃ₗ[ℝ] Plane) : Prop :=
  (∃ B : ℝ, 0 ≤ B ∧ ∀ x : ℤ × ℤ,
    |coordinateChangeGSecondMoment L (diagonalPointOfHexCoord x) -
      aStar / (Real.pi * |LinearMap.det AD.toLinearMap|) *
        Real.log (2 + ‖Ld (WithLp.toLp 2 ![(x.1 : ℝ), (x.2 : ℝ)])‖)| ≤ B) ∧
  (∀ F G : HmsosSmoothTest, (∫ u, F.1 u) = 0 → (∫ u, G.1 u) = 0 →
    (∀ k : ℕ+, Integrable (fun M => diagonalHeightCovarianceTest L k F.1 M *
      diagonalHeightCovarianceTest L k G.1 M) L.measure) ∧
    Tendsto (fun k : ℕ+ => ((∫ M, diagonalHeightCovarianceTest L k F.1 M *
      diagonalHeightCovarianceTest L k G.1 M ∂L.measure) : ℂ)) atTop
      (𝓝 (diagonalHeightFourierCovariance aStar AD F.1 G.1)) ∧
    diagonalHeightFourierCovariance aStar AD F.1 G.1 =
      (TiltedIsing.gffCovariance (Real.sqrt (aStar / |LinearMap.det AD.toLinearMap|))
        Ld F.1 G.1 : ℂ)) ∧
  DiagonalHeightCovarianceTight L

/-- The covariance corollary on the unconditioned HMSOS diagonal law.
The law is selected by the actual exact-sector limit, before Palm conditioning.
The RG parameters of this application occur together in all three clauses. -/
def HmsosHeightCovarianceLimitStatement : Prop :=
  ∀ θ₁ θ₂ : ℝ, 0 < θ₁ → 0 < θ₂ →
    ∃ β₀ : ℝ, ∀ β : ℝ, 0 < β → β₀ ≤ β →
      ∀ L : StationaryErgodicLozengeLaw, HmsosDiagonalReferenceLimit β θ₁ θ₂ L →
        ∃ (aStar : ℝ) (AD Ld : Plane ≃ₗ[ℝ] Plane),
          0 < aStar ∧ HmsosInverseTranspose AD Ld ∧ HeightCovarianceLimitStatement L aStar AD Ld

private def planeProductEquiv : Plane ≃L[ℝ] DiagonalPoint :=
  ((WithLp.linearEquiv 2 ℝ (Fin 2 → ℝ)).trans
    (LinearEquiv.finTwoArrow ℝ ℝ)).toContinuousLinearEquiv

private theorem log_norm_difference_le (e : Plane ≃L[ℝ] DiagonalPoint) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ y : Plane,
      |Real.log (2 + ‖y‖) - Real.log (2 + ‖e y‖)| ≤ D := by
  let K : ℝ := max 1 (max ‖(e : Plane →L[ℝ] DiagonalPoint)‖
    ‖(e.symm : DiagonalPoint →L[ℝ] Plane)‖)
  have hK : 1 ≤ K := le_max_left _ _
  have hKpos : 0 < K := zero_lt_one.trans_le hK
  refine ⟨Real.log K, Real.log_nonneg hK, fun y => ?_⟩
  have hforward : ‖e y‖ ≤ K * ‖y‖ :=
    (e : Plane →L[ℝ] DiagonalPoint).le_opNorm y |>.trans
      (mul_le_mul_of_nonneg_right ((le_max_left _ _).trans (le_max_right _ _)) (norm_nonneg _))
  have hbackward : ‖y‖ ≤ K * ‖e y‖ := by
    calc
      ‖y‖ = ‖e.symm (e y)‖ := by rw [e.symm_apply_apply]
      _ ≤ _ := (e.symm : DiagonalPoint →L[ℝ] Plane).le_opNorm (e y) |>.trans
        (mul_le_mul_of_nonneg_right ((le_max_right _ _).trans (le_max_right _ _)) (norm_nonneg _))
  have hlog (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a ≤ K * b) :
      Real.log (2 + a) ≤ Real.log K + Real.log (2 + b) := by
    rw [← Real.log_mul hKpos.ne' (by positivity)]
    exact Real.log_le_log (by positivity) (by nlinarith)
  exact abs_le.mpr ⟨by linarith [hlog _ _ (norm_nonneg (e y)) (norm_nonneg y) hforward],
    by linarith [hlog _ _ (norm_nonneg y) (norm_nonneg (e y)) hbackward]⟩

/-- The variance clause supplies the existing moment input. The equivalence
between the product and Euclidean norms changes only the uniform error. -/
theorem logarithmicHeightVarianceInput_of_heightCovarianceLimit
    (L : StationaryErgodicLozengeLaw) (aStar : ℝ) (AD Ld : Plane ≃ₗ[ℝ] Plane)
    (ha : 0 < aStar) (h : HeightCovarianceLimitStatement L aStar AD Ld) :
    LogarithmicHeightVarianceInput L := by
  obtain ⟨B, hB, hv⟩ := h.1
  obtain ⟨D, hD, hnorm⟩ := log_norm_difference_le planeProductEquiv
  let d := |LinearMap.det AD.toLinearMap|
  have hdet : LinearMap.det AD.toLinearMap ≠ 0 := by
    rw [← LinearEquiv.coe_det]
    exact Units.ne_zero _
  have hd : 0 < d := abs_pos.mpr hdet
  let A := aStar / (Real.pi * d)
  let T := (planeProductEquiv.symm.trans Ld.toContinuousLinearEquiv).trans planeProductEquiv
  refine ⟨aStar, d, T, B + |A| * D, ha, hd, by positivity, fun x => ?_⟩
  let y : Plane := Ld (WithLp.toLp 2 ![(x.1 : ℝ), (x.2 : ℝ)])
  have hx : T (diagonalPointOfHexCoord x) = planeProductEquiv y := by
    change planeProductEquiv (Ld (planeProductEquiv.symm (diagonalPointOfHexCoord x))) = _
    congr 1
  rw [hx]
  calc
    _ = |(coordinateChangeGSecondMoment L (diagonalPointOfHexCoord x) -
        A * Real.log (2 + ‖y‖)) +
        A * (Real.log (2 + ‖y‖) - Real.log (2 + ‖planeProductEquiv y‖))| := by
          congr 1
          change _ - A * _ = _
          ring
    _ ≤ _ := (abs_add_le _ _).trans (add_le_add (hv x)
      (by rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hnorm y) (abs_nonneg _)))

end
end TiltedIsing.Impl.Transfer
end

/-!
## Statement

```lean
def HeightCovarianceLimitStatement (L: StationaryErgodicLozengeLaw) (aStar: ℝ)
 (AD Ld: Plane ≃ₗ[ℝ] Plane): Prop :=
 (∃ B: ℝ, 0 ≤ B ∧ ∀ x: ℤ × ℤ,
 |coordinateChangeGSecondMoment L (diagonalPointOfHexCoord x) -
 aStar / (Real.pi * |LinearMap.det AD.toLinearMap|) *
 Real.log (2 + ‖Ld (WithLp.toLp 2 ![(x.1 : ℝ), (x.2 : ℝ)])‖)| ≤ B) ∧
 (∀ F G: HmsosSmoothTest, (∫ u, F.1 u) = 0 → (∫ u, G.1 u) = 0 →
 (∀ k: ℕ+, Integrable (fun M => diagonalHeightCovarianceTest L k F.1 M *
 diagonalHeightCovarianceTest L k G.1 M) L.measure) ∧
 Tendsto (fun k: ℕ+ => ((∫ M, diagonalHeightCovarianceTest L k F.1 M *
 diagonalHeightCovarianceTest L k G.1 M ∂L.measure): ℂ)) atTop
 (𝓝 (diagonalHeightFourierCovariance aStar AD F.1 G.1)) ∧
 diagonalHeightFourierCovariance aStar AD F.1 G.1 =
 (TiltedIsing.gffCovariance (Real.sqrt (aStar / |LinearMap.det AD.toLinearMap|))
 Ld F.1 G.1 : ℂ)) ∧
 DiagonalHeightCovarianceTight L
```

```lean
def HmsosHeightCovarianceLimitStatement: Prop :=
 ∀ θ₁ θ₂ : ℝ, 0 < θ₁ → 0 < θ₂ →
 ∃ β₀ : ℝ, ∀ β : ℝ, 0 < β → β₀ ≤ β →
 ∀ L: StationaryErgodicLozengeLaw, HmsosDiagonalReferenceLimit β θ₁ θ₂ L →
 ∃ (aStar: ℝ) (AD Ld: Plane ≃ₗ[ℝ] Plane),
 0 < aStar ∧ HmsosInverseTranspose AD Ld ∧ HeightCovarianceLimitStatement L aStar AD Ld
```

* Corollary 5.57 [`cor:height-covariance-limit`]: `L` is the unconditioned law. The application is selected by
 `HmsosDiagonalReferenceLimit`, with its positive slopes and low-temperature regime.
* eq. (5.81) [`eq:logarithmic-height-variance`]: the first clause uses the lattice second moment, Euclidean
 inverse-transpose norm, matched determinant, and uniform additive error `B`.
* Corollary 5.57 [`cor:height-covariance-limit`]: `diagonalHeightCovarianceTest` is the cell integral pairing.
 Smoothness, compact support and zero integrals constrain the two tests.
 The mixed second moment tends to the Fourier integral with symbol `‖AD p‖ ^ 2`.
 Its equality to the frozen covariance at the stated amplitude and map is explicit.
* Corollary 5.57 [`cor:height-covariance-limit`]: `DiagonalHeightCovarianceTight` uses the same cell field,
 pinned modulo constants, in the topology for every order greater than one.
-/
