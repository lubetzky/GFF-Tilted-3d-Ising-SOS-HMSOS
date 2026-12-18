-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferenceLatticeUVPositionReadout
public import TiltedIsing.Impl.RG.ReferenceLatticeUVBandInversion
public import TiltedIsing.Impl.RG.ReferenceUVLinearWick
public import TiltedIsing.Impl.RG.ReferenceLatticeUVShellSquareReadout
public import TiltedIsing.Impl.RG.ReferenceUVBareTwoSourceCumulant
import Mathlib.Tactic

/-! # Connected Fourier density probes -/

public section
namespace TiltedIsing.Impl.RG
open Grassmann MeasureTheory Filter
open scoped Topology

/-- A physical position density formed from the Fourier carrier probes. -/
@[expose] noncomputable def referenceLatticeUVPositionDensity
    (D : ReferenceLatticeCarrierDatum) (q : ℤ × ℤ → ℝ × ℝ)
    (ω : Bool) (x : ℝ × ℝ) :
    Algebra (Fintype.card (ReferenceLatticeCarrierFieldMode D)) :=
  ExteriorAlgebra.ι ℂ (referenceUV_colourLinear blackVector (referenceLatticeUVPositionProbe D q ω x)) *
    ExteriorAlgebra.ι ℂ (referenceUV_colourLinear whiteVector (referenceLatticeUVPositionProbe D q ω (-x)))

/-- The connected pair of physical Fourier densities equals the square of
the finite cutoff spatial covariance. -/
theorem referenceLatticeUV_connected_positionDensity
    (χ : ReferenceLatticeProfile) (B : Matrix (Fin 2) (Fin 2) ℝ)
    (hB : B.det ≠ 0) (N : ℕ) (H : ℤ) (ω : Bool) (x y : ℝ × ℝ) :
    let D := referenceLatticeDatum χ B hB N
    let q := referenceLatticeModeMomentum B
    let m := referenceLatticeScalePropagator χ q H
    let E := gaussianCovarianceFunctional (referenceLatticeCarrierDiagonalCovariance D m)
    let X := referenceLatticeUVPositionDensity D q ω x
    let Y := referenceLatticeUVPositionDensity D q ω y
    E (X * Y) - E X * E Y = (referenceLatticeUVSpatialBand D q m ω (x-y)) ^ 2 := by
  dsimp only
  let D := referenceLatticeDatum χ B hB N
  let q := referenceLatticeModeMomentum B
  let m := referenceLatticeScalePropagator χ q H
  let K := referenceLatticeCarrierDiagonalCovariance D m
  let A := referenceLatticeUVPositionProbe D q ω
  let E := gaussianCovarianceFunctional K
  let G := referenceLatticeUVSpatialBand D q m ω
  have hK (z z' : ℝ × ℝ) : (∑ i, ∑ j, A z i * K i j * A (-z') j) = G (z-z') :=
    referenceLatticeUVPositionProbe_contract D q m ω z z'
  have hsingle (z : ℝ × ℝ) : E (referenceLatticeUVPositionDensity D q ω z) = G (z-z) := by
    have hW := referenceUV_wick_densityProbes K (fun _ : Fin 1 => A z) (fun _ : Fin 1 => A (-z))
    simpa only [List.ofFn_succ, List.ofFn_zero, List.prod_cons, List.prod_nil, mul_one,
      Matrix.det_fin_one, Matrix.of_apply, hK, E, referenceLatticeUVPositionDensity] using hW
  have htwo : E (referenceLatticeUVPositionDensity D q ω x * referenceLatticeUVPositionDensity D q ω y) =
      G (x-x)*G (y-y)-G (x-y)*G (y-x) := by
    have hW := referenceUV_wick_densityProbes K (![A x, A y]) (![A (-x), A (-y)])
    simpa only [List.ofFn_succ, List.ofFn_zero, List.prod_cons, List.prod_nil, mul_one,
      Matrix.det_fin_two, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_succ, hK, E, referenceLatticeUVPositionDensity] using hW
  change E (referenceLatticeUVPositionDensity D q ω x * referenceLatticeUVPositionDensity D q ω y) -
    E (referenceLatticeUVPositionDensity D q ω x) * E (referenceLatticeUVPositionDensity D q ω y) = _
  have hneg : G (y-x) = -G (x-y) := by
    simpa only [neg_sub] using
      (referenceLatticeUVSpatialBand_scale_neg χ B hB N H ω (x-y))
  rw [htwo, hsingle x, hsingle y, hneg]
  change _ = G (x-y) ^ 2
  ring

/-- The scalar projection of the two physical Fourier-density cumulant,
integrated against the periodized Gaussian, is the cutoff-band-square readout. -/
theorem referenceLatticeUV_positionDensityCumulant_integral
    (χ : ReferenceLatticeProfile) (B : Matrix (Fin 2) (Fin 2) ℝ)
    (hB : B.det ≠ 0) (N d : ℕ) (ω : Bool) :
    (∫ x in ZSpan.fundamentalDomain (referenceLatticePeriodBasis B hB),
      let D := referenceLatticeDatum χ B hB N
      let q := referenceLatticeModeMomentum B
      let m := referenceLatticeScalePropagator χ q N
      let C := referenceLatticeCarrierDiagonalCovariance D m
      let X : Fin 2 → Algebra (Fintype.card (ReferenceLatticeCarrierFieldMode D)) :=
        ![referenceLatticeUVPositionDensity D q ω 0, referenceLatticeUVPositionDensity D q ω x]
      (referenceLatticePeriodizedGaussian B x : ℂ) *
        (monomialBasis d).coord ∅ (gaussianCovarianceJointCumulant C
          (fun i => referenceUV_externalSubstitution (d := d) 0 (X i)))) =
      referenceLatticeGaussianCutoffBandSquare χ B hB ω N := by
  unfold referenceLatticeGaussianCutoffBandSquare
  apply MeasureTheory.integral_congr_ae
  filter_upwards with x
  dsimp only
  rw [referenceUV_bareTwoSourceCumulant_scalar]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [referenceLatticeUV_connected_positionDensity χ B hB N N ω 0 x]
  simp only [zero_sub]

/-- The physical Gaussian-weighted, scalar-projected free density cumulant. -/
@[expose] noncomputable def referenceLatticeUVPositionDensityReadout
    (χ : ReferenceLatticeProfile) (B : Matrix (Fin 2) (Fin 2) ℝ)
    (hB : B.det ≠ 0) (d : ℕ) (ω : Bool) (N : ℕ) : ℂ :=
  ∫ x in ZSpan.fundamentalDomain (referenceLatticePeriodBasis B hB),
    let D := referenceLatticeDatum χ B hB N
    let q := referenceLatticeModeMomentum B
    let m := referenceLatticeScalePropagator χ q N
    let C := referenceLatticeCarrierDiagonalCovariance D m
    let X : Fin 2 → Algebra (Fintype.card (ReferenceLatticeCarrierFieldMode D)) :=
      ![referenceLatticeUVPositionDensity D q ω 0, referenceLatticeUVPositionDensity D q ω x]
    (referenceLatticePeriodizedGaussian B x : ℂ) *
      (monomialBasis d).coord ∅ (gaussianCovarianceJointCumulant C
        (fun i => referenceUV_externalSubstitution (d := d) 0 (X i)))

/-- The physical free-density readout converges uniformly in the cutoff over
compact determinant-one shape families and all dilations at least one. -/
theorem referenceLatticeUVPositionDensityReadout_uniform_limit
    (χ : ReferenceLatticeProfile) (K : Set (Matrix (Fin 2) (Fin 2) ℝ))
    (hK : IsCompact K) (hdet : ∀ B ∈ K, |B.det| = 1)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ H₀ : ℕ, ∀ H : ℕ, H₀ ≤ H →
      ∀ B ∈ K, ∀ t : ℝ, 1 ≤ t → ∀ hB : (t • B).det ≠ 0,
      ∀ M : ℤ, M < 0 →
      (∀ k, referenceLatticeScaleCutoff χ (referenceLatticeModeMomentum (t • B)) M k = 0) →
      ∀ (d : ℕ) (ω : Bool) (z : ℂ),
      Tendsto (referenceLatticeUVPositionDensityReadout χ (t • B) hB d ω) atTop (𝓝 z) →
      ‖z - referenceLatticeUVPositionDensityReadout χ (t • B) hB d ω H‖ ≤ ε := by
  obtain ⟨H₀, htail⟩ := referenceLatticeGaussianCutoffBandSquare_uniform_limit χ K hK hdet ε hε
  refine ⟨H₀, ?_⟩
  intro H hH B hBK t ht hB M hM hz d ω z hlim
  have heq : referenceLatticeUVPositionDensityReadout χ (t • B) hB d ω =
      referenceLatticeGaussianCutoffBandSquare χ (t • B) hB ω := by
    funext N
    exact referenceLatticeUV_positionDensityCumulant_integral χ (t • B) hB N d ω
  rw [heq] at hlim ⊢
  exact htail H hH B hBK t ht hB M hM hz ω z hlim

end TiltedIsing.Impl.RG
