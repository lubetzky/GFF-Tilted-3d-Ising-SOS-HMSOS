-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferenceLatticeHigherAnnularContinuation
public import TiltedIsing.Impl.RG.ReferenceLatticeNormalizationDictionary
public import TiltedIsing.Impl.RG.ReferenceLatticeSeparatedPairReadout
public import TiltedIsing.Impl.RG.BulkFirstStepSlowGaussian
import TiltedIsing.Impl.RG.ReferenceLatticeShellTelescope
import Mathlib.Tactic

/-! # Recombining a UV band and the final adapted Gaussian integral -/

public section

open scoped FourierTransform SchwartzMap

namespace TiltedIsing.Impl.RG

open Grassmann

private theorem referenceLattice_identityColourPullback {n : ℕ}
    (C : Matrix (Fin n) (Fin n) ℂ) :
    firstBulkColourPullback C (fun i j => if j = i then 1 else 0)
      (fun i j => if j = i then 1 else 0) = C := by
  ext i j
  simp [firstBulkColourPullback, apply_ite, Finset.sum_ite_eq']

/-- On a fixed adapted cutoff carrier, integration of the band above a
scale (H), followed by the cumulative covariance below (H), gives
the actual unnormalized carrier insertion. This finite equality also
holds for products of the annular sources. -/
theorem referenceLatticeCarrierWardInsertion_eq_shellSplit
    (χ : ReferenceLatticeProfile) (B : Matrix (Fin 2) (Fin 2) ℝ) (hB : B.det ≠ 0)
    (N : ℕ) (H : ℤ) (g : ℂ) (v : (ℤ × ℤ) → ℂ)
    (Y : Algebra (Fintype.card (ReferenceLatticeCarrierFieldMode (referenceLatticeDatum χ B hB N)))) :
    let D := referenceLatticeDatum χ B hB N
    let n := Fintype.card (ReferenceLatticeCarrierFieldMode D)
    let q := referenceLatticeModeMomentum B
    let low := referenceLatticeScalePropagator χ q H
    let high ω k := referenceLatticeScalePropagator χ q (N : ℤ) ω k - low ω k
    let I (i j : Fin n) : ℂ := if j = i then 1 else 0
    let Z := IsNilpotent.exp (referenceLatticeCarrierInteraction D g v) * Y
    referenceLatticeCarrierWardInsertion D g v Y =
      gaussianCovarianceFunctional (referenceLatticeCarrierDiagonalCovariance D low)
        (externalCovarianceFunctional (referenceLatticeCarrierDiagonalCovariance D high)
          (ExteriorAlgebra.map (firstBulkFastSlowMap I I) Z)) := by
  intro D n q low high I Z
  rw [firstBulkGaussian_fastSlow_convolution, referenceLattice_identityColourPullback]
  have hC : referenceLatticeCarrierDiagonalCovariance D high +
      referenceLatticeCarrierDiagonalCovariance D low = referenceLatticeCarrierFullCovariance D := by
    ext i j
    by_cases hij : i = j
    · subst j
      simp only [referenceLatticeCarrierDiagonalCovariance, referenceLatticeCarrierFullCovariance,
        Matrix.add_apply, Matrix.diagonal_apply_eq, high, ← mul_add, sub_add_cancel]
      exact congrArg (D.volume * ·) (referenceLatticeTorusScalePropagator_natCast χ B hB N _ _)
    · simp [referenceLatticeCarrierDiagonalCovariance, referenceLatticeCarrierFullCovariance, hij]
  rw [hC, referenceLatticeCarrierWardInsertion, grassmannExp_eq_nilpotent_exp,
    ← referenceLatticeCarrierFullKernel_inv_transpose,
    gaussianCovarianceFunctional_eq_gaussianExpectation, gaussianExpectationLinearMap_apply]

/-- The higher annular terminal coefficient agrees exactly with the finite
shell-window readout, including the actual vacuum and the final low-mode
integration. This is the finite-cutoff part of the comparison. -/
theorem referenceLatticeHigherAnnularCutoff_eq_shellWindow
    (P : GMT20WardTorusParameters) (χ : ReferenceLatticeProfile)
    (B : Matrix (Fin 2) (Fin 2) ℝ) (hB : B.det ≠ 0) {m : ℕ}
    (J : Fin m → Bool → 𝓢(ReferenceSamplingPlane, ℂ))
    (hcompact : ∀ i ω, HasCompactSupport (𝓕 (J i ω : ReferenceSamplingPlane → ℂ)))
    (N : ℕ) (H : ℤ) (hH : H ≤ (N : ℤ)) (g : ℂ) :
    let D := referenceLatticeDatum χ B hB N
    let n := Fintype.card (ReferenceLatticeCarrierFieldMode D)
    let q := referenceLatticeModeMomentum B
    let v p := P.adaptedPotentialFourier (referenceLatticePeriodicMomentum B p)
    let sources i := referenceLatticeAnnularSource B hB (J i) (hcompact i)
    let low := referenceLatticeScalePropagator χ q H
    let shells ω k := ∑ i ∈ Finset.range (((N : ℤ) - H).toNat),
      referenceLatticeShellPropagator χ q (H + 1 + (i : ℤ)) ω k
    let I (i j : Fin n) : ℂ := if j = i then 1 else 0
    let W A := gaussianCovarianceFunctional (referenceLatticeCarrierDiagonalCovariance D low)
        (externalCovarianceFunctional (referenceLatticeCarrierDiagonalCovariance D shells)
          (ExteriorAlgebra.map (firstBulkFastSlowMap I I)
            (IsNilpotent.exp (referenceLatticeCarrierInteraction D g v) *
              referenceLatticeCarrierHigherSourceProduct D sources A)))
    referenceLatticeHigherAnnularCutoff P χ B hB J hcompact N g =
      referenceTorus_terminalCoefficient W (W ∅) := by
  intro D n q v sources low shells I W
  have hs (ω : Bool) (k : ℤ × ℤ) :
      shells ω k = referenceLatticeScalePropagator χ q (N : ℤ) ω k - low ω k := by
    have htop : H + 1 + ((((N : ℤ) - H).toNat : ℕ) : ℤ) - 1 = (N : ℤ) := by omega
    dsimp only [shells, low]
    rw [referenceLatticeShellPropagator_sum_eq_sub_scalePropagator,
      htop, add_sub_cancel_right]
  have hW : (fun A => (referenceLatticeCarrierInsertionPolynomial D v
      (referenceLatticeCarrierHigherSourceProduct D sources A)).eval g) = W := by
    funext A
    rw [referenceLatticeCarrierInsertionPolynomial_eval]
    have heq := referenceLatticeCarrierWardInsertion_eq_shellSplit χ B hB N H g v
      (referenceLatticeCarrierHigherSourceProduct D sources A)
    dsimp only [W]
    rw [show shells = (fun ω k => referenceLatticeScalePropagator χ q (N : ℤ) ω k - low ω k)
      from funext (fun ω => funext (hs ω))]
    exact heq
  unfold referenceLatticeHigherAnnularCutoff
  change referenceTorus_terminalCoefficient (fun A => (referenceLatticeCarrierInsertionPolynomial D v
      (referenceLatticeCarrierHigherSourceProduct D sources A)).eval g)
    ((fun A => (referenceLatticeCarrierInsertionPolynomial D v
      (referenceLatticeCarrierHigherSourceProduct D sources A)).eval g) ∅) = _
  rw [hW]

/-- Both interacting separated channels use the same exact two-stage
finite integration, at every coupling and cutoff. This includes the two
one-point terms and the vacuum, with the full position probes retained. -/
theorem referenceLatticeCarrierBilinearConnected_eq_shellSplit
    (χ : ReferenceLatticeProfile) (B : Matrix (Fin 2) (Fin 2) ℝ) (hB : B.det ≠ 0)
    (N : ℕ) (H : ℤ) (g : ℂ) (v : (ℤ × ℤ) → ℂ) (ω ω' : Bool) (x y : ℝ × ℝ) :
    let D := referenceLatticeDatum χ B hB N
    let n := Fintype.card (ReferenceLatticeCarrierFieldMode D)
    let q := referenceLatticeModeMomentum B
    let low := referenceLatticeScalePropagator χ q H
    let high ω k := referenceLatticeScalePropagator χ q (N : ℤ) ω k - low ω k
    let I (i j : Fin n) : ℂ := if j = i then 1 else 0
    let M (Y : Algebra n) :=
      gaussianCovarianceFunctional (referenceLatticeCarrierDiagonalCovariance D low)
        (externalCovarianceFunctional (referenceLatticeCarrierDiagonalCovariance D high)
          (ExteriorAlgebra.map (firstBulkFastSlowMap I I)
            (IsNilpotent.exp (referenceLatticeCarrierInteraction D g v) * Y)))
    let X := referenceLatticeUVPositionBilinear D q ω ω' x
    let Y := referenceLatticeUVPositionBilinear D q ω' ω y
    referenceLatticeCarrierBilinearConnected D q g v ω ω' ω' ω x y =
      M (X * Y) / M 1 - (M X / M 1) * (M Y / M 1) := by
  intro D n q low high I M X Y
  have hM (A : Algebra n) : referenceLatticeCarrierWardInsertion D g v A = M A :=
    referenceLatticeCarrierWardInsertion_eq_shellSplit χ B hB N H g v A
  have hZ : referenceLatticeCarrierPartition D g v ∅ = M 1 :=
    (referenceLatticeCarrierWardInsertion_one D g v).symm.trans (hM 1)
  unfold referenceLatticeCarrierBilinearConnected
  simp only [hM, hZ, X, Y]

/-! ### Statement for the finite comparison, 

```lean
theorem referenceLatticeHigherAnnularCutoff_eq_shellWindow
 (P: GMT20WardTorusParameters) (χ : ReferenceLatticeProfile)
 (B: Matrix (Fin 2) (Fin 2) ℝ) (hB: B.det ≠ 0) {m: ℕ}
 (J: Fin m → Bool → 𝓢(ReferenceSamplingPlane, ℂ))
 (hcompact: ∀ i ω, HasCompactSupport (𝓕 (J i ω : ReferenceSamplingPlane → ℂ)))
 (N: ℕ) (H: ℤ) (hH: H ≤ (N: ℤ)) (g: ℂ):
 let D := referenceLatticeDatum χ B hB N
 let n := Fintype.card (ReferenceLatticeCarrierFieldMode D)
 let q := referenceLatticeModeMomentum B
 let v p := P.adaptedPotentialFourier (referenceLatticePeriodicMomentum B p)
 let sources i := referenceLatticeAnnularSource B hB (J i) (hcompact i)
 let low := referenceLatticeScalePropagator χ q H
 let shells ω k := ∑ i ∈ Finset.range (((N: ℤ) - H).toNat),
 referenceLatticeShellPropagator χ q (H + 1 + (i: ℤ)) ω k
 let I (i j: Fin n): ℂ := if j = i then 1 else 0
 let W A := gaussianCovarianceFunctional (referenceLatticeCarrierDiagonalCovariance D low)
 (externalCovarianceFunctional (referenceLatticeCarrierDiagonalCovariance D shells)
 (ExteriorAlgebra.map (firstBulkFastSlowMap I I)
 (IsNilpotent.exp (referenceLatticeCarrierInteraction D g v) *
 referenceLatticeCarrierHigherSourceProduct D sources A)))
 referenceLatticeHigherAnnularCutoff P χ B hB J hcompact N g =
 referenceTorus_terminalCoefficient W (W ∅)
```

The preceding signature uses the same cutoff `χ`, period lattice `B`,
potential, and polarized source list on both sides. The finite interval
`shells` runs from `H + 1` through the UV scale `N`. The effective
insertion is integrated with the actual cumulative covariance at `H`.
Every moment, including the vacuum, uses that same final integration.
The equality concerns the actual carrier coefficient including contact
terms. The tested comparison with the infinite effective scale sum
still requires both cutoff tails and the interacting window limits.
-/

end TiltedIsing.Impl.RG
