-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferenceLatticeUVCarrierDensity
public import TiltedIsing.Impl.RG.ReferenceLatticeWardPhysicalEvaluation
import Mathlib.Tactic

/-! # Position bilinears for the separated density and mass channels -/

public section

open TiltedIsing.Impl.Grassmann

namespace TiltedIsing.Impl.RG

/-- The position bilinear with an independent chirality for each field.
The Fourier probes use the reflected position convention of
`referenceLatticeUVPositionDensity_eq_carrierDensity`. -/
@[expose] noncomputable def referenceLatticeUVPositionBilinear
    (D : ReferenceLatticeCarrierDatum) (q : (ℤ × ℤ) → ℝ × ℝ)
    (ω ω' : Bool) (x : ℝ × ℝ) :
    Algebra (Fintype.card (ReferenceLatticeCarrierFieldMode D)) :=
  ExteriorAlgebra.ι ℂ (referenceUV_colourLinear blackVector (referenceLatticeUVPositionProbe D q ω x)) *
    ExteriorAlgebra.ι ℂ (referenceUV_colourLinear whiteVector (referenceLatticeUVPositionProbe D q ω' (-x)))

/-- The diagonal bilinear is the same density used in the finite adapted carrier. -/
theorem referenceLatticeUVPositionBilinear_diagonal
    (χ : ReferenceLatticeProfile) (B : Matrix (Fin 2) (Fin 2) ℝ)
    (hB : B.det ≠ 0) (N : ℕ) (ω : Bool) (x : ℝ × ℝ) :
    let D := referenceLatticeDatum χ B hB N
    referenceLatticeUVPositionBilinear D (referenceLatticeModeMomentum B) ω ω x =
      referenceLatticeCarrierDensity D ω (-x) :=
  referenceLatticeUVPositionDensity_eq_carrierDensity χ B hB N ω x

/-- The normalized connected finite-cutoff readout of two position bilinears.
Taking the two chirality pairs equal and diagonal gives the density channel.
Taking opposite off-diagonal pairs gives the mass channel. -/
@[expose] noncomputable def referenceLatticeCarrierBilinearConnected
    (D : ReferenceLatticeCarrierDatum) (q : (ℤ × ℤ) → ℝ × ℝ)
    (g : ℂ) (v : (ℤ × ℤ) → ℂ)
    (ω₁ ω₁' ω₂ ω₂' : Bool) (x y : ℝ × ℝ) : ℂ :=
  let X := referenceLatticeUVPositionBilinear D q ω₁ ω₁' x
  let Y := referenceLatticeUVPositionBilinear D q ω₂ ω₂' y
  let Z := referenceLatticeCarrierPartition D g v ∅
  let E A := referenceLatticeCarrierWardInsertion D g v A / Z
  E (X * Y) - E X * E Y

/-- The opposite-mass free connected readout is the product of the
two opposite-chirality propagators. The exchange sign cancels the sign
of reversing the second propagator's displacement. -/
theorem referenceLatticeUV_connected_positionMass
    (χ : ReferenceLatticeProfile) (B : Matrix (Fin 2) (Fin 2) ℝ)
    (hB : B.det ≠ 0) (N : ℕ) (H : ℤ) (ω : Bool) (x y : ℝ × ℝ) :
    let D := referenceLatticeDatum χ B hB N
    let q := referenceLatticeModeMomentum B
    let m := referenceLatticeScalePropagator χ q H
    let E := gaussianCovarianceFunctional (referenceLatticeCarrierDiagonalCovariance D m)
    let X := referenceLatticeUVPositionBilinear D q ω (!ω) x
    let Y := referenceLatticeUVPositionBilinear D q (!ω) ω y
    E (X * Y) - E X * E Y =
      referenceLatticeUVSpatialBand D q m ω (x-y) *
        referenceLatticeUVSpatialBand D q m (!ω) (x-y) := by
  dsimp only
  let D := referenceLatticeDatum χ B hB N
  let q := referenceLatticeModeMomentum B
  let m := referenceLatticeScalePropagator χ q H
  let K := referenceLatticeCarrierDiagonalCovariance D m
  let A := referenceLatticeUVPositionProbe D q
  let E := gaussianCovarianceFunctional K
  let G := referenceLatticeUVSpatialBand D q m
  have hK (a b : Bool) (z z' : ℝ × ℝ) :
      (∑ i, ∑ j, A a z i * K i j * A b (-z') j) =
        if a = b then G a (z-z') else 0 :=
    referenceLatticeUVPositionProbe_contract_chiral D q m a b z z'
  have hω : ω ≠ !ω := by cases ω <;> decide
  have hsingle (a b : Bool) (z : ℝ × ℝ) (h : a ≠ b) :
      E (referenceLatticeUVPositionBilinear D q a b z) = 0 := by
    have hW := referenceUV_wick_densityProbes K (fun _ : Fin 1 => A a z)
      (fun _ : Fin 1 => A b (-z))
    simpa only [List.ofFn_succ, List.ofFn_zero, List.prod_cons, List.prod_nil, mul_one,
      Matrix.det_fin_one, Matrix.of_apply, hK, ite_eq_right h, E,
      referenceLatticeUVPositionBilinear] using hW
  have htwo : E (referenceLatticeUVPositionBilinear D q ω (!ω) x *
      referenceLatticeUVPositionBilinear D q (!ω) ω y) =
      -(G ω (x-y) * G (!ω) (y-x)) := by
    have hW := referenceUV_wick_densityProbes K (![A ω x, A (!ω) y])
      (![A (!ω) (-x), A ω (-y)])
    simpa only [List.ofFn_succ, List.ofFn_zero, List.prod_cons, List.prod_nil, mul_one,
      Matrix.det_fin_two, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_succ, hK, ite_true, ite_eq_right hω, ite_eq_right (Ne.symm hω),
      mul_zero, zero_mul, zero_sub, E, A, referenceLatticeUVPositionBilinear] using hW
  change E (referenceLatticeUVPositionBilinear D q ω (!ω) x *
      referenceLatticeUVPositionBilinear D q (!ω) ω y) -
    E (referenceLatticeUVPositionBilinear D q ω (!ω) x) *
      E (referenceLatticeUVPositionBilinear D q (!ω) ω y) =
    G ω (x-y) * G (!ω) (x-y)
  have hneg : G (!ω) (y-x) = -G (!ω) (x-y) := by
    simpa only [neg_sub] using referenceLatticeUVSpatialBand_scale_neg χ B hB N H (!ω) (x-y)
  rw [htwo, hsingle _ _ _ hω, hsingle _ _ _ hω.symm, hneg]
  ring

private theorem referenceLatticeWardInsertion_zero_coupling
    (D : ReferenceLatticeCarrierDatum) (v : (ℤ × ℤ) → ℂ)
    (Y : Algebra (Fintype.card (ReferenceLatticeCarrierFieldMode D))) :
    referenceLatticeCarrierWardInsertion D 0 v Y =
      gaussianCovarianceFunctional (referenceLatticeCarrierFullCovariance D) Y := by
  rw [referenceLatticeCarrierWardInsertion, grassmannExp_eq_nilpotent_exp,
    referenceLatticeCarrierInteraction_eq_smul, zero_smul, IsNilpotent.exp_zero, one_mul,
    ← referenceLatticeCarrierFullKernel_inv_transpose,
    gaussianCovarianceFunctional_eq_gaussianExpectation, gaussianExpectationLinearMap_apply]

/-- The connected finite-cutoff bilinear readout at zero coupling is exactly
the Wick connected readout for the cumulative ultraviolet band. -/
theorem referenceLatticeCarrierBilinearConnected_free
    (χ : ReferenceLatticeProfile) (B : Matrix (Fin 2) (Fin 2) ℝ)
    (hB : B.det ≠ 0) (N : ℕ) (v : (ℤ × ℤ) → ℂ)
    (ω₁ ω₁' ω₂ ω₂' : Bool) (x y : ℝ × ℝ) :
    let D := referenceLatticeDatum χ B hB N
    let q := referenceLatticeModeMomentum B
    let m := referenceLatticeScalePropagator χ q (N : ℤ)
    let E := gaussianCovarianceFunctional (referenceLatticeCarrierDiagonalCovariance D m)
    let X := referenceLatticeUVPositionBilinear D q ω₁ ω₁' x
    let Y := referenceLatticeUVPositionBilinear D q ω₂ ω₂' y
    referenceLatticeCarrierBilinearConnected D q 0 v ω₁ ω₁' ω₂ ω₂' x y =
      E (X * Y) - E X * E Y := by
  intro D q m E X Y
  have hC : referenceLatticeCarrierDiagonalCovariance D m =
      referenceLatticeCarrierFullCovariance D := by
    unfold referenceLatticeCarrierDiagonalCovariance referenceLatticeCarrierFullCovariance
    congr 1
    funext i
    apply congrArg (D.volume * ·)
    exact referenceLatticeTorusScalePropagator_natCast χ B hB N _ _
  have hZ : referenceLatticeCarrierPartition D 0 v ∅ = 1 := by
    rw [← referenceLatticeCarrierWardInsertion_one D 0 v, referenceLatticeWardInsertion_zero_coupling,
      ← referenceLatticeCarrierFullKernel_inv_transpose,
      gaussianCovarianceFunctional_eq_gaussianExpectation _
        (referenceLatticeCarrierFullKernelDet_ne_zero D),
      gaussianExpectationLinearMap_apply, gaussianExpectation_one]
  unfold referenceLatticeCarrierBilinearConnected
  simp only [hZ, div_one, referenceLatticeWardInsertion_zero_coupling, E, hC, X, Y]

end TiltedIsing.Impl.RG
