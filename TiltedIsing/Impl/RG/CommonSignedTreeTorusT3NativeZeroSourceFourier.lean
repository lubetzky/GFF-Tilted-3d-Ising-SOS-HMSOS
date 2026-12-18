-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeZeroSourceScalar
public import TiltedIsing.Impl.Grassmann.Relabel
public import TiltedIsing.Impl.RG.BulkFirstStepDualGaussian
import all TiltedIsing.Impl.RG.TorusFirstStepSingularTwistNode
import TiltedIsing.Impl.RG.DiracParityBerezinChange
import Mathlib.Tactic

/-! # The exact phase in the signed native Fourier coordinates -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Dimers Lozenge Grassmann Transfer

/-- The signed black–white exchange used by the native UV chart has
Berezin determinant one. Every diagonal pair is fixed, so this statement
holds for arbitrary insertions and in every terminal dimension. -/
theorem physicalT3_berezin_nativeDual (n : ℕ) (X : Algebra n) :
    berezin n (ExteriorAlgebra.map (firstBulkDualGeneratorMap n) X) = berezin n X := by
  let M := ExteriorAlgebra.map (firstBulkDualGeneratorMap n)
  let Y := (List.ofFn fun i : Fin n => pair i i).prod
  have hY : M Y = Y := by
    dsimp only [Y]
    rw [map_list_prod, List.map_ofFn]
    simp only [M, Function.comp_def, firstBulkDualGeneratorMap_pair]
  have htop := diracBerezin_map_linear (firstBulkDualGeneratorMap n) Y
  rw [show ExteriorAlgebra.map (firstBulkDualGeneratorMap n) Y = Y from hY,
    show berezin n Y = 1 from berezin_diagonal_pairs n, mul_one] at htop
  rw [diracBerezin_map_linear, ← htop, one_mul]

/-- The physical zero-source integral in the original Fourier modes, in
any common order for the two colours and with the native signed dual.
The scalar is the exact inverse Fourier Jacobian. No Gaussian inverse
is used across this change of coordinates. -/
theorem physicalT3_nativeFourierReadout_of_relabel
    {Ξ : Type} [TopologicalSpace Ξ] (D : RGAdmissible Ξ)
    (β : ℝ) (hβ : β ∈ D.betaRange) (ξ : Ξ) (hξ : ξ ∈ D.parameterRange)
    (T : RGTorusShape) (hT : T ∈ D.tori) (cut : FirstIntegrationCutoff)
    (y : Fin 3 → ℂ) (hy : y 0 = 1) {d : ℕ}
    (order : Fin (Fintype.card (HexCoord ⧸ rgPeriodLattice T.basis)) ≃ Fin d) :
    let n := Fintype.card (HexCoord ⧸ rgPeriodLattice T.basis)
    let F := torusFirstStepConvolutionInsertion D β ξ T hT cut y (fun _ => 0)
    let K := Matrix.diagonal (torusFirstStepConvolutionSymbol T cut y)
    rgBerezin D β hβ ξ hξ T hT cut.weights y hy (fun _ => 0) =
      (torusFirstStepConvolutionFourierJacobian T y)⁻¹ *
        berezin d (ExteriorAlgebra.map (firstBulkDualGeneratorMap d)
          (relabel order (F * bilinearExp n K))) := by
  intro n F K
  rw [physicalT3_berezin_nativeDual, berezin_relabel]
  have hmode := torusFirstStep_rgBerezin_actualFourierChange D β hβ ξ hξ T hT cut.weights y hy
    (fun _ => 0)
  have hDiag : bilinearExp n K = IsNilpotent.exp (bilinearForm n K) := by
    simpa using map_bilinearExp (AlgHom.id ℂ (Algebra n)) K
  rw [map_mul, map_bilinearExp, torusFirstStep_rgBerezin_actualQuadratic_eq_characterDiagonal,
    LinearMap.det_toMatrix] at hmode
  change berezin n (F * IsNilpotent.exp (bilinearForm n K)) =
      torusFirstStepConvolutionFourierJacobian T y *
        rgBerezin D β hβ ξ hξ T hT cut.weights y hy (fun _ => 0) at hmode
  rw [← hDiag] at hmode
  have hJ : torusFirstStepConvolutionFourierJacobian T y ≠ 0 := by
    rw [torusFirstStepConvolutionFourierJacobian, ← LinearEquiv.coe_det]
    exact Units.ne_zero _
  rw [hmode, ← mul_assoc, inv_mul_cancel₀ hJ, one_mul]

end TiltedIsing.Impl.RG.Packet3
