-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.LastModeMovingUltravioletLiftedPlanar
public import TiltedIsing.Impl.Transfer.LastModeMovingUltravioletPlanarFamily
import all TiltedIsing.Impl.Transfer.LastModeMovingUltravioletPrincipal
import TiltedIsing.Impl.Transfer.LastModeMovingUltravioletPlanarDensity
import TiltedIsing.Impl.RG.TorusFirstStepImageBBFGauge
import Mathlib.Tactic

/-! # The planar principal summand in the moving BBF expansion -/

public section

namespace TiltedIsing.Impl.Transfer

open RG Lozenge Grassmann MeasureTheory
open scoped Classical

set_option backward.isDefEq.respectTransparency false in
/-- Replace the residual in the lifted BBF summand by the zero-image
residual on the same input lifts. The principal amplitude is the signed
planar BBF coefficient, with the fast row and column gauges and the
external phases given explicitly. Multiplying by the planar exterior
coordinate accounts for the change of exterior output order
(the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]). -/
theorem lastMode_movingBBF_principal_eq_planarWindow
    {Ξ : Type} [TopologicalSpace Ξ] (A : RGAdmissible Ξ) (T : RGTorusShape) (hT : T ∈ A.tori)
    (L : ℕ+) (M : Dimers.PlaneHoneycombMatching) (D : TorusFirstStepCutoff)
    (hprofile : D.profile = firstParametersProfile)
    (F : DressedDispersionSourceFastFamily)
    (z : DressedSourceParameter F.toSmall.s₀.1 F.toSmall.bStar)
    {ι : Type*} {C : FirstStepFamilyConstants} (bulk : FirstStepFamilyData ι C) (member : ι)
    (hw : bulk.weights = D.cutoff.weights) (hd : C.scale = D.cutoff.d.1)
    (hm : ∀ k, bulk.externalMultiplier member k = firstStepFamilyPeriodicExternal
      D.cutoff.weights D.profile.toFun (2 * D.cutoff.d.1) k)
    (hf : ∀ x, bulk.covariance.kernel member x = dressedSourceFastSpatialMatrixElement F z x)
    (y : Fin 3 → ℂ) (hy₀ : y 0 = 1) (hy₁ : ‖y 1‖ = 1) (hy₂ : ‖y 2‖ = 1)
    {r q k d dW : ℕ} (p : Fin (r + 1) → FirstTreeCanonicalInput)
    (hi : ∀ v, Set.InjOn (quotientHex (rgPeriodLattice T.basis))
      (rgPlanarPatternSupportFinset (p v).1 : Set HexVertex))
    (hsmall : ∀ v, (rgPlanarPatternSize (p v).1 : ℝ) <
      (18 * A.shapeConstant)⁻¹ * (T.scale : ℝ))
    (Z : Fin (r + 1) → rgPeriodLattice T.basis)
    (rows cols : Fin q → Σ v, Fin ((firstTreeCanonicalInputData L M (p v)).1))
    (slot : Fin k → FirstTreePatchLabel (fun v => (firstTreeCanonicalInputData L M (p v)).1))
    (a : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + k))
    (S : Finset (ForestPair (Fin (r + 1)))) (h : ContractionHistory q S.toList.length)
    (U : Finset (Fin (2 * d))) (label : Fin k → Fin (2 * d))
    (x : Fin k → HexCoord) (o : Fin k → Bool) (δ : Fin k → rgPeriodLattice T.basis)
    (sites : ℕ ≃ HexCoord) (UW : Finset (Fin (2 * dW))) (labelW : Fin k → Fin (2 * dW))
    (hW : ∀ j, firstTreeWindowOutput sites dW (labelW j) =
      torusFirstStepImageOutputOccurrence (x j + (δ j).val, o j)) :
    let n v := (firstTreeCanonicalInputData L M (p v)).1
    let Sc v := (firstTreeCanonicalInputData L M (p v)).2.2
    let K v := rgTorusPatchMatrix (torusFirstStepCanonicalProjectedPatch T L M (p v) (hi v))
      (torusEntropyPatches_actualBerezinPatchKernel T D.cutoff.weights y)
    let Sz v := (Sc v).translate (Z v).val
    let b (j : Fin q) (l : Fin ((firstTreeCanonicalInputData L M (p (cols j).1)).1)) :=
      (Sc (cols j).1).black l + (Z (cols j).1).val
    let w (i : Fin q) := (Sc (rows i).1).white (rows i).2 + (Z (rows i).1).val
    let kernel := dressedSourceFastSpatialMatrixElement F z
    let CT : Matrix (Fin q) (Fin q) ℂ := fun i j => ∑ l, K (cols j).1 l (cols j).2 *
      lastMode_movingFastPairImage T F z y (b j l) (w i) 0
    let CP := (firstStepFamilyPatchCovariance Sz bulk member).submatrix
      ((firstTreePatchEnum n).symm ∘ rows) ((firstTreePatchEnum n).symm ∘ cols)
    let τ := torusFirstStepOrientationCharacter y
    let gB (i : Fin q) := (τ (torusFirstStepModeCoordinates (w i)))⁻¹
    let gW (j : Fin q) := τ (torusFirstStepModeCoordinates (Z (cols j).1).val) *
      torusFirstStepProjectedColumnPhase y (Sc (cols j).1) (cols j).2
    let g (j : Fin k) :=
      torusFirstStepProjectedExternalPhase y (Sc (slot j).1.1) (Z (slot j).1.1).val
        (slot j).1.2 (slot j).2 (x j + (δ j).val) * torusFirstTreesPlanarOutputSign (labelW j)
    let e j := firstStepFamilyPatchConvolutionVector Sz bulk member 1
      (firstTreeWindowSite sites dW) (slot j)
    let ext := ∏ j, lastModeUltravioletLiftedExternalEntry K D y
      (1 / Real.sqrt D.cutoff.d.1) (Real.sqrt D.cutoff.d.1)
      (fun v => (Sc v).black) (fun v => (Sc v).white) (slot j) (o j) (x j) (Z (slot j).1.1) (δ j)
    let cube := Set.Icc (fun _ : S => (0 : ℝ)) (fun _ => 1)
    let residual := ∫ s in cube, (wickResidualMatrix S a.blackVertex a.whiteVertex CT s h).det
    let coordT := (monomialBasis d).coord U (ExteriorAlgebra.ιMulti ℂ k (fun j => Pi.single (label j) 1))
    let coordW := (monomialBasis dW).coord UW (ExteriorAlgebra.ιMulti ℂ k (fun j => Pi.single (labelW j) 1))
    ((a.wickSign * (contractionHistorySign h : ℂ)) * coordT) *
        (contractionCovarianceProduct CT h * ext) * residual * coordW =
      coordT * ((((∏ i, gB i) * ∏ j, gW j) * ∏ j, g j) *
        torusFirstStepBBFCoordinateSummand a CP e UW S h labelW) := by
  intro n Sc K Sz b w kernel CT CP τ gB gW g e ext cube residual coordT coordW
  have hCT : CT = torusFirstStepImageGaugeMatrix gB gW CP := by
    ext i j
    have hCP := lastMode_movingPlanarVacuum_liftedCovariance_apply Sc
      (fun v => (Z v).val) bulk member kernel hf
      ((firstTreePatchEnum n).symm (rows i)) ((firstTreePatchEnum n).symm (cols j))
    dsimp only [n] at hCP
    rw [(firstTreePatchEnum n).apply_symm_apply (rows i),
      (firstTreePatchEnum n).apply_symm_apply (cols j), hw] at hCP
    change _ = gB i * CP i j * gW j
    change CP i j = _ at hCP
    rw [hCP]
    change (∑ l, _) = gB i * (∑ l, _) * gW j
    rw [mul_comm _ (gW j), ← mul_assoc, mul_comm (gW j) (gB i), Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro l _
    rw [movingColumn_zeroImage_term T D.cutoff.weights F z y hy₀ hy₁ hy₂
      (Sc (cols j).1) (K (cols j).1)
      (torusFirstStep_projectedCanonicalPatch_matrix_gauge_of_small A T hT L M
        (p (cols j).1) (hi (cols j).1) (hsmall (cols j).1) D.cutoff.weights y hy₀ hy₁ hy₂)
      (Z (cols j).1).val (w i) l (cols j).2]
    dsimp only [gB, gW, τ, b, kernel]
    ring
  have hext : ext = ∏ j, g j * e j (labelW j) := by
    apply Finset.prod_congr rfl
    intro j _
    have he := lastMode_movingFamily_convolutionVector_eq_of_multiplier Sz bulk member D hw hd hm
      1 (firstTreeWindowSite sites dW) (slot j)
    change _ = g j * e j (labelW j)
    unfold e
    rw [he]
    exact lastMode_ultravioletLiftedExternal_eq_planarWindow A T hT L M D hprofile y hy₀ hy₁ hy₂
      p hi hsmall Z (slot j) (x j) (o j) (δ j) sites (labelW j) (hW j)
  have hg := torusFirstStep_bbfCoordinateSummand_gauge a CP gB gW e g (fun _ => 1) UW S h labelW
  simp only [Finset.prod_const_one, mul_one] at hg
  rw [← hg]
  unfold torusFirstStepBBFCoordinateSummand
  rw [← hCT, hext]
  dsimp only [residual, cube, coordW]
  ring

end TiltedIsing.Impl.Transfer
