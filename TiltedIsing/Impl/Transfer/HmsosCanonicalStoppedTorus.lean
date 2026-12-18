-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.MovingFirstIntegrationGaussianReorganization
public import TiltedIsing.Impl.RG.TorusFirstStepSingularTwistNode
import all TiltedIsing.Impl.RG.DressedDispersionSourceFastCovariance
import TiltedIsing.Impl.RG.TorusFirstStepQuadraticBridge
import Mathlib.Tactic

/-! # Exact sourced partition on the shared two-mode frame -/

public section

namespace TiltedIsing.Impl.Transfer

open Grassmann Lozenge RG
open scoped Classical

/-- The actual shifted torus momentum grid, in the order of the Fourier change of
variables. See the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]. -/
@[expose] noncomputable def hmsosStoppedMomentum (T : RGTorusShape) (y : Fin 3 → ℂ)
    (i : Fin (Fintype.card (HexCoord ⧸ rgPeriodLattice T.basis))) : ℝ × ℝ :=
  torusFirstStepActualModeMomentum y ((torusFirstStepCharacterModeIndex T).symm i)

/-- The retained indices of the moving ultraviolet integration. The stop uses a
single frame on this algebra for every source amplitude. -/
noncomputable abbrev hmsosStoppedSlow (T : RGTorusShape) (y : Fin 3 → ℂ)
    (P : PhysicalDispersionSetup) :=
  FirstStepConvolutionSlow (physicalDispersionCutoff P ∘ hmsosStoppedMomentum T y)

/-- The stopped polynomial for the actual sourced insertion. The compensating
multiplier is the quotient of the bare-minus-dressed symbol by the positive
cutoff on the slow carrier. The last two slots in the supplied frame are the
ones retained by the partial Berezin integral. See the proof of Lemma 5.27 [`lem:moving-first-integration`]; Proposition 5.37 [`prop:last-mode-source-formula`]; the proof of Proposition 5.37 [`prop:last-mode-source-formula`]. -/
@[expose] noncomputable def hmsosCanonicalStoppedTorusPolynomial
    {Ξ : Type} [TopologicalSpace Ξ] (F : RGAdmissible Ξ)
    (β : ℝ) (ξ : Ξ) (T : RGTorusShape) (hT : T ∈ F.tori)
    (w : LiquidHoneycombWeights) (y : Fin 3 → ℂ) (P : PhysicalDispersionSetup)
    {m : ℕ} (h : Fintype.card (hmsosStoppedSlow T y P) = m + 2)
    (e : GeneratorSpace (m + 2) ≃ₗ[ℂ] GeneratorSpace (m + 2))
    (A : RGTorusEdgeOrbit T → ℂ) : Algebra 2 :=
  let p := hmsosStoppedMomentum T y
  let χ := physicalDispersionCutoff P ∘ p
  let μ := P.mu ∘ p
  let D := physicalDressedDispersion P ∘ p
  let k := Fintype.card (hmsosStoppedSlow T y P)
  let i := (Fintype.equivFin (hmsosStoppedSlow T y P)).symm
  let J (j : Fin k) := (μ (i j) - D (i j)) / (χ (i j) : ℂ)
  let f := (torusFirstStepActualGrassmannFourierEquiv T y).toLinearMap
  let X := ExteriorAlgebra.map f
    (IsNilpotent.exp (torusFirstStepRGInsertion F β ξ T hT w y A))
  let G := firstStepGaussianConvolutionPartial _ k
    (firstStepConvolutionFastCovariance μ χ) (firstStepConvolutionSubstitution χ X)
  let slow := (G * bilinearExp k (movingSlowJetKernel J)) *
    bilinearExp k (firstStepConvolutionSlowKernel D χ)
  let b := Pi.basisFun ℂ (Fin (2 * (m + 2)))
  let jac := (LinearMap.toMatrix b b e.toLinearMap).det
  (((torusFirstStepConvolutionFourierJacobian T y)⁻¹ *
      firstStepConvolutionNormalization μ χ) * jac⁻¹) •
    firstStepFastBerezinPartial m 2
      (ExteriorAlgebra.map e.toLinearMap (cast (congrArg Algebra h) slow))

private theorem stoppedPartial_berezin {k m : ℕ} (h : k = m + 2)
    (e : GeneratorSpace (m + 2) ≃ₗ[ℂ] GeneratorSpace (m + 2)) (X : Algebra k) :
    let b := Pi.basisFun ℂ (Fin (2 * (m + 2)))
    berezin 2 (firstStepFastBerezinPartial m 2
      (ExteriorAlgebra.map e.toLinearMap (cast (congrArg Algebra h) X))) =
        (LinearMap.toMatrix b b e.toLinearMap).det * berezin k X := by
  subst k
  intro b
  rw [← firstStepFastBerezin_fubini]
  change berezin (m + 2) (ExteriorAlgebra.map e.toLinearMap X) = _
  rw [diracBerezin_map_linear, LinearMap.det_toMatrix]

private theorem stoppedCutoff_mem_Icc (L : DressedDispersionSourceFastFamily)
    (z : DressedSourceParameter L.toSmall.s₀.1 L.toSmall.bStar) (p : ℝ × ℝ) :
    physicalDispersionCutoff (sourceFastSetup L z) p ∈ Set.Icc (0 : ℝ) 1 := by
  let P := sourceFastSetup L z
  let S := L.toSmall
  let C := dressedSourceChartControl L.source
  let k (j : Fin 2) := physicalDispersionPointCoordinates P j
  let q (j : Fin 2) := physicalTorusChartDifference p (k j)
  let a (j : Fin 2) := physicalDispersionAdaptedCutoff P (q j)
  have hscale := (dressedDispersionSourceSmallScale_spec L.source).2.1.trans
    (dressedSourceContinuityEpsilon_spec L.source).2.1
  have hs : S.s₀.1 ≤ C.scaleBound := S.s₀_small.trans hscale
  have hb : S.bStar ≤ C.scaleBound := S.bStar_small.trans hscale
  have hcut (v : ℝ × ℝ) : physicalDispersionAdaptedCutoff P v =
      dressedDispersionFamilyAdaptedCutoff L.source.chart S.s₀ z.1 v :=
    dressedDispersionSourceFamilySetup_cutoff_eq S.toSourceFamily (S.sourceParameter z) v
  have htransport (j : Fin 2)
      (hj : k j + q j ∈ dressedDispersionFamilyFixedTorusChart L.source.chart j C.fixedChartRadius) :
      p ∈ dressedDispersionFamilyFixedTorusChart L.source.chart j C.fixedChartRadius := by
    obtain ⟨m, n, hperiod⟩ := physicalTorusChartDifference_reconstruct_shell p (k j)
    change p = k j + q j + dressedDispersionFamilyPeriod m n at hperiod
    rw [hperiod]
    exact (fastFixedChart_addPeriod_iff _ _ _ _ _ _).2 hj
  have hdisjoint : a 0 = 0 ∨ a 1 = 0 := by
    by_contra! hn
    change physicalDispersionAdaptedCutoff P (q 0) ≠ 0 ∧
      physicalDispersionAdaptedCutoff P (q 1) ≠ 0 at hn
    rw [hcut, hcut, ← fastChart_minusCutoff_eq_plus L.source.chart S.s₀ z.1 (q 1)] at hn
    exact (Set.disjoint_left.mp C.fixedChartsDisjoint)
      (htransport 0 (C.plusSupportInFixedChart S.s₀.1 S.s₀.2 hs S.bStar S.bStar_pos hb z.1 z.2 _ hn.1))
      (htransport 1 (C.minusSupportInFixedChart S.s₀.1 S.s₀.2 hs S.bStar S.bStar_pos hb z.1 z.2 _ hn.2))
  have ha (j : Fin 2) : a j ∈ Set.Icc (0 : ℝ) 1 :=
    dressedDispersionSourceData_cutoff_bounds L.source _
  change a 0 + a 1 ∈ Set.Icc (0 : ℝ) 1
  rcases hdisjoint with h₀ | h₁
  · rw [h₀, zero_add]
    exact ha 1
  · rw [h₁, add_zero]
    exact ha 0

set_option backward.isDefEq.respectTransparency false in
/-- The stopped polynomial has the actual unnormalized (\fZ_N^\theta(A)) as
its remaining Berezin integral. The field frame and both Jacobians are shared
by all sources. The identity applies to every unit twist, including singular
ones (the proof of Theorem 5.15 [`thm:torus-first-step`]; Proposition 5.37 [`prop:last-mode-source-formula`]; the proof of Proposition 5.37 [`prop:last-mode-source-formula`]). -/
theorem hmsosCanonicalStoppedTorusPolynomial_berezin_of_bareSymbol
    {Ξ : Type} [TopologicalSpace Ξ] (F : RGAdmissible Ξ)
    (β : ℝ) (hβ : β ∈ F.betaRange) (ξ : Ξ) (hξ : ξ ∈ F.parameterRange)
    (T : RGTorusShape) (hT : T ∈ F.tori)
    (w : LiquidHoneycombWeights) (y : Fin 3 → ℂ)
    (hy : y 0 = 1) (hyunit : ∀ i, ‖y i‖ = 1)
    (L : DressedDispersionSourceFastFamily)
    (z : DressedSourceParameter L.toSmall.s₀.1 L.toSmall.bStar)
    (hw : (sourceFastSetup L z).mu = kasteleynSymbol w)
    {m : ℕ} (h : Fintype.card (hmsosStoppedSlow T y (sourceFastSetup L z)) = m + 2)
    (e : GeneratorSpace (m + 2) ≃ₗ[ℂ] GeneratorSpace (m + 2))
    (A : RGTorusEdgeOrbit T → ℂ) :
    berezin 2 (hmsosCanonicalStoppedTorusPolynomial F β ξ T hT w y (sourceFastSetup L z) h e A) =
      rgBerezin F β hβ ξ hξ T hT w y hy A := by
  let P := sourceFastSetup L z
  let n := Fintype.card (HexCoord ⧸ rgPeriodLattice T.basis)
  let p := hmsosStoppedMomentum T y
  let χ := physicalDispersionCutoff P ∘ p
  let μ := P.mu ∘ p
  let D := physicalDressedDispersion P ∘ p
  let k := Fintype.card (hmsosStoppedSlow T y P)
  let i := (Fintype.equivFin (hmsosStoppedSlow T y P)).symm
  let J (j : Fin k) := (μ (i j) - D (i j)) / (χ (i j) : ℂ)
  let f := (torusFirstStepActualGrassmannFourierEquiv T y).toLinearMap
  let X := ExteriorAlgebra.map f
    (IsNilpotent.exp (torusFirstStepRGInsertion F β ξ T hT w y A))
  let G := firstStepGaussianConvolutionPartial _ k
    (firstStepConvolutionFastCovariance μ χ) (firstStepConvolutionSubstitution χ X)
  let b := Pi.basisFun ℂ (Fin (2 * (m + 2)))
  let jac := (LinearMap.toMatrix b b e.toLinearMap).det
  let fourier := torusFirstStepConvolutionFourierJacobian T y
  have hJ : jac ≠ 0 := (LinearEquiv.isUnit_det e b b).ne_zero
  have hF : fourier ≠ 0 := by
    dsimp only [fourier, torusFirstStepConvolutionFourierJacobian]
    rw [← LinearEquiv.coe_det]
    exact Units.ne_zero _
  have hμ (a : Fin n) (ha : χ a < 1) : μ a ≠ 0 := by
    intro hzero
    have hmult := movingFirstIntegration_fastCovariance_fullMultiplierIdentity L z (p a)
    change μ a * _ = 1 - (χ a : ℂ) at hmult
    rw [hzero, zero_mul, eq_comm, sub_eq_zero] at hmult
    exact ha.ne (by exact_mod_cast hmult.symm)
  have hdiag : (fun a => rgBerezinModeSymbol w y
      ((torusFirstStepCharacterModeIndex T).symm a)) = μ := by
    funext a
    rw [rgBerezinModeSymbol_eq_kasteleyn w y hy (hyunit 1) (hyunit 2)]
    exact (congrFun hw (p a)).symm
  have hmode : berezin n (X * bilinearExp n (Matrix.diagonal μ)) =
      fourier * rgBerezin F β hβ ξ hξ T hT w y hy A := by
    let U := IsNilpotent.exp (torusFirstStepRGInsertion F β ξ T hT w y A)
    let K := rgBerezinTorusKernel (T := T) w y
    have hmap : ExteriorAlgebra.map f (bilinearExp n K) =
        bilinearExp n (Matrix.diagonal μ) := by
      rw [TiltedIsing.Impl.Dimers.bipartiteBilinearExp_eq_nilpotent_exp,
        IsNilpotent.map_exp ⟨_, bilinearForm_pow_eq_zero K⟩]
      change IsNilpotent.exp (ExteriorAlgebra.map
        (torusFirstStepActualGrassmannFourierEquiv T y).toLinearMap (bilinearForm n K)) = _
      rw [show K = rgBerezinTorusKernel w y from rfl,
        torusFirstStep_rgBerezin_actualQuadratic_eq_characterDiagonal, hdiag,
        ← TiltedIsing.Impl.Dimers.bipartiteBilinearExp_eq_nilpotent_exp]
    have hdet := diracBerezin_map_linear f (U * bilinearExp n K)
    rw [map_mul, hmap, LinearMap.det_toMatrix] at hdet
    rw [torusFirstStep_rgBerezin_actual_freeInteraction_factorization]
    exact hdet
  have hslow₀ (j : Fin k) : (χ (i j) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (ne_of_gt (i j).property)
  have hcomp (j : Fin k) : μ (i j) - D (i j) = (χ (i j) : ℂ) * J j := by
    rw [show J j = (μ (i j) - D (i j)) / (χ (i j) : ℂ) from rfl,
      ← mul_div_assoc, mul_div_cancel_left₀ _ (hslow₀ j)]
  have hslow := movingSlowGaussian_unnormalized_reorganization
    (fun j => μ (i j)) (fun j => D (i j)) (fun j => (χ (i j) : ℂ)) J hslow₀ hcomp G
  change berezin k (G * bilinearExp k (firstStepConvolutionSlowKernel μ χ)) =
    berezin k ((G * bilinearExp k (movingSlowJetKernel J)) *
      bilinearExp k (firstStepConvolutionSlowKernel D χ)) at hslow
  have hgauss := firstStepConvolution_gaussian μ χ (fun a => stoppedCutoff_mem_Icc L z (p a)) hμ X
  change _ = firstStepConvolutionNormalization μ χ *
    berezin k (G * bilinearExp k (firstStepConvolutionSlowKernel μ χ)) at hgauss
  rw [hmode, hslow] at hgauss
  change berezin 2 (((fourier⁻¹ * firstStepConvolutionNormalization μ χ) * jac⁻¹) •
    firstStepFastBerezinPartial m 2 (ExteriorAlgebra.map e.toLinearMap
      (cast (congrArg Algebra h) ((G * bilinearExp k (movingSlowJetKernel J)) *
        bilinearExp k (firstStepConvolutionSlowKernel D χ))))) = _
  rw [map_smul, smul_eq_mul, stoppedPartial_berezin h]
  change (fourier⁻¹ * firstStepConvolutionNormalization μ χ * jac⁻¹) *
    (jac * berezin k _) = _
  rw [← mul_assoc, mul_assoc (fourier⁻¹ * _), inv_mul_cancel₀ hJ, mul_one,
    mul_assoc, ← hgauss, ← mul_assoc, inv_mul_cancel₀ hF, one_mul]

end TiltedIsing.Impl.Transfer

end
