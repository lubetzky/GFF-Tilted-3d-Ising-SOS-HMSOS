-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.HmsosCanonicalStoppedTorus
public import TiltedIsing.Impl.RG.FirstSourcesGaussianBanach
import TiltedIsing.Impl.Grassmann.Even
import TiltedIsing.Impl.RG.TorusFirstStepActualFastLog
import TiltedIsing.Impl.RG.JetKernelFiniteVolumeBBFResummation
import Mathlib.Tactic

/-! # The compensated sourced seed of the finite sampled prefix -/

public section

namespace TiltedIsing.Impl.Transfer

open Grassmann Lozenge RG
open scoped FirstSourceGaussianBanach

/-- The normalized fast integration on the moving Fourier grid. Its output
includes every positive-cutoff mode, including the two retained modes
at a singular twist (the proof of Lemma 5.27 [`lem:moving-first-integration`]). -/
@[expose] noncomputable def hmsosSampledSourceFastExpectation
    (T : RGTorusShape) (y : Fin 3 → ℂ) (P : PhysicalDispersionSetup) :
    Algebra (Fintype.card (HexCoord ⧸ rgPeriodLattice T.basis)) →ₗ[ℂ]
      Algebra (Fintype.card (hmsosStoppedSlow T y P)) :=
  let χ := physicalDispersionCutoff P ∘ hmsosStoppedMomentum T y
  let μ := P.mu ∘ hmsosStoppedMomentum T y
  (firstStepGaussianConvolutionPartial _ _ (firstStepConvolutionFastCovariance μ χ)).comp
    (firstStepConvolutionSubstitution χ).toLinearMap

/-- The signed connected coefficients of the actual torus interaction with
edge source, before adding the slow compensation (Theorem 5.15 [`thm:torus-first-step`]). -/
@[expose] noncomputable def hmsosSampledSourceUVOrder
    {Ξ : Type} [TopologicalSpace Ξ] (F : RGAdmissible Ξ)
    (β : ℝ) (ξ : Ξ) (T : RGTorusShape) (hT : T ∈ F.tori)
    (w : LiquidHoneycombWeights) (y : Fin 3 → ℂ) (P : PhysicalDispersionSetup)
    (A : RGTorusEdgeOrbit T → ℂ) (r : ℕ) : Algebra (Fintype.card (hmsosStoppedSlow T y P)) :=
  firstSourceOrdinaryLogCoefficient
    (firstSourceExternalMomentSeries (hmsosSampledSourceFastExpectation T y P)
      (ExteriorAlgebra.map (torusFirstStepActualGrassmannFourierEquiv T y).toLinearMap
        (torusFirstStepRGInsertion F β ξ T hT w y A))) r

/-- The quadratic compensation on the same slow-mode basis as the moving
fast convolution and the stopped torus polynomial (the proof of Lemma 5.27 [`lem:moving-first-integration`]). -/
@[expose] noncomputable def hmsosSampledSourceCompensation
    (T : RGTorusShape) (y : Fin 3 → ℂ) (P : PhysicalDispersionSetup) :
    Matrix (Fin (Fintype.card (hmsosStoppedSlow T y P)))
      (Fin (Fintype.card (hmsosStoppedSlow T y P))) ℂ :=
  let i := (Fintype.equivFin (hmsosStoppedSlow T y P)).symm
  let p := hmsosStoppedMomentum T y
  movingSlowJetKernel fun j =>
    (P.mu (p (i j)) - physicalDressedDispersion P (p (i j))) /
      (physicalDispersionCutoff P (p (i j)) : ℂ)

set_option backward.isDefEq.respectTransparency false in
private theorem hmsosSampledSource_exp_eq_nilpotent {n : ℕ}
    (X : Algebra n) (hX : IsNilpotent X) :
    NormedSpace.exp X = IsNilpotent.exp X := by
  obtain ⟨k, hk⟩ := hX
  rw [NormedSpace.exp_eq_tsum_rat, IsNilpotent.exp_eq_sum hk]
  exact tsum_eq_sum (s := Finset.range k) fun j hj => by
    rw [pow_eq_zero_of_le (Nat.le_of_not_gt (fun hjk => hj (Finset.mem_range.mpr hjk))) hk, smul_zero]

set_option backward.isDefEq.respectTransparency false in
/-- The actual fast convolution with the slow compensation is the
exponential of the compensated seed times the ultraviolet vacuum factor.
The connected coefficients are taken from the sourced physical insertion in
the moving frame. Absolute connected summability is the only analytic input
to this identity (Theorem 5.15 [`thm:torus-first-step`]; the proof of Lemma 5.27 [`lem:moving-first-integration`]; the proof of Proposition 5.37 [`prop:last-mode-source-formula`]). -/
theorem hmsosCanonicalSampledSourceSeed_of_uvSummable
    {Ξ : Type} [TopologicalSpace Ξ] (F : RGAdmissible Ξ)
    (β : ℝ) (ξ : Ξ) (T : RGTorusShape) (hT : T ∈ F.tori)
    (w : LiquidHoneycombWeights) (y : Fin 3 → ℂ) (P : PhysicalDispersionSetup)
    (A : RGTorusEdgeOrbit T → ℂ)
    (hlog : Summable (fun r => ‖hmsosSampledSourceUVOrder F β ξ T hT w y P A r‖)) :
    let k := Fintype.card (hmsosStoppedSlow T y P)
    let L := ∑' r, hmsosSampledSourceUVOrder F β ξ T hT w y P A r
    let v := grassmannScalarPart k L
    let J := hmsosSampledSourceCompensation T y P
    let V := L - v • 1 + bilinearForm k J
    let X := ExteriorAlgebra.map (torusFirstStepActualGrassmannFourierEquiv T y).toLinearMap
      (IsNilpotent.exp (torusFirstStepRGInsertion F β ξ T hT w y A))
    grassmannScalarPart k V = 0 ∧
    hmsosSampledSourceFastExpectation T y P X * bilinearExp k J =
      Complex.exp v • NormedSpace.exp V := by
  intro k L v J V X
  let f := ExteriorAlgebra.map (torusFirstStepActualGrassmannFourierEquiv T y).toLinearMap
  let U := torusFirstStepRGInsertion F β ξ T hT w y A
  let E := (hmsosSampledSourceFastExpectation T y P).toContinuousLinearMap
  have hE : E 1 = 1 := by
    change hmsosSampledSourceFastExpectation T y P 1 = 1
    simp only [hmsosSampledSourceFastExpectation,
      LinearMap.comp_apply, AlgHom.toLinearMap_apply, map_one, firstStepGaussianConvolutionPartial_one]
  have hg := firstSourceFunctional_exp_log_of_summable E hE (f U) (by exact hlog)
  change NormedSpace.exp L = hmsosSampledSourceFastExpectation T y P (NormedSpace.exp (f U)) at hg
  have hU := torusFirstStep_rgInsertion_isNilpotent F β ξ hT w y A
  rw [hmsosSampledSource_exp_eq_nilpotent _ (hU.map f), ← IsNilpotent.map_exp hU] at hg
  change NormedSpace.exp L = hmsosSampledSourceFastExpectation T y P X at hg
  have hone : grassmannScalarPart k (1 : Algebra k) = 1 := by
    rw [grassmannScalarPart_eq_augmentation]
    exact map_one (ExteriorAlgebra.algebraMapInv : Algebra k →ₐ[ℂ] ℂ)
  refine ⟨?_, ?_⟩
  · simp only [V, map_add, map_sub, map_smul, hone, smul_eq_mul, mul_one,
      grassmannScalarPart_bilinearForm_eq_zero, add_zero]
    exact sub_self v
  have hj : NormedSpace.exp (bilinearForm k J) = bilinearExp k J := by
    rw [hmsosSampledSource_exp_eq_nilpotent _ ⟨_, bilinearForm_pow_eq_zero J⟩,
      ← TiltedIsing.Impl.Dimers.bipartiteBilinearExp_eq_nilpotent_exp]
  have hLj : Commute L (bilinearForm k J) := ((bilinearForm_even J).commute L).symm
  have hsplit : L + bilinearForm k J = v • 1 + V := by
    dsimp only [V]
    abel
  have hc : Commute (v • 1 : Algebra k) V := by
    rw [← Algebra.algebraMap_eq_smul_one]
    exact Algebra.commutes _ _
  have hscalar : NormedSpace.exp (v • 1 : Algebra k) = Complex.exp v • 1 := by
    rw [← Algebra.algebraMap_eq_smul_one, ← Algebra.algebraMap_eq_smul_one,
      ← NormedSpace.algebraMap_exp_comm, Complex.exp_eq_exp_ℂ]
  let rationalNormedAlgebra : NormedAlgebra ℚ (Algebra k) :=
    NormedAlgebra.restrictScalars ℚ ℂ _
  rw [← hg, ← hj, ← NormedSpace.exp_add_of_commute hLj, hsplit,
    NormedSpace.exp_add_of_commute hc, hscalar, smul_mul_assoc, one_mul]

private theorem sampledSeed_cast_smul {k l : ℕ} (h : k = l) (v : ℂ) (U : Algebra k) :
    cast (congrArg Algebra h) (v • U) = v • cast (congrArg Algebra h) U := by
  subst l
  rfl

set_option backward.isDefEq.respectTransparency false in
/-- Start the actual stopped polynomial from the compensated connected seed.
The Fourier frame, dressed Gaussian and Jacobians are the same for every
source. Only the connected ultraviolet vacuum and interaction depend on
the source here (Proposition 5.37 [`prop:last-mode-source-formula`]; the proof of Proposition 5.37 [`prop:last-mode-source-formula`]). -/
theorem hmsosCanonicalStoppedTorusPolynomial_eq_of_uvSummable
    {Ξ : Type} [TopologicalSpace Ξ] (F : RGAdmissible Ξ)
    (β : ℝ) (ξ : Ξ) (T : RGTorusShape) (hT : T ∈ F.tori)
    (w : LiquidHoneycombWeights) (y : Fin 3 → ℂ) (P : PhysicalDispersionSetup)
    {m : ℕ} (h : Fintype.card (hmsosStoppedSlow T y P) = m + 2)
    (e : GeneratorSpace (m + 2) ≃ₗ[ℂ] GeneratorSpace (m + 2))
    (A : RGTorusEdgeOrbit T → ℂ)
    (hlog : Summable (fun r => ‖hmsosSampledSourceUVOrder F β ξ T hT w y P A r‖)) :
    let p := hmsosStoppedMomentum T y
    let χ := physicalDispersionCutoff P ∘ p
    let μ := P.mu ∘ p
    let D := physicalDressedDispersion P ∘ p
    let k := Fintype.card (hmsosStoppedSlow T y P)
    let L := ∑' r, hmsosSampledSourceUVOrder F β ξ T hT w y P A r
    let v := grassmannScalarPart k L
    let V := L - v • 1 + bilinearForm k (hmsosSampledSourceCompensation T y P)
    let b := Pi.basisFun ℂ (Fin (2 * (m + 2)))
    let jac := (LinearMap.toMatrix b b e.toLinearMap).det
    hmsosCanonicalStoppedTorusPolynomial F β ξ T hT w y P h e A =
      ((((torusFirstStepConvolutionFourierJacobian T y)⁻¹ *
          firstStepConvolutionNormalization μ χ) * jac⁻¹) * Complex.exp v) •
        firstStepFastBerezinPartial m 2
          (ExteriorAlgebra.map e.toLinearMap (cast (congrArg Algebra h)
            (NormedSpace.exp V * bilinearExp k (firstStepConvolutionSlowKernel D χ)))) := by
  intro p χ μ D k L v V b jac
  let X := ExteriorAlgebra.map (torusFirstStepActualGrassmannFourierEquiv T y).toLinearMap
    (IsNilpotent.exp (torusFirstStepRGInsertion F β ξ T hT w y A))
  let J := hmsosSampledSourceCompensation T y P
  let F₀ := ((torusFirstStepConvolutionFourierJacobian T y)⁻¹ *
    firstStepConvolutionNormalization μ χ) * jac⁻¹
  let Q := bilinearExp k (firstStepConvolutionSlowKernel D χ)
  let read (U : Algebra k) : Algebra 2 := firstStepFastBerezinPartial m 2
    (ExteriorAlgebra.map e.toLinearMap (cast (congrArg Algebra h) U))
  have hread (a : ℂ) (U : Algebra k) : read (a • U) = a • read U := by
    unfold read
    rw [sampledSeed_cast_smul h a U, map_smul, map_smul]
  have hseed := (hmsosCanonicalSampledSourceSeed_of_uvSummable F β ξ T hT w y P A hlog).2
  change hmsosSampledSourceFastExpectation T y P X * bilinearExp k J =
    Complex.exp v • NormedSpace.exp V at hseed
  change F₀ • read ((hmsosSampledSourceFastExpectation T y P X * bilinearExp k J) * Q) =
    (F₀ * Complex.exp v) • read (NormedSpace.exp V * Q)
  rw [hseed, smul_mul_assoc, hread, smul_smul]

end TiltedIsing.Impl.Transfer

end
