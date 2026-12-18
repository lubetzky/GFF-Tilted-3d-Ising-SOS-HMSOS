-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferenceUVFormalLogReadout
public import TiltedIsing.Impl.RG.ReferenceUVCommonCarrierLog
public import TiltedIsing.Impl.RG.ReferenceUVCumulantPositionIntegral
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Tactic

/-! # Independent spatial vertices in the common-carrier log

Forming the formal connected coefficient commutes with
integrating the bare vertex insertions. The identity retains the full
surviving Grassmann polynomial for further shell integration.
-/

public section

open MeasureTheory MvPowerSeries

namespace TiltedIsing.Impl.RG

open Grassmann
open scoped FirstSourceGaussianBanach

set_option backward.isDefEq.respectTransparency false in
/-- The full-label coefficient of the formal action with integrated
spatial insertions is the integral of the positionwise cumulant.
The hypothesis on parity concerns those integrated bare vertices. -/
theorem referenceUV_torusFormalLog_eq_spatialCumulantIntegral
    (L : ℝ) (hL : 0 < L) (h N : ℤ) (M : ℕ)
    {d : ℕ} {V : Type*} [Fintype V] [LinearOrder V]
    (P : GeneratorSpace (Fintype.card (ReferenceDensityTorusFieldMode L hL M)) →ₗ[ℂ]
      GeneratorSpace d)
    {S : V → Type*} [∀ i, MeasurableSpace (S i)]
    (μ : ∀ i, Measure (S i)) [∀ i, SigmaFinite (μ i)]
    (B : ∀ i, S i → Algebra (Fintype.card (ReferenceDensityTorusFieldMode L hL M)))
    (hB : ∀ i, Integrable (B i) (μ i))
    (heven : ∀ i, GrassmannEven (∫ x, B i x ∂μ i)) :
    let X := fun i => ∫ x, B i x ∂μ i
    ((coeff (referenceUV_labelIndex (Finset.univ : Finset V))
      (referenceUV_formalSourceLog (referenceUV_torusPartitionSeries L hL h N M P X heven)) :
      Algebra.even d) : Algebra d) =
      ∫ x, gaussianCovarianceJointCumulant (-referenceUV_bandCovariance L hL h N M)
        (fun i => referenceUV_externalSubstitution P (B i (x i))) ∂Measure.pi μ := by
  dsimp only
  rw [referenceUV_torusFormalSourceLog_fullLabel_eq_cumulant]
  let n := Fintype.card (ReferenceDensityTorusFieldMode L hL M)
  let P' : Algebra n →L[ℂ] GaussianExternalAlgebra n d :=
    (referenceUV_externalSubstitution P).toLinearMap.toContinuousLinearMap
  have hBi (i : V) : Integrable (fun x => referenceUV_externalSubstitution P (B i x)) (μ i) :=
    P'.integrable_comp (hB i)
  rw [referenceUV_gaussianCumulant_integral_pi μ _
    (fun i x => referenceUV_externalSubstitution P (B i x)) hBi]
  congr 1
  funext i
  exact (P'.integral_comp_comm (hB i)).symm

/-- A shell step of the intermediate formal log gives the connected
position integral at the lower scale, coefficient by coefficient, with
the same spatial insertions and the same chosen ambient carrier. -/
theorem referenceUV_torusShellStep_eq_spatialCumulantIntegral
    (L : ℝ) (hL : 0 < L) (h k N : ℤ) (M : ℕ)
    {d : ℕ} {V : Type*} [Fintype V] [LinearOrder V]
    (P : GeneratorSpace (Fintype.card (ReferenceDensityTorusFieldMode L hL M)) →ₗ[ℂ]
      GeneratorSpace d)
    {S : V → Type*} [∀ i, MeasurableSpace (S i)]
    (μ : ∀ i, Measure (S i)) [∀ i, SigmaFinite (μ i)]
    (B : ∀ i, S i → Algebra (Fintype.card (ReferenceDensityTorusFieldMode L hL M)))
    (hB : ∀ i, Integrable (B i) (μ i))
    (heven : ∀ i, GrassmannEven (∫ x, B i x ∂μ i)) :
    let X := fun i => ∫ x, B i x ∂μ i
    let W := referenceUV_formalSourceLog
      (referenceUV_torusPartitionSeries L hL k N M LinearMap.id X heven)
    ((coeff (referenceUV_labelIndex (Finset.univ : Finset V))
        (referenceUV_formalSourceShellStep
          (referenceUV_evenTorusExpectation L hL h k M P).toAddMonoidHom W) :
      Algebra.even d) : Algebra d) =
      ∫ x, gaussianCovarianceJointCumulant (-referenceUV_bandCovariance L hL h N M)
        (fun i => referenceUV_externalSubstitution P (B i (x i))) ∂Measure.pi μ := by
  dsimp only
  rw [referenceUV_torusFormalLog_shellStep_commonCarrier]
  exact referenceUV_torusFormalLog_eq_spatialCumulantIntegral L hL h N M P μ B hB heven

end TiltedIsing.Impl.RG
