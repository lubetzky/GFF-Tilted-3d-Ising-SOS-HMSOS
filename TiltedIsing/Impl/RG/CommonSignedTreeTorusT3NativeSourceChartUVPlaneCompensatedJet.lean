-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumAllWordFiniteMoment
import all TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumAllWordFieldLogJet
import all TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumAllWordLabelledActivity
import all TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumAllWordLabelledCompensated
import TiltedIsing.Impl.RG.JetKernelFiniteVolumeBBFConnectedHistory
import all TiltedIsing.Impl.RG.JetKernelFiniteVolumeBBFResummation

/-! # The signed correction jet of the compensated planar moment -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Grassmann
open scoped FirstSourceGaussianBanach

noncomputable local instance correctionJetRing (n : ℕ) : IsTopologicalRing (Algebra n) :=
  @NonUnitalSeminormedRing.toIsTopologicalRing (Algebra n) inferInstance

noncomputable local instance correctionJetSMul (n : ℕ) : ContinuousSMul ℂ (Algebra n) :=
  (IsBoundedSMul.of_norm_smul_le
    (FirstSourceGaussianBanach.externalAlgebra n).norm_smul_le).continuousSMul

/-- The signed outer and correction activity sums determine the labelled
connected jet of the compensated finite moment before the regular shells. -/
theorem allWord_finiteCorrection_logJet_eq_of_activitySums
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] {n d : ℕ}
    (fast : Matrix (Fin n) (Fin n) ℂ) (C J : Matrix (Fin d) (Fin d) ℂ)
    (lift : GeneratorSpace n →ₗ[ℂ] GeneratorSpace d)
    (X₀ : X → Algebra n) (X₁ X₂ : X → Algebra d) (x : X) (m : ℕ) (v : Fin m → X)
    (hX₀ : AnalyticAt ℂ X₀ x) (hX₁ : AnalyticAt ℂ X₁ x) (hX₂ : AnalyticAt ℂ X₂ x)
    (N₀ N₁ N₂ : ℕ) (hN₀ : ∀ t, X₀ t^N₀ = 0) (hN₁ : ∀ t, X₁ t^N₁ = 0)
    (hN₂ : ∀ t, X₂ t^N₂ = 0) :
    let F₀ := vacuumPlanarSpatial_shellMomentLinear fast LinearMap.id lift
    let F₁ := vacuumPlanarSpatial_shellMomentLinear C LinearMap.id LinearMap.id
    let Y t := F₁ (F₀ (NormedSpace.exp (X₀ t)) * bilinearExp d J)
    let P₀ (r : ℕ) t := vacuumPlanarSpatial_positivePart d (firstSourceOrdinaryLogCoefficient
      (firstSourceExternalMomentSeries F₀.toLinearMap (X₀ t)) (r+1))
    let P₁ (r : ℕ) t := vacuumPlanarSpatial_positivePart d (firstSourceOrdinaryLogCoefficient
      (firstSourceExternalMomentSeries F₁.toLinearMap (X₁ t)) (r+1))
    let a₂ := allWordLabelledJet x m v X₂
    HasSum (fun r => allWordLabelledJet x m v (P₀ r))
      (allWordLabelledJet x m v X₁ - allWordLabelledJet x m v (fun _ => bilinearForm d J)) →
    HasSum (fun r => allWordLabelledJet x m v (P₁ r)) a₂ →
    allWordLabelledJetAlgebraMap (ExteriorAlgebra.algebraMapInv : Algebra d →ₐ[ℂ] ℂ) m a₂ = 0 →
    grassmannScalarPart d (Y x) ≠ 0 →
    let conn t := finiteVolumeConnectedInteraction ((grassmannScalarPart d (Y t))⁻¹ • Y t)
    AnalyticAt ℂ conn x ∧ allWordLabelledJet x m v conn = a₂ := by
  intro F₀ F₁ Y P₀ P₁ a₂ hOut hCorr hAug hBase conn
  let ε : Algebra d →ₐ[ℂ] ℂ := ExteriorAlgebra.algebraMapInv
  let Z t := NormedSpace.exp (X₂ t)
  let Yjet := allWordLabelledJet x m v Y
  let q := allWordLabelledJetAlgebraMap ε m Yjet
  have hY : AnalyticAt ℂ Y x :=
    (F₁.analyticAt _).comp (((F₀.analyticAt _).comp
      ((NormedSpace.exp_analytic (𝕂 := ℂ) (X₀ x)).comp hX₀)).mul analyticAt_const)
  have hZ : AnalyticAt ℂ Z x := (NormedSpace.exp_analytic (𝕂 := ℂ) (X₂ x)).comp hX₂
  have hZexp (t : X) : Z t = IsNilpotent.exp (X₂ t) :=
    finiteVolume_exp_eq_nilpotent_exp _ ⟨_, hN₂ t⟩
  have hZscalar (t : X) : grassmannScalarPart d (Z t) = 1 := by
    have hnil : IsNilpotent (X₂ t) := ⟨_, hN₂ t⟩
    rw [grassmannScalarPart_eq_augmentation]
    change ε (Z t) = 1
    rw [hZexp, IsNilpotent.map_exp hnil, isNilpotent_iff_eq_zero.mp (hnil.map ε),
      IsNilpotent.exp_zero]
  have hProd : Yjet =
      allWordLabelledJetAlgebraMap (Algebra.ofId ℂ (Algebra d)) m q *
        allWordLabelledJet x m v Z := by
    have hExp : allWordLabelledJet x m v Z = NormedSpace.exp a₂ :=
      allWordLabelledJet_exp_of_pow_eq_zero x m v X₂ hX₂ N₂ hN₂
    rw [hExp]
    have hFac := allWord_finiteMoment_factor_of_activitySums fast C J lift X₀ X₁ x m v
      hX₀ hX₁ N₀ N₁ hN₀ hN₁ a₂ hOut hCorr hAug
    exact hFac.trans (congrArg (· * NormedSpace.exp a₂)
      (allWordLabelled_map_scalar_projection ε m Yjet))
  have hConnZ : (fun t => finiteVolumeConnectedInteraction
      ((grassmannScalarPart d (Z t))⁻¹ • Z t)) = X₂ := by
    funext t
    rw [hZscalar, inv_one, one_smul, hZexp]
    exact finiteVolumeConnectedInteraction_nilpotentExp _ ⟨_, hN₂ t⟩
  have h := allWord_fieldLog_eq_of_scalarFactor Y Z x m v hY hZ hBase
    ((hZscalar x).trans_ne one_ne_zero) q hProd
  change allWordLabelledJet x m v conn = allWordLabelledJet x m v
    (fun t => finiteVolumeConnectedInteraction ((grassmannScalarPart d (Z t))⁻¹ • Z t)) at h
  rw [hConnZ] at h
  exact ⟨allWord_connected_analyticAt_of_normalized _ _
    (allWord_fieldNormalized_analyticAt Y x hY hBase), h⟩

end TiltedIsing.Impl.RG.Packet3
