-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumSpatialFieldLogJetLimit
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumSpatialFieldMomentLimit
import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumSpatialFieldPullback
import all TiltedIsing.Impl.RG.CommonSignedTreeTorusUVShell
import Mathlib.Analysis.Calculus.FDeriv.Congr

/-! # Mixed field derivatives of the compensated finite sections -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Filter Grassmann
open scoped FirstSourceGaussianBanach Topology RightActions

noncomputable local instance fieldSectionJetRing (n : ℕ) : IsTopologicalRing (Algebra n) :=
  @NonUnitalSeminormedRing.toIsTopologicalRing (Algebra n) inferInstance

noncomputable local instance fieldSectionJetSMul (n : ℕ) : ContinuousSMul ℂ (Algebra n) :=
  (IsBoundedSMul.of_norm_smul_le
    (FirstSourceGaussianBanach.externalAlgebra n).norm_smul_le).continuousSMul

private theorem fieldSectionJet_mixed_of_eventuallyEq_const_add
    {A B : Type*} [NormedAddCommGroup A] [NormedSpace ℂ A]
    [NormedAddCommGroup B] [NormedSpace ℂ B]
    (f g : A → B) (x u v : A) (b : B) (h : f =ᶠ[𝓝 x] (fun t => b + g t)) :
    (vacuumPlanarSpatial_labelledJet f x u v).snd.snd =
      (vacuumPlanarSpatial_labelledJet g x u v).snd.snd := by
  have he : (fun t => fderiv ℂ f t v) =ᶠ[𝓝 x] (fun t => fderiv ℂ g t v) := by
    filter_upwards [h.fderiv (𝕜 := ℂ)] with t ht
    exact congrArg (fun L : A →L[ℂ] B => L v) (ht.trans (fderiv_const_add b))
  exact congrArg (fun L : A →L[ℂ] B => L u) he.fderiv_eq

private theorem fieldSectionJet_nonzeroNear
    {J A : Type*} {l : Filter J} [TopologicalSpace A]
    (Y : J → A → ℂ) (x : A) (z : ℂ)
    (hY : ∀ j, ContinuousAt (Y j) x) (hBase : z ≠ 0)
    (hT : Tendsto (fun j => Y j x) l (𝓝 z)) :
    ∀ᶠ j in l, ∀ᶠ t in 𝓝 x, Y j t ≠ 0 := by
  have hNZ : ∀ᶠ j in l, Y j x ≠ 0 :=
    hT.eventually (IsOpen.mem_nhds isOpen_compl_singleton hBase)
  filter_upwards [hNZ] with j hj
  exact (hY j).tendsto.eventually (IsOpen.mem_nhds isOpen_compl_singleton hj)

private theorem fieldSectionJet_value_tendsto
    {J A B : Type*} {l : Filter J} [NormedAddCommGroup A] [NormedSpace ℂ A]
    [NormedAddCommGroup B] [NormedSpace ℂ B]
    (Y : J → A → B) (Y₀ : A → B) (x u v : A)
    (hT : Tendsto (fun j => vacuumPlanarSpatial_labelledJet (Y j) x u v) l
      (𝓝 (vacuumPlanarSpatial_labelledJet Y₀ x u v))) :
    Tendsto (fun j => Y j x) l (𝓝 (Y₀ x)) := by
  let value (Z : VacuumPlanarSpatialLabelledJet B) := Z.fst.fst
  have hc : Continuous value := TrivSqZeroExt.continuous_fst.comp TrivSqZeroExt.continuous_fst
  let f := fun j => vacuumPlanarSpatial_labelledJet (Y j) x u v
  let g := vacuumPlanarSpatial_labelledJet Y₀ x u v
  have hV : Tendsto (value ∘ f) l (𝓝 (value g)) := hc.continuousAt.tendsto.comp hT
  exact hV

private theorem fieldSectionJet_tendsto_read
    {J A : Type*} {l : Filter J} [NormedAddCommGroup A] [NormedSpace ℂ A] {d : ℕ}
    (Y : J → A → Algebra d) (Y₀ : A → Algebra d) (x u v : A)
    (hY : ∀ j, AnalyticAt ℂ (Y j) x) (hY₀ : AnalyticAt ℂ Y₀ x)
    (hBase : grassmannScalarPart d (Y₀ x) ≠ 0)
    (hT : Tendsto (fun j => vacuumPlanarSpatial_labelledJet (Y j) x u v) l
      (𝓝 (vacuumPlanarSpatial_labelledJet Y₀ x u v)))
    (I : Finset (Fin (2*d))) :
    let log (y : Algebra d) :=
      finiteVolumeConnectedInteraction ((grassmannScalarPart d y)⁻¹ • y)
    let read (g : A → Algebra d) :=
      (monomialBasis d).coord I ((vacuumPlanarSpatial_labelledJet (log ∘ g) x u v).snd.snd)
    Tendsto (fun j => read (Y j)) l (𝓝 (read Y₀)) := by
  intro log read
  have hLog := vacuumPlanarSpatial_fieldLogJet_tendsto_of_momentJets
    Y Y₀ x u v (Eventually.of_forall hY) hY₀ hBase hT
  let coord := (monomialBasis d).coord I
  have hCoord : Continuous coord := coord.continuous_of_finiteDimensional
  let coeff (z : VacuumPlanarSpatialLabelledJet (Algebra d)) := coord z.snd.snd
  have hc : Continuous coeff :=
    hCoord.comp (TrivSqZeroExt.continuous_snd.comp TrivSqZeroExt.continuous_snd)
  exact hc.continuousAt.tendsto.comp hLog

private theorem fieldSectionJet_mixed_tendsto
    {J A : Type*} {l : Filter J} [NormedAddCommGroup A] [NormedSpace ℂ A] {d : ℕ}
    (Y : J → A → Algebra d) (Y₀ : A → Algebra d) (x u v : A)
    (hY : ∀ j, AnalyticAt ℂ (Y j) x) (hY₀ : AnalyticAt ℂ Y₀ x)
    (hEven : ∀ j t, GrassmannEven (Y j t)) (hBase : grassmannScalarPart d (Y₀ x) ≠ 0)
    (hT : Tendsto (fun j => vacuumPlanarSpatial_labelledJet (Y j) x u v) l
      (𝓝 (vacuumPlanarSpatial_labelledJet Y₀ x u v)))
    (R : J → Algebra d) (δ : J → ℂ) (hδ : ∀ j, δ j ≠ 0)
    (hR : ∀ j, IsNilpotent (R j)) (hRe : ∀ j, GrassmannEven (R j))
    (I : Finset (Fin (2*d))) :
    let M j t := δ j • (IsNilpotent.exp (R j) * Y j t)
    let log (y : Algebra d) :=
      finiteVolumeConnectedInteraction ((grassmannScalarPart d y)⁻¹ • y)
    let read (g : A → Algebra d) :=
      (monomialBasis d).coord I ((vacuumPlanarSpatial_labelledJet (log ∘ g) x u v).snd.snd)
    Tendsto (fun j => read (M j)) l (𝓝 (read Y₀)) := by
  intro M log read
  have hRead : Tendsto (fun j => read (Y j)) l (𝓝 (read Y₀)) :=
    fieldSectionJet_tendsto_read Y Y₀ x u v hY hY₀ hBase hT I
  have hε : Continuous (grassmannScalarPart d) :=
    (grassmannScalarPart d).continuous_of_finiteDimensional
  have hValue := fieldSectionJet_value_tendsto Y Y₀ x u v hT
  have hVal : Tendsto (fun j => grassmannScalarPart d (Y j x)) l
      (𝓝 (grassmannScalarPart d (Y₀ x))) := hε.continuousAt.tendsto.comp hValue
  have hNZ := fieldSectionJet_nonzeroNear (fun j t => grassmannScalarPart d (Y j t)) x
    (grassmannScalarPart d (Y₀ x)) (fun j => hε.continuousAt.comp (hY j).continuousAt) hBase hVal
  refine hRead.congr' ?_
  filter_upwards [hNZ] with j hLocal
  have hEq : log ∘ M j =ᶠ[𝓝 x] (fun t => R j + log (Y j t)) := by
    filter_upwards [hLocal] with t ht
    exact vacuumPlanarSpatial_connectedInteraction_scaled_residual
      (R j) (Y j t) (δ j) (hδ j) (hR j) (hRe j) (hEven j t) ht
  exact congrArg ((monomialBasis d).coord I)
    (fieldSectionJet_mixed_of_eventuallyEq_const_add _ _ x u v (R j) hEq).symm

/-- The covariance and emitted-generator limits give the same mixed
coefficient of the normalized finite logarithm after the determinant and
the fixed even residual are removed by the two directional derivatives. -/
theorem vacuumPlanarSpatial_fieldSectionJet_tendsto_of_shellData
    {J A : Type*} {l : Filter J} [NormedAddCommGroup A] [NormedSpace ℂ A] {n d : ℕ}
    (C : J → Matrix (Fin n) (Fin n) ℂ) (C₀ : Matrix (Fin n) (Fin n) ℂ)
    (emit : J → GeneratorSpace n →ₗ[ℂ] GeneratorSpace d)
    (emit₀ : GeneratorSpace n →ₗ[ℂ] GeneratorSpace d)
    (Z : A → Algebra n) (x u v : A) (hZ : AnalyticAt ℂ Z x)
    (hC : Tendsto C l (𝓝 C₀))
    (hEmit : ∀ a : GeneratorSpace n, Tendsto (fun j => emit j a) l (𝓝 (emit₀ a)))
    (R : J → Algebra d) (δ : J → ℂ) (hδ : ∀ j, δ j ≠ 0)
    (hR : ∀ j, IsNilpotent (R j)) (hRe : ∀ j, GrassmannEven (R j))
    (I : Finset (Fin (2*d))) :
    let Y j t := finiteVolumeShellMoment (C j) LinearMap.id (emit j) (Z t)
    let Y₀ t := finiteVolumeShellMoment C₀ LinearMap.id emit₀ (Z t)
    let M j t := δ j • (IsNilpotent.exp (R j) * Y j t)
    let log (y : Algebra d) :=
      finiteVolumeConnectedInteraction ((grassmannScalarPart d y)⁻¹ • y)
    let read (g : A → Algebra d) :=
      (monomialBasis d).coord I ((vacuumPlanarSpatial_labelledJet (log ∘ g) x u v).snd.snd)
    (∀ t, GrassmannEven (Z t)) →
    grassmannScalarPart d (Y₀ x) ≠ 0 →
    Tendsto (fun j => read (M j)) l (𝓝 (read Y₀)) := by
  intro Y Y₀ M log read hY h₀
  let B (j : J) := vacuumPlanarSpatial_shellMomentLinear (C j) LinearMap.id (emit j)
  let B₀ := vacuumPlanarSpatial_shellMomentLinear C₀ LinearMap.id emit₀
  have hAnalytic (j : J) : AnalyticAt ℂ (Y j) x := (B j).analyticAt _ |>.comp hZ
  have hAnalytic₀ : AnalyticAt ℂ Y₀ x := B₀.analyticAt _ |>.comp hZ
  have hMoment := vacuumPlanarSpatial_fieldMomentJet_tendsto_of_shellData
    C C₀ emit emit₀ Z x u v hZ hC hEmit
  exact fieldSectionJet_mixed_tendsto Y Y₀ x u v hAnalytic hAnalytic₀
    (fun j t => shellMoment_even (C j) LinearMap.id (emit j) (hY t)) h₀
    hMoment R δ hδ hR hRe I

end TiltedIsing.Impl.RG.Packet3

