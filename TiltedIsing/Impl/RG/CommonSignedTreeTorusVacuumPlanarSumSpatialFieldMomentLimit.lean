-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumSpatialFiniteMoment
public import Mathlib.Topology.Instances.Matrix
import TiltedIsing.Impl.RG.TorusFirstTreesLocalCumulantContinuity
import Mathlib.Tactic

/-! # Limits of the original finite-window field moment and its source jet -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Filter Grassmann
open scoped FirstSourceGaussianBanach Topology

noncomputable local instance fieldMomentLimitJointRing (n d : ℕ) :
    IsTopologicalRing (GaussianExternalAlgebra n d) :=
  @NonUnitalSeminormedRing.toIsTopologicalRing (GaussianExternalAlgebra n d) inferInstance

noncomputable local instance fieldMomentLimitJointSMul (n d : ℕ) :
    ContinuousSMul ℂ (GaussianExternalAlgebra n d) :=
  (IsBoundedSMul.of_norm_smul_le (FirstSourceGaussianBanach.jointAlgebra n d).norm_smul_le).continuousSMul

private theorem fieldMomentLimit_exteriorMap
    {J : Type*} {l : Filter J} {n d : ℕ}
    (P : J → GeneratorSpace n →ₗ[ℂ] (GeneratorSpace n × GeneratorSpace d))
    (P₀ : GeneratorSpace n →ₗ[ℂ] (GeneratorSpace n × GeneratorSpace d))
    (hP : ∀ a, Tendsto (fun j => P j a) l (𝓝 (P₀ a))) (X : Algebra n) :
    Tendsto (fun j => ExteriorAlgebra.map (P j) X) l (𝓝 (ExteriorAlgebra.map P₀ X)) := by
  induction X using ExteriorAlgebra.induction with
  | algebraMap r =>
    simp only [AlgHom.commutes]
    exact tendsto_const_nhds
  | ι a =>
    let i : GeneratorSpace n × GeneratorSpace d →ₗ[ℂ] GaussianExternalAlgebra n d :=
      ExteriorAlgebra.ι ℂ
    simp only [ExteriorAlgebra.map_apply_ι]
    exact i.continuous_of_finiteDimensional.continuousAt.tendsto.comp (hP a)
  | mul a b ha hb =>
    simp only [map_mul]
    exact ha.mul hb
  | add a b ha hb =>
    simp only [map_add]
    exact ha.add hb

private theorem fieldMomentLimit_shellMoment
    {J : Type*} {l : Filter J} {n d : ℕ}
    (C : J → Matrix (Fin n) (Fin n) ℂ) (C₀ : Matrix (Fin n) (Fin n) ℂ)
    (emit : J → GeneratorSpace n →ₗ[ℂ] GeneratorSpace d)
    (emit₀ : GeneratorSpace n →ₗ[ℂ] GeneratorSpace d)
    (hC : Tendsto C l (𝓝 C₀))
    (hEmit : ∀ a : GeneratorSpace n, Tendsto (fun j => emit j a) l (𝓝 (emit₀ a)))
    (X : Algebra n) :
    Tendsto (fun j => vacuumPlanarSpatial_shellMomentLinear (C j) LinearMap.id (emit j) X) l
      (𝓝 (vacuumPlanarSpatial_shellMomentLinear C₀ LinearMap.id emit₀ X)) := by
  let P (j : J) := (LinearMap.id : GeneratorSpace n →ₗ[ℂ] GeneratorSpace n).prod (emit j)
  let P₀ := (LinearMap.id : GeneratorSpace n →ₗ[ℂ] GeneratorSpace n).prod emit₀
  have hP (a : GeneratorSpace n) : Tendsto (fun j => P j a) l (𝓝 (P₀ a)) :=
    tendsto_const_nhds.prodMk_nhds (hEmit a)
  let F (a : Matrix (Fin n) (Fin n) ℂ × GaussianExternalAlgebra n d) :=
    externalCovarianceFunctional a.1 a.2
  have hF : Continuous F := torusFirstTrees_continuous_externalCovarianceFunctional (n := n) (d := d)
  change Tendsto (F ∘ fun j => (C j, ExteriorAlgebra.map (P j) X)) l
    (𝓝 (F (C₀, ExteriorAlgebra.map P₀ X)))
  exact hF.continuousAt.tendsto.comp (hC.prodMk_nhds (fieldMomentLimit_exteriorMap P P₀ hP X))

private theorem fieldMomentLimit_labelled
    {J B D : Type*} {l : Filter J}
    [NormedRing B] [NormedAlgebra ℂ B] [NormedRing D] [NormedAlgebra ℂ D]
    (F : J → B →L[ℂ] D) (F₀ : B →L[ℂ] D)
    (hF : ∀ X, Tendsto (fun j => F j X) l (𝓝 (F₀ X))) (Q : VacuumPlanarSpatialLabelledJet B) :
    Tendsto (fun j => vacuumPlanarSpatial_labelledContinuousMap (F j) Q) l
      (𝓝 (vacuumPlanarSpatial_labelledContinuousMap F₀ Q)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  simp only [TrivSqZeroExt.norm_def, TrivSqZeroExt.fst_sub, TrivSqZeroExt.snd_sub]
  change Tendsto (fun j =>
    (‖F j Q.fst.fst - F₀ Q.fst.fst‖ + ‖F j Q.fst.snd - F₀ Q.fst.snd‖) +
    (‖F j Q.snd.fst - F₀ Q.snd.fst‖ + ‖F j Q.snd.snd - F₀ Q.snd.snd‖)) l (𝓝 0)
  have h (X : B) : Tendsto (fun j => ‖F j X - F₀ X‖) l (𝓝 0) :=
    tendsto_iff_norm_sub_tendsto_zero.mp (hF X)
  simpa only [add_zero] using
    ((h Q.fst.fst).add (h Q.fst.snd)).add ((h Q.snd.fst).add (h Q.snd.snd))

/-- At fixed original input sites, covariance and emitted-vector limits
pass through each of the four coefficients of the moment jet. The same
finite exterior polynomial is used before and after the limit. -/
theorem vacuumPlanarSpatial_fieldMomentJet_tendsto_of_shellData
    {J A : Type*} {l : Filter J} [NormedAddCommGroup A] [NormedSpace ℂ A] {n d : ℕ}
    (C : J → Matrix (Fin n) (Fin n) ℂ) (C₀ : Matrix (Fin n) (Fin n) ℂ)
    (emit : J → GeneratorSpace n →ₗ[ℂ] GeneratorSpace d)
    (emit₀ : GeneratorSpace n →ₗ[ℂ] GeneratorSpace d)
    (Z : A → Algebra n) (x u v : A) (hZ : AnalyticAt ℂ Z x)
    (hC : Tendsto C l (𝓝 C₀))
    (hEmit : ∀ a : GeneratorSpace n, Tendsto (fun j => emit j a) l (𝓝 (emit₀ a))) :
    Tendsto (fun j => vacuumPlanarSpatial_labelledJet
      (fun t => finiteVolumeShellMoment (C j) LinearMap.id (emit j) (Z t)) x u v) l
      (𝓝 (vacuumPlanarSpatial_labelledJet
        (fun t => finiteVolumeShellMoment C₀ LinearMap.id emit₀ (Z t)) x u v))
    := by
  let B (j : J) := vacuumPlanarSpatial_shellMomentLinear (C j) LinearMap.id (emit j)
  let B₀ := vacuumPlanarSpatial_shellMomentLinear C₀ LinearMap.id emit₀
  have hB (X : Algebra n) : Tendsto (fun j => B j X) l (𝓝 (B₀ X)) :=
    fieldMomentLimit_shellMoment C C₀ emit emit₀ hC hEmit X
  let Q := vacuumPlanarSpatial_labelledJet Z x u v
  have hq (j : J) : vacuumPlanarSpatial_labelledJet (fun t => B j (Z t)) x u v =
      vacuumPlanarSpatial_labelledContinuousMap (B j) Q :=
    vacuumPlanarSpatial_labelledJet_map (B j) Z x u v hZ
  have hq₀ : vacuumPlanarSpatial_labelledJet (fun t => B₀ (Z t)) x u v =
      vacuumPlanarSpatial_labelledContinuousMap B₀ Q :=
    vacuumPlanarSpatial_labelledJet_map B₀ Z x u v hZ
  change Tendsto (fun j => vacuumPlanarSpatial_labelledJet (fun t => B j (Z t)) x u v)
    l (𝓝 (vacuumPlanarSpatial_labelledJet (fun t => B₀ (Z t)) x u v))
  simp_rw [hq,hq₀]
  exact fieldMomentLimit_labelled B B₀ hB Q

end TiltedIsing.Impl.RG.Packet3

