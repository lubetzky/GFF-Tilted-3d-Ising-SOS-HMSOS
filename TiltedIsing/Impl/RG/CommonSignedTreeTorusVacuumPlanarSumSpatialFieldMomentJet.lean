-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumSpatialFieldLogJet
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumSpatialFiniteMoment
import all TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumSpatialFiniteMoment

/-! # The finite field moment after outer and correction activity evaluation -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Grassmann
open scoped FirstSourceGaussianBanach

noncomputable local instance fieldMomentJetRing (n : ℕ) : IsTopologicalRing (Algebra n) :=
  @NonUnitalSeminormedRing.toIsTopologicalRing (Algebra n) inferInstance

noncomputable local instance fieldMomentJetSMul (n : ℕ) : ContinuousSMul ℂ (Algebra n) :=
  (IsBoundedSMul.of_norm_smul_le
    (FirstSourceGaussianBanach.externalAlgebra n).norm_smul_le).continuousSMul

private theorem fieldNormalized_analyticAt
    {A : Type*} [NormedAddCommGroup A] [NormedSpace ℂ A] {n : ℕ}
    (Y : A → Algebra n) (x : A) (hY : AnalyticAt ℂ Y x)
    (hBase : grassmannScalarPart n (Y x) ≠ 0) :
    AnalyticAt ℂ (fun t => (grassmannScalarPart n (Y t))⁻¹ • Y t) x := by
  let ψ := (grassmannScalarPart n).toContinuousLinearMap
  let ι : ℂ →L[ℂ] Algebra n := (Algebra.linearMap ℂ (Algebra n)).toContinuousLinearMap
  have hInv : AnalyticAt ℂ (fun t => (ψ (Y t))⁻¹) x :=
    ((ψ.analyticAt _).comp hY).inv hBase
  have hMul := ((ι.analyticAt _).comp hInv).mul hY
  refine hMul.congr (Filter.Eventually.of_forall fun t => ?_)
  exact (Algebra.smul_def ((grassmannScalarPart n (Y t))⁻¹) (Y t)).symm

private theorem fieldNormalizedJet_eq_of_scalarFactor
    {A B : Type*} [NormedAddCommGroup A] [NormedSpace ℂ A]
    [NormedAddCommGroup B] [NormedSpace ℂ B] {n : ℕ}
    (Y : A → Algebra n) (x u v : A) (hY : AnalyticAt ℂ Y x)
    (Z : B → Algebra n) (y a b : B) (hZ : AnalyticAt ℂ Z y)
    (q : VacuumPlanarSpatialLabelledJet ℂ) (hq : q.fst.fst ≠ 0)
    (hBase : grassmannScalarPart n (Z y) ≠ 0)
    (h : vacuumPlanarSpatial_labelledJet Y x u v =
      vacuumPlanarSpatial_labelledAlgMap (Algebra.ofId ℂ (Algebra n)) q *
        vacuumPlanarSpatial_labelledJet Z y a b) :
    vacuumPlanarSpatial_labelledJet
        (fun t => (grassmannScalarPart n (Y t))⁻¹ • Y t) x u v =
      vacuumPlanarSpatial_labelledJet
        (fun t => (grassmannScalarPart n (Z t))⁻¹ • Z t) y a b := by
  let ε : Algebra n →ₐ[ℂ] ℂ := ExteriorAlgebra.algebraMapInv
  let jε := vacuumPlanarSpatial_labelledAlgMap ε
  let jι := vacuumPlanarSpatial_labelledAlgMap (Algebra.ofId ℂ (Algebra n))
  let Yj := vacuumPlanarSpatial_labelledJet Y x u v
  let Zj := vacuumPlanarSpatial_labelledJet Z y a b
  let Zn (t : B) := (ε (Z t))⁻¹ • Z t
  let Znj := vacuumPlanarSpatial_labelledJet Zn y a b
  have hε : Continuous ε := ε.toLinearMap.continuous_of_finiteDimensional
  let εL : Algebra n →L[ℂ] ℂ := ⟨ε.toLinearMap,hε⟩
  let ιL : ℂ →L[ℂ] Algebra n := (Algebra.linearMap ℂ (Algebra n)).toContinuousLinearMap
  have hScalar (w : VacuumPlanarSpatialLabelledJet ℂ) : jε (jι w) = w := by
    apply TrivSqZeroExt.ext <;> apply TrivSqZeroExt.ext <;> exact ε.commutes _
  have hAug : jε Yj = q * jε Zj := by
    change Yj = jι q * Zj at h
    rw [h, map_mul, hScalar]
  have hZ₀ : ε (Z y) ≠ 0 := by
    rw [grassmannScalarPart_eq_augmentation] at hBase
    exact hBase
  have hY₀ : ε (Y x) ≠ 0 := by
    have hY₀ := congrArg (fun w : VacuumPlanarSpatialLabelledJet ℂ => w.fst.fst) hAug
    change ε (Y x) = q.fst.fst * ε (Z y) at hY₀
    rw [hY₀]
    exact mul_ne_zero hq hZ₀
  have ha : AnalyticAt ℂ (fun t => ε (Z t)) y := (εL.analyticAt _).comp hZ
  have hN : AnalyticAt ℂ Zn y := by
    refine (fieldNormalized_analyticAt Z y hZ hBase).congr
      (Filter.Eventually.of_forall fun t => ?_)
    exact congrArg (fun s : ℂ => s⁻¹ • Z t)
      (DFunLike.congr_fun (grassmannScalarPart_eq_augmentation n) (Z t))
  have hId : (fun t => ιL (ε (Z t)) * Zn t) =ᶠ[nhds y] Z := by
    filter_upwards [ha.continuousAt.eventually_ne hZ₀] with t ht
    change algebraMap ℂ (Algebra n) (ε (Z t)) * ((ε (Z t))⁻¹ • Z t) = Z t
    rw [Algebra.smul_def, ← mul_assoc, ← map_mul, mul_inv_cancel₀ ht, map_one, one_mul]
  have hMap : vacuumPlanarSpatial_labelledJet (fun t => ιL (ε (Z t))) y a b = jι (jε Zj) :=
    (vacuumPlanarSpatial_labelledJet_map ιL (fun t => ε (Z t)) y a b ha).trans
      (congrArg (vacuumPlanarSpatial_labelledMap ιL.toLinearMap)
        (vacuumPlanarSpatial_labelledJet_map εL Z y a b hZ))
  have hFactorZ : Zj = jι (jε Zj) * Znj := by
    exact (vacuumPlanarSpatial_labelledJet_congr a b hId).symm.trans
      ((vacuumPlanarSpatial_labelledJet_mul (fun t => ιL (ε (Z t))) Zn y a b
        ((ιL.analyticAt _).comp ha) hN).trans
        (congrArg (fun j => j * Znj) hMap))
  have hFactorY : Yj = jι (jε Yj) * Znj := by
    rw [hAug, map_mul, mul_assoc, ← hFactorZ]
    exact h
  simp only [grassmannScalarPart_eq_augmentation]
  exact vacuumPlanarSpatial_labelledJet_normalize_of_factor ε hε Y x u v hY hY₀ Znj hFactorY

/-- Evaluate the outer and correction activities before taking the
projected finite connected field jet. The native linear moment transports
the same scalar factor, which cancels against the native augmentation. -/
theorem vacuumPlanarSpatial_finiteFieldMoment_logJet_eq
    {A B D : Type*} [NormedAddCommGroup A] [NormedSpace ℂ A]
    [NormedAddCommGroup B] [NormedSpace ℂ B] [NormedAddCommGroup D] [NormedSpace ℂ D]
    {n m k : ℕ} (fast : Matrix (Fin n) (Fin n) ℂ)
    (C H J : Matrix (Fin m) (Fin m) ℂ) (lift : GeneratorSpace n →ₗ[ℂ] GeneratorSpace m)
    (emit : GeneratorSpace m →ₗ[ℂ] GeneratorSpace k)
    (X₀ : A → Algebra n) (x u v : A) (hX₀ : AnalyticAt ℂ X₀ x)
    (X₁ : B → Algebra m) (y a b : B) (hX₁ : AnalyticAt ℂ X₁ y)
    (X₂ : D → Algebra m) (z c d : D) (hX₂ : AnalyticAt ℂ X₂ z)
    (N₀ N₁ N₂ : ℕ) (hN₀ : ∀ t, X₀ t ^ N₀ = 0) (hN₁ : ∀ t, X₁ t ^ N₁ = 0)
    (hN₂ : ∀ t, X₂ t ^ N₂ = 0) :
    let F₀ := vacuumPlanarSpatial_shellMomentLinear fast LinearMap.id lift
    let F₁ := vacuumPlanarSpatial_shellMomentLinear C LinearMap.id LinearMap.id
    let F₂ := vacuumPlanarSpatial_shellMomentLinear H LinearMap.id emit
    let Y₁ t := F₁ (F₀ (NormedSpace.exp (X₀ t)) * bilinearExp m J)
    let Y t := F₂ (Y₁ t)
    let Z t := F₂ (NormedSpace.exp (X₂ t))
    let P₀ (r : ℕ) t := vacuumPlanarSpatial_positivePart m (firstSourceOrdinaryLogCoefficient
      (firstSourceExternalMomentSeries F₀.toLinearMap (X₀ t)) (r+1))
    let P₁ (r : ℕ) t := vacuumPlanarSpatial_positivePart m (firstSourceOrdinaryLogCoefficient
      (firstSourceExternalMomentSeries F₁.toLinearMap (X₁ t)) (r+1))
    let j : VacuumPlanarSpatialLabelledJet (Algebra m) := ⟨⟨bilinearForm m J,0⟩,⟨0,0⟩⟩
    let a₁ := vacuumPlanarSpatial_labelledJet X₁ y a b
    let a₂ := vacuumPlanarSpatial_labelledJet X₂ z c d
    HasSum (fun r => vacuumPlanarSpatial_labelledJet (P₀ r) x u v) (a₁-j) →
    HasSum (fun r => vacuumPlanarSpatial_labelledJet (P₁ r) y a b) a₂ →
    vacuumPlanarSpatial_labelledAlgMap (ExteriorAlgebra.algebraMapInv : Algebra m →ₐ[ℂ] ℂ) a₂ = 0 →
    grassmannScalarPart m (Y₁ x) ≠ 0 →
    grassmannScalarPart k (Z z) ≠ 0 →
    let log (M : Algebra k) :=
      finiteVolumeConnectedInteraction ((grassmannScalarPart k M)⁻¹ • M)
    vacuumPlanarSpatial_labelledJet (fun t => log (Y t)) x u v =
      vacuumPlanarSpatial_labelledJet (fun t => log (Z t)) z c d := by
  intro F₀ F₁ F₂ Y₁ Y Z P₀ P₁ j a₁ a₂ hOut hCorr hAug hBase hZBase log
  let ε : Algebra m →ₐ[ℂ] ℂ := ExteriorAlgebra.algebraMapInv
  let q := vacuumPlanarSpatial_labelledAlgMap ε (vacuumPlanarSpatial_labelledJet Y₁ x u v)
  have hq : q.fst.fst ≠ 0 := by
    change ε (Y₁ x) ≠ 0
    rw [grassmannScalarPart_eq_augmentation] at hBase
    exact hBase
  have hFac := vacuumPlanarSpatial_shell_moment_factor fast C J lift X₀ x u v hX₀ X₁ y a b hX₁
    N₀ N₁ hN₀ hN₁ a₂ hOut hCorr hAug
  have h₁ : AnalyticAt ℂ Y₁ x :=
    (F₁.analyticAt _).comp (((F₀.analyticAt _).comp
      ((NormedSpace.exp_analytic (𝕂 := ℂ) (X₀ x)).comp hX₀)).mul analyticAt_const)
  have hY : AnalyticAt ℂ Y x := (F₂.analyticAt _).comp h₁
  have hZ : AnalyticAt ℂ Z z :=
    (F₂.analyticAt _).comp ((NormedSpace.exp_analytic (𝕂 := ℂ) (X₂ z)).comp hX₂)
  have hProduct : vacuumPlanarSpatial_labelledJet Y x u v =
      vacuumPlanarSpatial_labelledAlgMap (Algebra.ofId ℂ (Algebra k)) q *
        vacuumPlanarSpatial_labelledJet Z z c d := by
    have hFac' : vacuumPlanarSpatial_labelledJet Y₁ x u v =
        vacuumPlanarSpatial_labelledAlgMap (Algebra.ofId ℂ (Algebra m)) q * NormedSpace.exp a₂ :=
      hFac
    have hZJet : vacuumPlanarSpatial_labelledJet Z z c d =
        vacuumPlanarSpatial_labelledMap F₂.toLinearMap (NormedSpace.exp a₂) :=
      vacuumPlanarSpatial_labelledJet_evaluatedMoment F₂ X₂ z c d hX₂ N₂ hN₂
    exact (vacuumPlanarSpatial_labelledJet_map F₂ Y₁ x u v h₁).trans
      ((congrArg (vacuumPlanarSpatial_labelledMap F₂.toLinearMap) hFac').trans
        ((vacuumPlanarSpatial_labelledMap_scalar_mul F₂.toLinearMap q (NormedSpace.exp a₂)).trans
          (congrArg (fun j => _ * j) hZJet.symm)))
  have hJet := fieldNormalizedJet_eq_of_scalarFactor Y x u v hY Z z c d hZ q hq hZBase hProduct
  have hYBase : grassmannScalarPart k (Y x) ≠ 0 := by
    have hYBase := congrArg (fun a : VacuumPlanarSpatialLabelledJet (Algebra k) =>
      grassmannScalarPart k a.fst.fst) hProduct
    change grassmannScalarPart k (Y x) =
      grassmannScalarPart k (algebraMap ℂ (Algebra k) q.fst.fst * Z z) at hYBase
    rw [hYBase, ← Algebra.smul_def, map_smul, smul_eq_mul]
    exact mul_ne_zero hq hZBase
  exact vacuumPlanarSpatial_labelledFieldLog_eq_of_momentJet_eq _ x u v
    (fieldNormalized_analyticAt Y x hY hYBase) _ z c d
    (fieldNormalized_analyticAt Z z hZ hZBase) hJet

end TiltedIsing.Impl.RG.Packet3

