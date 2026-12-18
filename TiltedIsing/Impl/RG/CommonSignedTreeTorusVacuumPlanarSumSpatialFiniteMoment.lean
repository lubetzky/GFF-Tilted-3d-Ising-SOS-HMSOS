-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumSpatialStageProduct
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumSpatialActivityProjection
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumSpatialCorrectionProjection
public import TiltedIsing.Impl.RG.FirstSourcesGaussianBanach
import all TiltedIsing.Impl.RG.CommonSignedTreeTorusUVShell
import all TiltedIsing.Impl.RG.JetKernelFiniteVolumeBBFResummation
import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumSpatialGerm
import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumWindowConnected
import TiltedIsing.Impl.Reference.GMT17PureLocalGaussianBridge
import Mathlib.Tactic

/-! # The normalized finite Gaussian exponent in two labelled source directions -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Filter Grassmann
open scoped FirstSourceGaussianBanach Topology

noncomputable local instance vacuumPlanarFiniteMomentRing (m : ℕ) : IsTopologicalRing (Algebra m) :=
  @NonUnitalSeminormedRing.toIsTopologicalRing (Algebra m) inferInstance

noncomputable local instance vacuumPlanarFiniteMomentSMul (m : ℕ) : ContinuousSMul ℂ (Algebra m) :=
  (IsBoundedSMul.of_norm_smul_le (FirstSourceGaussianBanach.externalAlgebra m).norm_smul_le).continuousSMul

local instance vacuumPlanarFiniteMomentOne (m : ℕ) : NormOneClass (Algebra m) :=
  FirstSourceGaussianBanach.externalOne m

private theorem vacuumPlanarSpatial_hasSum_labelled_norm {A : Type*}
    [NormedRing A] [NormedSpace ℝ A] [FiniteDimensional ℝ A]
    {a : ℕ → VacuumPlanarSpatialLabelledJet A} {b : VacuumPlanarSpatialLabelledJet A}
    (h : HasSum a b) : Summable (fun r => ‖a r‖) := by
  have hf := TrivSqZeroExt.hasSum_fst _ h
  have hs := TrivSqZeroExt.hasSum_snd _ h
  exact vacuumPlanarSpatial_labelledJet_norm_summable a
    (summable_norm_iff.mpr (TrivSqZeroExt.hasSum_fst _ hf).summable)
    (summable_norm_iff.mpr (TrivSqZeroExt.hasSum_snd _ hf).summable)
    (summable_norm_iff.mpr (TrivSqZeroExt.hasSum_fst _ hs).summable)
    (summable_norm_iff.mpr (TrivSqZeroExt.hasSum_snd _ hs).summable)

/-- The shell moment considered as the original continuous linear map on
the finite Grassmann algebra. -/
@[expose] noncomputable def vacuumPlanarSpatial_shellMomentLinear {n m d : ℕ}
    (C : Matrix (Fin m) (Fin m) ℂ) (p : GeneratorSpace n →ₗ[ℂ] GeneratorSpace m)
    (q : GeneratorSpace n →ₗ[ℂ] GeneratorSpace d) : Algebra n →L[ℂ] Algebra d :=
  ((externalCovarianceFunctional C).comp (ExteriorAlgebra.map (p.prod q)).toLinearMap).toContinuousLinearMap

private theorem vacuumPlanarSpatial_shellMomentLinear_one {n m d : ℕ}
    (C : Matrix (Fin m) (Fin m) ℂ) (p : GeneratorSpace n →ₗ[ℂ] GeneratorSpace m)
    (q : GeneratorSpace n →ₗ[ℂ] GeneratorSpace d) :
    vacuumPlanarSpatial_shellMomentLinear C p q 1 = 1 := by
  change externalCovarianceFunctional C (ExteriorAlgebra.map (p.prod q) 1) = 1
  rw [map_one]
  simpa only [map_one, one_mul, Reference.TwoBlock.gaussianCovarianceFunctional_one', one_smul] using
    externalCovarianceFunctional_separated C (1 : Algebra m) (1 : Algebra d)

private theorem vacuumPlanarSpatial_shell_moment_factor
    {A B : Type*} [NormedAddCommGroup A] [NormedSpace ℂ A]
    [NormedAddCommGroup B] [NormedSpace ℂ B]
    {n m : ℕ} (fast : Matrix (Fin n) (Fin n) ℂ)
    (C J : Matrix (Fin m) (Fin m) ℂ) (lift : GeneratorSpace n →ₗ[ℂ] GeneratorSpace m)
    (X₀ : A → Algebra n) (x u v : A) (hX₀ : AnalyticAt ℂ X₀ x)
    (X₁ : B → Algebra m) (y a b : B) (hX₁ : AnalyticAt ℂ X₁ y)
    (N₀ N₁ : ℕ) (hN₀ : ∀ t, X₀ t ^ N₀ = 0) (hN₁ : ∀ t, X₁ t ^ N₁ = 0)
    (a₂ : VacuumPlanarSpatialLabelledJet (Algebra m)) :
    let F₀ := vacuumPlanarSpatial_shellMomentLinear fast LinearMap.id lift
    let F₁ := vacuumPlanarSpatial_shellMomentLinear C LinearMap.id LinearMap.id
    let Y₀ t := F₀ (NormedSpace.exp (X₀ t))
    let Y₁ t := F₁ (Y₀ t * bilinearExp m J)
    let P₀ (r : ℕ) t := vacuumPlanarSpatial_positivePart m (firstSourceOrdinaryLogCoefficient
      (firstSourceExternalMomentSeries F₀.toLinearMap (X₀ t)) (r+1))
    let P₁ (r : ℕ) t := vacuumPlanarSpatial_positivePart m (firstSourceOrdinaryLogCoefficient
      (firstSourceExternalMomentSeries F₁.toLinearMap (X₁ t)) (r+1))
    let j : VacuumPlanarSpatialLabelledJet (Algebra m) := ⟨⟨bilinearForm m J,0⟩,⟨0,0⟩⟩
    let a₁ := vacuumPlanarSpatial_labelledJet X₁ y a b
    HasSum (fun r => vacuumPlanarSpatial_labelledJet (P₀ r) x u v) (a₁-j) →
    HasSum (fun r => vacuumPlanarSpatial_labelledJet (P₁ r) y a b) a₂ →
    vacuumPlanarSpatial_labelledAlgMap (ExteriorAlgebra.algebraMapInv : Algebra m →ₐ[ℂ] ℂ) a₂ = 0 →
    let ε : Algebra m →ₐ[ℂ] ℂ := ExteriorAlgebra.algebraMapInv
    let π := (Algebra.ofId ℂ (Algebra m)).comp ε
    let ph := vacuumPlanarSpatial_labelledJet Y₁ x u v
    ph = vacuumPlanarSpatial_labelledAlgMap π ph * NormedSpace.exp a₂ := by
  intro F₀ F₁ Y₀ Y₁ P₀ P₁ j a₁ hOut hCorr hAug ε π ph
  letI finiteMomentRat : NormedAlgebra ℚ (Algebra m) := NormedAlgebra.restrictScalars ℚ ℂ _
  letI finiteMomentReal : NormedSpace ℝ (Algebra m) := NormedSpace.restrictScalars ℝ ℂ _
  letI finiteMomentFinite : FiniteDimensional ℝ (Algebra m) := FiniteDimensional.trans ℝ ℂ (Algebra m)
  have hε : Continuous ε := ε.toLinearMap.continuous_of_finiteDimensional
  have hJ := bilinearForm_even J
  have hNil := bilinearForm_pow_eq_zero J
  have hBin : NormedSpace.exp (bilinearForm m J) = bilinearExp m J := by
    rw [Dimers.bipartiteBilinearExp_eq_nilpotent_exp]
    exact finiteVolume_exp_eq_nilpotent_exp _ ⟨_,hNil⟩
  have hOutAbs := @vacuumPlanarSpatial_hasSum_labelled_norm _ _ finiteMomentReal finiteMomentFinite _ _ hOut
  have hCorrAbs := @vacuumPlanarSpatial_hasSum_labelled_norm _ _ finiteMomentReal finiteMomentFinite _ _ hCorr
  have h := @vacuumPlanarSpatial_compensatedMoment_factor A B (Algebra n) (Algebra m) _ _ _ _
    (FirstSourceGaussianBanach.externalRing n) (FirstSourceGaussianBanach.externalAlgebra n)
    (FirstSourceGaussianBanach.externalComplete n)
    (FirstSourceGaussianBanach.externalRing m) (FirstSourceGaussianBanach.externalOne m)
    (FirstSourceGaussianBanach.externalAlgebra m) finiteMomentRat (FirstSourceGaussianBanach.externalComplete m)
    ε hε F₀ F₁
    (vacuumPlanarSpatial_shellMomentLinear_one fast _ _) (vacuumPlanarSpatial_shellMomentLinear_one C _ _)
    X₀ x u v hX₀ X₁ y a b hX₁ N₀ N₁ hN₀ hN₁ (bilinearForm m J) hJ.commute _ hNil
    (bilinearExp m J) hBin a₂
  have hPos (a : Algebra m) : vacuumPlanarSpatial_positivePart m a = a - π a := by
    change a - (Algebra.linearMap ℂ (Algebra m)) (grassmannScalarPart m a) = _
    rw [grassmannScalarPart_eq_augmentation]
    rfl
  dsimp only [P₀, P₁] at hOut hOutAbs hCorr hCorrAbs
  simp only [hPos] at hOut hOutAbs hCorr hCorrAbs
  exact h hOut hOutAbs hCorr hCorrAbs hAug

private theorem vacuumPlanarSpatial_normalized_moment_log
    {A D : Type*} [NormedAddCommGroup A] [NormedSpace ℂ A]
    [NormedAddCommGroup D] [NormedSpace ℂ D] {m : ℕ}
    (H : Matrix (Fin m) (Fin m) ℂ) (Y₁ : A → Algebra m) (x u v : A)
    (hYa : AnalyticAt ℂ Y₁ x) (hEven : ∀ t, GrassmannEven (Y₁ t))
    (X₂ : D → Algebra m) (z c d : D) (hX₂ : AnalyticAt ℂ X₂ z)
    (N₂ : ℕ) (hN₂ : ∀ t, X₂ t ^ N₂ = 0) :
    let F₂ := (gaussianCovarianceFunctional H).toContinuousLinearMap
    let Z₂ t := F₂ (NormedSpace.exp (X₂ t))
    let R t := F₂ (IsNilpotent.exp (finiteVolumeConnectedInteraction
      ((grassmannScalarPart m (Y₁ t))⁻¹ • Y₁ t)))
    let ε : Algebra m →ₐ[ℂ] ℂ := ExteriorAlgebra.algebraMapInv
    let π := (Algebra.ofId ℂ (Algebra m)).comp ε
    let ph := vacuumPlanarSpatial_labelledJet Y₁ x u v
    let a₂ := vacuumPlanarSpatial_labelledJet X₂ z c d
    ph = vacuumPlanarSpatial_labelledAlgMap π ph * NormedSpace.exp a₂ →
    grassmannScalarPart m (Y₁ x) ≠ 0 →
    Z₂ z ≠ 0 →
    sourceDirectionalDerivative [u,v] (fun t => Complex.log (R t / R x)) x =
      sourceDirectionalDerivative [c,d] (fun t => Complex.log (Z₂ t / Z₂ z)) z := by
  intro F₂ Z₂ R ε π p a₂ hFac hBase hZ₂ne
  let ph (Y : A → Algebra m) := vacuumPlanarSpatial_labelledJet Y x u v
  have hε : Continuous ε := ε.toLinearMap.continuous_of_finiteDimensional
  have hB : ε (Y₁ x) ≠ 0 := by
    intro he
    apply hBase
    rw [grassmannScalarPart_eq_augmentation]
    exact he
  let U (t : A) := (ε (Y₁ t))⁻¹ • Y₁ t
  have hU : ph U = NormedSpace.exp a₂ :=
    vacuumPlanarSpatial_labelledJet_normalize_of_factor ε hε Y₁ x u v hYa hB _ hFac
  let εL : Algebra m →L[ℂ] ℂ := ⟨ε.toLinearMap,hε⟩
  let ι : ℂ →L[ℂ] Algebra m := (Algebra.linearMap ℂ (Algebra m)).toContinuousLinearMap
  have hi : AnalyticAt ℂ (fun t => ι ((ε (Y₁ t))⁻¹)) x :=
    (ι.analyticAt _).comp (((εL.analyticAt _).comp hYa).inv hB)
  have hUa : AnalyticAt ℂ U x := by
    have h := hi.mul hYa
    refine h.congr (Eventually.of_forall (fun t => ?_))
    exact (Algebra.smul_def ((ε (Y₁ t))⁻¹) (Y₁ t)).symm
  have hR : R =ᶠ[𝓝 x] F₂ ∘ U := by
    have ha : ContinuousAt (fun t => ε (Y₁ t)) x := hε.continuousAt.comp hYa.continuousAt
    filter_upwards [ha.eventually_ne hB] with t ht
    have hz : grassmannScalarPart m (U t) = 1 := by
      rw [grassmannScalarPart_eq_augmentation]
      change ε ((ε (Y₁ t))⁻¹ • Y₁ t) = 1
      rw [map_smul, smul_eq_mul, inv_mul_cancel₀ ht]
    have hn := (finiteVolume_exp_connectedInteraction (U t) ((hEven t).smul _) hz).2
    change F₂ (IsNilpotent.exp (finiteVolumeConnectedInteraction
      ((grassmannScalarPart m (Y₁ t))⁻¹ • Y₁ t))) = F₂ (U t)
    rw [grassmannScalarPart_eq_augmentation]
    exact congrArg F₂ hn
  have hJet : vacuumPlanarSpatial_labelledJet R x u v = vacuumPlanarSpatial_labelledJet Z₂ z c d := by
    refine (vacuumPlanarSpatial_labelledJet_congr u v hR).trans ?_
    exact (vacuumPlanarSpatial_labelledJet_map F₂ U x u v hUa).trans
      ((congrArg (vacuumPlanarSpatial_labelledMap F₂.toLinearMap) hU).trans
        (vacuumPlanarSpatial_labelledJet_evaluatedMoment F₂ X₂ z c d hX₂ N₂ hN₂).symm)
  have hZ₂ : AnalyticAt ℂ Z₂ z := (F₂.analyticAt _).comp
    ((NormedSpace.exp_analytic (𝕂 := ℂ) (X₂ z)).comp hX₂)
  have hRa : AnalyticAt ℂ R x := ((F₂.analyticAt _).comp hUa).congr hR.symm
  exact (vacuumPlanarSpatial_labelledJet_basedLog_congr Z₂ R z c d x u v
    hZ₂ hRa hZ₂ne hJet.symm).symm

/-- Compare the two-source jets after evaluating the outer and correction
activities on the same compensated finite Grassmann polynomial. -/
theorem vacuumPlanarSpatial_finiteMoment_basedLog_eq
    {A B D : Type*} [NormedAddCommGroup A] [NormedSpace ℂ A]
    [NormedAddCommGroup B] [NormedSpace ℂ B] [NormedAddCommGroup D] [NormedSpace ℂ D]
    {n m : ℕ} (fast : Matrix (Fin n) (Fin n) ℂ)
    (C H J : Matrix (Fin m) (Fin m) ℂ) (lift : GeneratorSpace n →ₗ[ℂ] GeneratorSpace m)
    (X₀ : A → Algebra n) (x u v : A) (hX₀ : AnalyticAt ℂ X₀ x)
    (X₁ : B → Algebra m) (y a b : B) (hX₁ : AnalyticAt ℂ X₁ y)
    (X₂ : D → Algebra m) (z c d : D) (hX₂ : AnalyticAt ℂ X₂ z)
    (N₀ N₁ N₂ : ℕ) (hN₀ : ∀ t, X₀ t ^ N₀ = 0) (hN₁ : ∀ t, X₁ t ^ N₁ = 0)
    (hN₂ : ∀ t, X₂ t ^ N₂ = 0) (hEven : ∀ t, GrassmannEven (NormedSpace.exp (X₀ t))) :
    let F₀ := vacuumPlanarSpatial_shellMomentLinear fast LinearMap.id lift
    let F₁ := vacuumPlanarSpatial_shellMomentLinear C LinearMap.id LinearMap.id
    let F₂ := (gaussianCovarianceFunctional H).toContinuousLinearMap
    let Y₀ t := F₀ (NormedSpace.exp (X₀ t))
    let Y₁ t := F₁ (Y₀ t * bilinearExp m J)
    let Z₂ t := F₂ (NormedSpace.exp (X₂ t))
    let R t := F₂ (IsNilpotent.exp (finiteVolumeConnectedInteraction
      ((grassmannScalarPart m (Y₁ t))⁻¹ • Y₁ t)))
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
    Z₂ z ≠ 0 →
    sourceDirectionalDerivative [u,v] (fun t => Complex.log (R t / R x)) x =
      sourceDirectionalDerivative [c,d] (fun t => Complex.log (Z₂ t / Z₂ z)) z := by
  intro F₀ F₁ F₂ Y₀ Y₁ Z₂ R P₀ P₁ j a₁ a₂ hOut hCorr hAug hBase hZ₂ne
  have hFac := vacuumPlanarSpatial_shell_moment_factor fast C J lift
    X₀ x u v hX₀ X₁ y a b hX₁ N₀ N₁ hN₀ hN₁ a₂ hOut hCorr hAug
  have hExp : AnalyticAt ℂ (fun t => NormedSpace.exp (X₀ t)) x :=
    (NormedSpace.exp_analytic (𝕂 := ℂ) (X₀ x)).comp hX₀
  have hY₀ : AnalyticAt ℂ Y₀ x := (F₀.analyticAt _).comp hExp
  have hY₁ : AnalyticAt ℂ Y₁ x := (F₁.analyticAt _).comp (hY₀.mul analyticAt_const)
  have hJ : GrassmannEven (bilinearExp m J) := by
    have hn : IsNilpotent (bilinearForm m J) := ⟨_,bilinearForm_pow_eq_zero J⟩
    rw [Dimers.bipartiteBilinearExp_eq_nilpotent_exp, grassmannEven_iff_parityMap,
      IsNilpotent.map_exp hn, (grassmannEven_iff_parityMap _).mp (bilinearForm_even J)]
  have he (t : A) : GrassmannEven (Y₁ t) := by
    have h₀ := shellMoment_even fast LinearMap.id lift (hEven t)
    exact shellMoment_even C LinearMap.id LinearMap.id (h₀.mul hJ)
  exact vacuumPlanarSpatial_normalized_moment_log H Y₁ x u v hY₁ he
    X₂ z c d hX₂ N₂ hN₂ hFac hBase hZ₂ne

end TiltedIsing.Impl.RG.Packet3

