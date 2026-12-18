-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumAllWordLabelledNormalization
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumAllWordLabelledCompensated
import all TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumSpatialFiniteMoment
import all TiltedIsing.Impl.RG.CommonSignedTreeTorusUVShell

/-! # Signed readout of the compensated finite moment at every source order -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Filter Grassmann
open scoped FirstSourceGaussianBanach Topology

noncomputable local instance allWordFiniteMomentRing (m : ℕ) : IsTopologicalRing (Algebra m) :=
  @NonUnitalSeminormedRing.toIsTopologicalRing (Algebra m) inferInstance

noncomputable local instance allWordFiniteMomentSMul (m : ℕ) : ContinuousSMul ℂ (Algebra m) :=
  (IsBoundedSMul.of_norm_smul_le
    (FirstSourceGaussianBanach.externalAlgebra m).norm_smul_le).continuousSMul

local instance allWordFiniteMomentOne (m : ℕ) : NormOneClass (Algebra m) :=
  FirstSourceGaussianBanach.externalOne m

private theorem allWordLabelledJet_norm_summable_of_hasSum
    {B : Type*} [NormedRing B] [NormedSpace ℝ B] [FiniteDimensional ℝ B]
    (m : ℕ) (a : ℕ → AllWordLabelledJet B m) (b : AllWordLabelledJet B m)
    (h : HasSum a b) :
    Summable (fun r => ‖a r‖) := by
  induction m with
  | zero =>
    let a' : ℕ → B := a
    let b' : B := b
    have h' : HasSum a' b' := h
    have hs : Summable (fun r => ‖a' r‖) := summable_norm_iff.mpr h'.summable
    exact hs
  | succ m ih =>
    let a' (r : ℕ) : TrivSqZeroExt (AllWordLabelledJet B m) (AllWordLabelledJet B m) := a r
    let b' : TrivSqZeroExt (AllWordLabelledJet B m) (AllWordLabelledJet B m) := b
    have h' : HasSum a' b' := h
    have hf := ih (fun r => (a' r).fst) b'.fst (TrivSqZeroExt.hasSum_fst _ h')
    have hs := ih (fun r => (a' r).snd) b'.snd (TrivSqZeroExt.hasSum_snd _ h')
    change Summable (fun r => ‖a' r‖)
    simpa only [TrivSqZeroExt.norm_def] using hf.add hs

/-- The evaluated compensated finite moment has the scalar part and
the positive exponent of the same labelled correction sum. -/
theorem allWord_finiteMoment_factor_of_activitySums
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    {n d : ℕ} (fast : Matrix (Fin n) (Fin n) ℂ)
    (C J : Matrix (Fin d) (Fin d) ℂ) (lift : GeneratorSpace n →ₗ[ℂ] GeneratorSpace d)
    (X₀ : X → Algebra n) (X₁ : X → Algebra d) (x : X) (m : ℕ) (v : Fin m → X)
    (hX₀ : AnalyticAt ℂ X₀ x) (hX₁ : AnalyticAt ℂ X₁ x)
    (N₀ N₁ : ℕ) (hN₀ : ∀ t, X₀ t^N₀ = 0) (hN₁ : ∀ t, X₁ t^N₁ = 0)
    (a₂ : AllWordLabelledJet (Algebra d) m) :
    let F₀ := vacuumPlanarSpatial_shellMomentLinear fast LinearMap.id lift
    let F₁ := vacuumPlanarSpatial_shellMomentLinear C LinearMap.id LinearMap.id
    let Y₀ t := F₀ (NormedSpace.exp (X₀ t))
    let Y₁ t := F₁ (Y₀ t * bilinearExp d J)
    let P₀ (r : ℕ) t := vacuumPlanarSpatial_positivePart d (firstSourceOrdinaryLogCoefficient
      (firstSourceExternalMomentSeries F₀.toLinearMap (X₀ t)) (r+1))
    let P₁ (r : ℕ) t := vacuumPlanarSpatial_positivePart d (firstSourceOrdinaryLogCoefficient
      (firstSourceExternalMomentSeries F₁.toLinearMap (X₁ t)) (r+1))
    let j := allWordLabelledJet x m v (fun _ : X => bilinearForm d J)
    let a₁ := allWordLabelledJet x m v X₁
    let ε : Algebra d →ₐ[ℂ] ℂ := ExteriorAlgebra.algebraMapInv
    HasSum (fun r => allWordLabelledJet x m v (P₀ r)) (a₁-j) →
    HasSum (fun r => allWordLabelledJet x m v (P₁ r)) a₂ →
    allWordLabelledJetAlgebraMap ε m a₂ = 0 →
    let Z := allWordLabelledJet x m v Y₁
    Z = allWordLabelledJetAlgebraMap ((Algebra.ofId ℂ (Algebra d)).comp ε) m Z * NormedSpace.exp a₂ := by
  intro F₀ F₁ Y₀ Y₁ P₀ P₁ j a₁ ε hOut hCorr hAug Z
  let π := (Algebra.ofId ℂ (Algebra d)).comp ε
  letI allWordFiniteRat : NormedAlgebra ℚ (Algebra d) := NormedAlgebra.restrictScalars ℚ ℂ _
  letI allWordFiniteReal : NormedSpace ℝ (Algebra d) := NormedSpace.restrictScalars ℝ ℂ _
  letI allWordFiniteDimensional : FiniteDimensional ℝ (Algebra d) :=
    FiniteDimensional.trans ℝ ℂ (Algebra d)
  have hε : Continuous ε := ε.toLinearMap.continuous_of_finiteDimensional
  have hPos (a : Algebra d) : vacuumPlanarSpatial_positivePart d a = a - π a := by
    change a - (Algebra.linearMap ℂ (Algebra d)) (grassmannScalarPart d a) = _
    rw [grassmannScalarPart_eq_augmentation]
    rfl
  have hn := bilinearForm_pow_eq_zero J
  have hBin : NormedSpace.exp (bilinearForm d J) = bilinearExp d J := by
    rw [Dimers.bipartiteBilinearExp_eq_nilpotent_exp]
    exact finiteVolume_exp_eq_nilpotent_exp _ ⟨_,hn⟩
  have hFac := @allWord_compensatedMoment_factor_of_activityMass X (Algebra n) (Algebra d) _ _
    (FirstSourceGaussianBanach.externalRing n) (FirstSourceGaussianBanach.externalAlgebra n)
    (FirstSourceGaussianBanach.externalComplete n)
    (FirstSourceGaussianBanach.externalRing d) (FirstSourceGaussianBanach.externalOne d)
    (FirstSourceGaussianBanach.externalAlgebra d) (FirstSourceGaussianBanach.externalComplete d)
    ε hε F₀ F₁
    (vacuumPlanarSpatial_shellMomentLinear_one fast _ _) (vacuumPlanarSpatial_shellMomentLinear_one C _ _)
    X₀ X₁ x m v hX₀ hX₁ N₀ N₁ hN₀ hN₁ (bilinearForm d J) (bilinearForm_commute J) _ hn (bilinearExp d J) hBin a₂
  have hOutAbs := @allWordLabelledJet_norm_summable_of_hasSum _ _ allWordFiniteReal allWordFiniteDimensional _ _ _ hOut
  have hCorrAbs := @allWordLabelledJet_norm_summable_of_hasSum _ _ allWordFiniteReal allWordFiniteDimensional _ _ _ hCorr
  simp only [P₀,P₁,hPos] at hOut hCorr hOutAbs hCorrAbs
  exact hFac hOut hOutAbs hCorr hCorrAbs hAug

/-- Evaluate the outer and correction activity series in the same
finite section, insert the bilinear compensator, and read the based
logarithm on the entire labelled word. -/
theorem allWord_finiteMoment_basedLog_eq_of_activitySums
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    {n d : ℕ} (fast : Matrix (Fin n) (Fin n) ℂ)
    (C H J : Matrix (Fin d) (Fin d) ℂ) (lift : GeneratorSpace n →ₗ[ℂ] GeneratorSpace d)
    (X₀ : X → Algebra n) (X₁ X₂ : X → Algebra d) (x : X) (m : ℕ) (v : Fin m → X)
    (hX₀ : AnalyticAt ℂ X₀ x) (hX₁ : AnalyticAt ℂ X₁ x) (hX₂ : AnalyticAt ℂ X₂ x)
    (N₀ N₁ N₂ : ℕ) (hN₀ : ∀ t, X₀ t^N₀ = 0) (hN₁ : ∀ t, X₁ t^N₁ = 0)
    (hN₂ : ∀ t, X₂ t^N₂ = 0) (hEven : ∀ t, GrassmannEven (NormedSpace.exp (X₀ t))) :
    let F₀ := vacuumPlanarSpatial_shellMomentLinear fast LinearMap.id lift
    let F₁ := vacuumPlanarSpatial_shellMomentLinear C LinearMap.id LinearMap.id
    let F₂ := (gaussianCovarianceFunctional H).toContinuousLinearMap
    let Y₀ t := F₀ (NormedSpace.exp (X₀ t))
    let Y₁ t := F₁ (Y₀ t * bilinearExp d J)
    let Z₂ t := F₂ (NormedSpace.exp (X₂ t))
    let R t := F₂ (IsNilpotent.exp (finiteVolumeConnectedInteraction
      ((grassmannScalarPart d (Y₁ t))⁻¹ • Y₁ t)))
    let P₀ (r : ℕ) t := vacuumPlanarSpatial_positivePart d (firstSourceOrdinaryLogCoefficient
      (firstSourceExternalMomentSeries F₀.toLinearMap (X₀ t)) (r+1))
    let P₁ (r : ℕ) t := vacuumPlanarSpatial_positivePart d (firstSourceOrdinaryLogCoefficient
      (firstSourceExternalMomentSeries F₁.toLinearMap (X₁ t)) (r+1))
    let j := allWordLabelledJet x m v (fun _ : X => bilinearForm d J)
    let a₁ := allWordLabelledJet x m v X₁
    let a₂ := allWordLabelledJet x m v X₂
    HasSum (fun r => allWordLabelledJet x m v (P₀ r)) (a₁-j) →
    HasSum (fun r => allWordLabelledJet x m v (P₁ r)) a₂ →
    allWordLabelledJetAlgebraMap (ExteriorAlgebra.algebraMapInv : Algebra d →ₐ[ℂ] ℂ) m a₂ = 0 →
    grassmannScalarPart d (Y₁ x) ≠ 0 → Z₂ x ≠ 0 →
    iteratedFDeriv ℂ m (fun t => Complex.log (R t / R x)) x v =
      iteratedFDeriv ℂ m (fun t => Complex.log (Z₂ t / Z₂ x)) x v := by
  intro F₀ F₁ F₂ Y₀ Y₁ Z₂ R P₀ P₁ j a₁ a₂ hOut hCorr hAug hBase hZ₂
  have hFactor := allWord_finiteMoment_factor_of_activitySums fast C J lift X₀ X₁ x m v
    hX₀ hX₁ N₀ N₁ hN₀ hN₁ a₂ hOut hCorr hAug
  have hn := bilinearForm_pow_eq_zero J
  have hExp : AnalyticAt ℂ (fun t => NormedSpace.exp (X₀ t)) x :=
    (NormedSpace.exp_analytic (𝕂 := ℂ) (X₀ x)).comp hX₀
  have hY₀ : AnalyticAt ℂ Y₀ x := (F₀.analyticAt _).comp hExp
  have hY₁ : AnalyticAt ℂ Y₁ x := (F₁.analyticAt _).comp (hY₀.mul analyticAt_const)
  have hJ : GrassmannEven (bilinearExp d J) := by
    have hNil : IsNilpotent (bilinearForm d J) := ⟨_,hn⟩
    rw [Dimers.bipartiteBilinearExp_eq_nilpotent_exp,grassmannEven_iff_parityMap,
      IsNilpotent.map_exp hNil,(grassmannEven_iff_parityMap _).mp (bilinearForm_even J)]
  have he (t : X) : GrassmannEven (Y₁ t) :=
    shellMoment_even C LinearMap.id LinearMap.id ((shellMoment_even fast LinearMap.id lift (hEven t)).mul hJ)
  exact allWord_finiteNormalizedMoment_basedLog_eq_of_factor H Y₁ X₂ x m v
    hY₁ he hX₂ N₂ hN₂ hFactor hBase hZ₂

end TiltedIsing.Impl.RG.Packet3

