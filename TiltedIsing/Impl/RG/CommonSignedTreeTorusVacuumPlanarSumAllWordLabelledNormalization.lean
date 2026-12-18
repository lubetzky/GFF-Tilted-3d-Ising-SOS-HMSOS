-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumAllWordLabelledActivity
import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumAllWordLabelledLogCongr
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumSpatialFiniteMoment
import all TiltedIsing.Impl.RG.JetKernelFiniteVolumeBBFResummation
import TiltedIsing.Impl.Grassmann.Even

/-! # The normalized physical moment on all labelled subwords -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Filter Grassmann
open scoped FirstSourceGaussianBanach Topology

private theorem allWordLabelledJet_isUnit_iff_valueCoeff
    {D : Type*} [NormedRing D] (m : ℕ) (z : AllWordLabelledJet D m) :
    IsUnit z ↔ IsUnit (AllWordLabelledJet.coeff m (fun _ => false) z) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    let t : TrivSqZeroExt (AllWordLabelledJet D m) (AllWordLabelledJet D m) := z
    exact TrivSqZeroExt.isUnit_iff_isUnit_fst.trans (ih t.fst)

private theorem allWordLabelledJet_valueCoeff
    {X D : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    [NormedAddCommGroup D] [NormedSpace ℂ D]
    (x : X) (m : ℕ) (v : Fin m → X) (f : X → D) :
    AllWordLabelledJet.coeff m (fun _ => false) (allWordLabelledJet x m v f) = f x := by
  induction m with
  | zero => rfl
  | succ m ih => exact ih (Fin.init v)

/-- Dividing by the actual nonzero scalar augmentation evaluates the
factorization in the full labelled coefficient algebra. -/
theorem allWordLabelledJet_normalize_of_factor
    {X D : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    [NormedRing D] [NormedAlgebra ℂ D] [CompleteSpace D]
    (ε : D →ₐ[ℂ] ℂ) (hε : Continuous ε) (x : X) (m : ℕ) (v : Fin m → X)
    (f : X → D) (hf : AnalyticAt ℂ f x) (h₀ : ε (f x) ≠ 0) (a : AllWordLabelledJet D m) :
    let π := (Algebra.ofId ℂ D).comp ε
    let Y := allWordLabelledJet x m v f
    Y = allWordLabelledJetAlgebraMap π m Y * a →
      allWordLabelledJet x m v (fun t => (ε (f t))⁻¹ • f t) = a := by
  intro π Y hFactor
  let L : D →L[ℂ] ℂ := ⟨ε.toLinearMap,hε⟩
  let ι : ℂ →L[ℂ] D := (Algebra.linearMap ℂ D).toContinuousLinearMap
  let Q (t : X) := (ε (f t))⁻¹ • f t
  have hS : AnalyticAt ℂ (π ∘ f) x := ((ι.analyticAt _).comp (L.analyticAt _)).comp hf
  have hπ : Continuous π := (continuous_algebraMap ℂ D).comp hε
  have hQ : AnalyticAt ℂ Q x := (((L.analyticAt _).comp hf).inv h₀).smul hf
  have hId : (fun t => π (f t) * Q t) =ᶠ[𝓝 x] f := by
    have hneq := ((hε.continuousAt.comp hf.continuousAt).eventually_ne h₀)
    filter_upwards [hneq] with t ht
    change algebraMap ℂ D (ε (f t)) * ((ε (f t))⁻¹ • f t) = f t
    rw [Algebra.smul_def,← mul_assoc,← map_mul,mul_inv_cancel₀ (show ε (f t) ≠ 0 from ht),map_one,one_mul]
  have hProd : allWordLabelledJetAlgebraMap π m Y * allWordLabelledJet x m v Q = Y := by
    rw [← allWordLabelledJet_mapAlgebra π hπ x m v f hf,
      ← allWordLabelledJet_mul x m v (π ∘ f) Q hS hQ]
    exact allWordLabelledJet_congr x m v _ _ hId
  have hUnit : IsUnit (allWordLabelledJetAlgebraMap π m Y) := by
    apply (allWordLabelledJet_isUnit_iff_valueCoeff m _).mpr
    rw [← allWordLabelledJet_mapAlgebra π hπ x m v f hf,allWordLabelledJet_valueCoeff]
    exact (isUnit_iff_ne_zero.mpr h₀).map (Algebra.ofId ℂ D)
  exact hUnit.mul_right_inj.mp (hProd.trans hFactor)

noncomputable local instance allWordNormalizedRing (n : ℕ) : IsTopologicalRing (Algebra n) :=
  @NonUnitalSeminormedRing.toIsTopologicalRing (Algebra n) inferInstance

noncomputable local instance allWordNormalizedSMul (n : ℕ) : ContinuousSMul ℂ (Algebra n) :=
  (IsBoundedSMul.of_norm_smul_le
    (FirstSourceGaussianBanach.externalAlgebra n).norm_smul_le).continuousSMul

/-- Comparing the two finite moments after the scalar augmentation has
been removed gives the signed based-log coefficient on every labelled
word. The hypothesized factor is the one given by the centered activity
identity on the same finite section. -/
theorem allWord_finiteNormalizedMoment_basedLog_eq_of_factor
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] {n : ℕ}
    (H : Matrix (Fin n) (Fin n) ℂ) (Y X₂ : X → Algebra n) (x : X)
    (m : ℕ) (v : Fin m → X)
    (hY : AnalyticAt ℂ Y x) (hEven : ∀ t, GrassmannEven (Y t))
    (hX₂ : AnalyticAt ℂ X₂ x) (N : ℕ) (hN : ∀ t, X₂ t^N = 0) :
    let F := (gaussianCovarianceFunctional H).toContinuousLinearMap
    let R t := F (IsNilpotent.exp (finiteVolumeConnectedInteraction
      ((grassmannScalarPart n (Y t))⁻¹ • Y t)))
    let Z t := F (NormedSpace.exp (X₂ t))
    let ε : Algebra n →ₐ[ℂ] ℂ := ExteriorAlgebra.algebraMapInv
    let π := (Algebra.ofId ℂ (Algebra n)).comp ε
    let Y' := allWordLabelledJet x m v Y
    Y' = allWordLabelledJetAlgebraMap π m Y' * NormedSpace.exp (allWordLabelledJet x m v X₂) →
    grassmannScalarPart n (Y x) ≠ 0 → Z x ≠ 0 →
    iteratedFDeriv ℂ m (fun t => Complex.log (R t / R x)) x v =
      iteratedFDeriv ℂ m (fun t => Complex.log (Z t / Z x)) x v := by
  intro F R Z ε π Y' hFactor hBase hZ
  have hε : Continuous ε := ε.toLinearMap.continuous_of_finiteDimensional
  have h₀ : ε (Y x) ≠ 0 := by
    intro he
    apply hBase
    rw [grassmannScalarPart_eq_augmentation]
    exact he
  let U (t : X) := (ε (Y t))⁻¹ • Y t
  have hU : allWordLabelledJet x m v U = NormedSpace.exp (allWordLabelledJet x m v X₂) :=
    allWordLabelledJet_normalize_of_factor ε hε x m v Y hY h₀ _ hFactor
  let E : Algebra n →L[ℂ] ℂ := ⟨ε.toLinearMap,hε⟩
  let ι : ℂ →L[ℂ] Algebra n := (Algebra.linearMap ℂ (Algebra n)).toContinuousLinearMap
  have hi : AnalyticAt ℂ (fun t => ι ((ε (Y t))⁻¹)) x :=
    (ι.analyticAt _).comp (((E.analyticAt _).comp hY).inv h₀)
  have hUa : AnalyticAt ℂ U x := by
    refine (hi.mul hY).congr (Eventually.of_forall fun t => ?_)
    exact (Algebra.smul_def ((ε (Y t))⁻¹) (Y t)).symm
  have hR : R =ᶠ[𝓝 x] F ∘ U := by
    have hneq := (hε.continuousAt.comp hY.continuousAt).eventually_ne h₀
    filter_upwards [hneq] with t ht
    have hUnit : grassmannScalarPart n (U t) = 1 := by
      rw [grassmannScalarPart_eq_augmentation]
      change ε ((ε (Y t))⁻¹ • Y t) = 1
      rw [map_smul,smul_eq_mul,inv_mul_cancel₀ (show ε (Y t) ≠ 0 from ht)]
    have h := (finiteVolume_exp_connectedInteraction (U t) ((hEven t).smul _) hUnit).2
    change F (IsNilpotent.exp (finiteVolumeConnectedInteraction
      ((grassmannScalarPart n (Y t))⁻¹ • Y t))) = F (U t)
    rw [grassmannScalarPart_eq_augmentation]
    exact congrArg F h
  have hJet : allWordLabelledJet x m v R = allWordLabelledJet x m v Z := by
    have hExp : AnalyticAt ℂ (fun t => NormedSpace.exp (X₂ t)) x :=
      (NormedSpace.exp_analytic (𝕂 := ℂ) (X₂ x)).comp hX₂
    exact (allWordLabelledJet_congr x m v R (F ∘ U) hR).trans
      ((allWordLabelledJet_map F x m v U hUa).trans
        ((congrArg (allWordLabelledJetContinuousMap F m) hU).trans
          ((allWordLabelledJet_map F x m v _ hExp).trans
            (congrArg (allWordLabelledJetContinuousMap F m)
              (allWordLabelledJet_exp_of_pow_eq_zero x m v X₂ hX₂ N hN))).symm))
  have hRa : AnalyticAt ℂ R x := ((F.analyticAt _).comp hUa).congr hR.symm
  have hZa : AnalyticAt ℂ Z x := (F.analyticAt _).comp
    ((NormedSpace.exp_analytic (𝕂 := ℂ) (X₂ x)).comp hX₂)
  exact allWord_basedLog_iteratedFDeriv_eq_of_labelledJet_eq x m v R Z hRa hZa hZ hJet

end TiltedIsing.Impl.RG.Packet3

