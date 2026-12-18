-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceUVWindowScalarFactor
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumAllWordFiniteMoment
import all TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumAllWordFiniteMoment
import all TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumSpatialFiniteMoment
import all TiltedIsing.Impl.RG.JetKernelFiniteVolumeBBFResummation
import all TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumAllWordLabelledActivity
import all TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumAllWordLabelledCompensated
import TiltedIsing.Impl.RG.CommonSignedTreeTorusUVPartition
import all TiltedIsing.Impl.RG.CommonSignedTreeTorusUVShell
import Mathlib.Tactic

/-! # Scalar of the first compensated activity on a finite jet section -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Filter Grassmann
open scoped FirstSourceGaussianBanach Topology

noncomputable local instance correctionActivityRing (n : ℕ) : IsTopologicalRing (Algebra n) :=
  @NonUnitalSeminormedRing.toIsTopologicalRing (Algebra n) inferInstance

noncomputable local instance correctionActivitySMul (n : ℕ) : ContinuousSMul ℂ (Algebra n) :=
  (IsBoundedSMul.of_norm_smul_le (FirstSourceGaussianBanach.externalAlgebra n).norm_smul_le).continuousSMul

local instance correctionActivityOne (n : ℕ) : NormOneClass (Algebra n) :=
  FirstSourceGaussianBanach.externalOne n

/-- At cutoff zero the correction scalar is evaluated on the connected
outer activity with the compensator inserted once. The factorization
holds in the full labelled jet, so no convergence on a larger disc is
required to replace the finite correction input in the based readout. -/
theorem physicalT3_nativeUV_correctionWindowTaylor_eq_of_outerActivity
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    {n d : ℕ} (fast : Matrix (Fin n) (Fin n) ℂ)
    (C J : Matrix (Fin d) (Fin d) ℂ) (lift : GeneratorSpace n →ₗ[ℂ] GeneratorSpace d)
    (X₀ : X → Algebra n) (X₁ : X → Algebra d) (x : X) (m : ℕ) (v : Fin m → X)
    (hX₀ : AnalyticAt ℂ X₀ x) (hX₁ : AnalyticAt ℂ X₁ x)
    (N₀ N₁ : ℕ) (hN₀ : ∀ t, X₀ t^N₀ = 0) (hN₁ : ∀ t, X₁ t^N₁ = 0)
    (hEven : ∀ t, GrassmannEven (NormedSpace.exp (X₀ t))) :
    let F := vacuumPlanarSpatial_shellMomentLinear fast LinearMap.id lift
    let Y t := F (NormedSpace.exp (X₀ t))
    let P (r : ℕ) t := vacuumPlanarSpatial_positivePart d (firstSourceOrdinaryLogCoefficient
      (firstSourceExternalMomentSeries F.toLinearMap (X₀ t)) (r+1))
    let input t := finiteVolumeConnectedInteraction ((grassmannScalarPart d (Y t))⁻¹ • Y t)
      + bilinearForm d J
    let R t := gaussianCovarianceFunctional C (IsNilpotent.exp (input t))
    let Z t := gaussianCovarianceFunctional C (NormedSpace.exp (X₁ t))
    HasSum (fun r => allWordLabelledJet x m v (P r))
      (allWordLabelledJet x m v X₁ - allWordLabelledJet x m v (fun _ => bilinearForm d J)) →
    grassmannScalarPart d (Y x) ≠ 0 → Z x ≠ 0 →
    iteratedFDeriv ℂ m (fun t => Complex.log (R t / R x)) x v =
      iteratedFDeriv ℂ m (fun t => Complex.log (Z t / Z x)) x v := by
  intro F Y P input R Z hSum hY₀ hZ
  let ε : Algebra d →ₐ[ℂ] ℂ := ExteriorAlgebra.algebraMapInv
  let π := (Algebra.ofId ℂ (Algebra d)).comp ε
  let q := bilinearForm d J
  let A := allWordLabelledJet x m v X₁
  let j := allWordLabelledJet x m v (fun _ => q)
  let Y' := allWordLabelledJet x m v Y
  letI correctionActivityReal := NormedSpace.restrictScalars ℝ ℂ (Algebra d)
  letI correctionActivityFinite : FiniteDimensional ℝ (Algebra d) :=
    FiniteDimensional.trans ℝ ℂ (Algebra d)
  have hε : Continuous ε := ε.toLinearMap.continuous_of_finiteDimensional
  have hPos (a : Algebra d) : vacuumPlanarSpatial_positivePart d a = a - π a := by
    change a - (Algebra.linearMap ℂ (Algebra d)) (grassmannScalarPart d a) = _
    rw [grassmannScalarPart_eq_augmentation]
    rfl
  have hAbs := @allWordLabelledJet_norm_summable_of_hasSum _ _ correctionActivityReal
    correctionActivityFinite _ _ _ hSum
  have hF : F 1 = 1 := vacuumPlanarSpatial_shellMomentLinear_one fast _ _
  have hFactor : Y' = allWordLabelledJetAlgebraMap π m Y' * NormedSpace.exp (A-j) := by
    have hFac := @allWordLabelledActivity_moment_factor X (Algebra n) _ _
      (FirstSourceGaussianBanach.externalRing n) (FirstSourceGaussianBanach.externalAlgebra n)
      (FirstSourceGaussianBanach.externalComplete n)
      (Algebra d) (FirstSourceGaussianBanach.externalRing d) (FirstSourceGaussianBanach.externalOne d)
      (FirstSourceGaussianBanach.externalAlgebra d) (FirstSourceGaussianBanach.externalComplete d)
      F hF π ((continuous_algebraMap ℂ (Algebra d)).comp hε) (fun a b => Algebra.commutes (ε a) b)
      x m v X₀ hX₀ N₀ hN₀ (A-j)
    simp only [P, hPos] at hSum hAbs
    exact hFac hAbs hSum
  let Yc t := Y t * bilinearExp d J
  have hY : AnalyticAt ℂ Y x := (F.analyticAt _).comp
    ((NormedSpace.exp_analytic (𝕂 := ℂ) (X₀ x)).comp hX₀)
  have hYc : AnalyticAt ℂ Yc x := hY.mul analyticAt_const
  have hq : IsNilpotent q := ⟨_, bilinearForm_pow_eq_zero J⟩
  have hB : NormedSpace.exp q = bilinearExp d J := by
    rw [finiteVolume_exp_eq_nilpotent_exp _ hq, Dimers.bipartiteBilinearExp_eq_nilpotent_exp]
  have hJ : allWordLabelledJet x m v (fun _ : X => bilinearExp d J) = NormedSpace.exp j := by
    rw [← hB]
    obtain ⟨k, hk⟩ := hq
    exact allWordLabelledJet_exp_of_pow_eq_zero x m v (fun _ => q) analyticAt_const k (fun _ => hk)
  have hPiJ : allWordLabelledJetAlgebraMap π m (NormedSpace.exp j) = 1 := by
    rw [← hJ, ← allWordLabelledJet_mapAlgebra π
      ((continuous_algebraMap ℂ (Algebra d)).comp hε) x m v _ analyticAt_const]
    have hπ : π (bilinearExp d J) = 1 := by
      have h₀ := isNilpotent_iff_eq_zero.mp (hq.map ε)
      rw [Dimers.bipartiteBilinearExp_eq_nilpotent_exp]
      change algebraMap ℂ (Algebra d) (ε (IsNilpotent.exp q)) = 1
      rw [IsNilpotent.map_exp hq, h₀, IsNilpotent.exp_zero, map_one]
    change allWordLabelledJet x m v (fun _ => π (bilinearExp d J)) = 1
    rw [hπ]
    exact allWordLabelledJet_one x m v
  have hComm := (allWordLabelledJet_constant_commute x m v q (bilinearForm_commute J) (A-j)).symm
  letI correctionActivityJetRational := NormedAlgebra.restrictScalars ℚ ℂ (AllWordLabelledJet (Algebra d) m)
  have hYcFactor : allWordLabelledJet x m v Yc =
      allWordLabelledJetAlgebraMap π m (allWordLabelledJet x m v Yc) * NormedSpace.exp A := by
    rw [show allWordLabelledJet x m v Yc = Y' * NormedSpace.exp j from
      (allWordLabelledJet_mul x m v Y _ hY analyticAt_const).trans (congrArg (Y' * ·) hJ),
      map_mul, hPiJ, mul_one]
    conv_lhs => rw [hFactor]
    rw [mul_assoc, ← NormedSpace.exp_add_of_commute hComm, sub_add_cancel]
  have hEvenJ : GrassmannEven (bilinearExp d J) := by
    rw [Dimers.bipartiteBilinearExp_eq_nilpotent_exp, grassmannEven_iff_parityMap,
      IsNilpotent.map_exp hq, (grassmannEven_iff_parityMap _).mp (bilinearForm_even J)]
  have hEvenYc (t : X) : GrassmannEven (Yc t) :=
    (shellMoment_even fast LinearMap.id lift (hEven t)).mul hEvenJ
  have hAug (t : X) : grassmannScalarPart d (Yc t) = grassmannScalarPart d (Y t) := by
    have h₀ := isNilpotent_iff_eq_zero.mp (hq.map ε)
    rw [grassmannScalarPart_eq_augmentation]
    change ε (Y t * bilinearExp d J) = ε (Y t)
    rw [Dimers.bipartiteBilinearExp_eq_nilpotent_exp, map_mul, IsNilpotent.map_exp hq, h₀,
      IsNilpotent.exp_zero, mul_one]
  have hLog := allWord_finiteNormalizedMoment_basedLog_eq_of_factor C Yc X₁ x m v
    hYc hEvenYc hX₁ N₁ hN₁ hYcFactor (by rw [hAug]; exact hY₀) hZ
  let Rc t := gaussianCovarianceFunctional C (IsNilpotent.exp (finiteVolumeConnectedInteraction
    ((grassmannScalarPart d (Yc t))⁻¹ • Yc t)))
  have hEq : R =ᶠ[𝓝 x] Rc := by
    filter_upwards [( (grassmannScalarPart d).continuous_of_finiteDimensional.continuousAt.comp
      hY.continuousAt).eventually_ne hY₀] with t ht
    change grassmannScalarPart d (Y t) ≠ 0 at ht
    let U := (grassmannScalarPart d (Y t))⁻¹ • Y t
    have hUnit : grassmannScalarPart d U = 1 := by
      rw [map_smul, smul_eq_mul, inv_mul_cancel₀ ht]
    obtain ⟨hNil, hExp⟩ := finiteVolume_exp_connectedInteraction U
      ((shellMoment_even fast LinearMap.id lift (hEven t)).smul _) hUnit
    have hUnitc : grassmannScalarPart d ((grassmannScalarPart d (Yc t))⁻¹ • Yc t) = 1 := by
      rw [map_smul, smul_eq_mul, hAug, inv_mul_cancel₀ ht]
    have hExpC := (finiteVolume_exp_connectedInteraction _ ((hEvenYc t).smul _) hUnitc).2
    change gaussianCovarianceFunctional C (IsNilpotent.exp (finiteVolumeConnectedInteraction U + q)) = _
    rw [IsNilpotent.exp_add_of_commute ((bilinearForm_commute J _).symm) hNil hq, hExp,
      ← Dimers.bipartiteBilinearExp_eq_nilpotent_exp]
    unfold Rc
    rw [hExpC, hAug, smul_mul_assoc]
  have hGerm : (fun t => Complex.log (R t / R x)) =ᶠ[𝓝 x]
      (fun t => Complex.log (Rc t / Rc x)) := by
    filter_upwards [hEq] with t ht
    rw [ht, hEq.eq_of_nhds]
  rw [(hGerm.iteratedFDeriv ℂ m).eq_of_nhds]
  exact hLog

end TiltedIsing.Impl.RG.Packet3
