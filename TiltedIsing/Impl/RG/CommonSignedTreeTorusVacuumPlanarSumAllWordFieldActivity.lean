-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumAllWordFieldLogJet
import all TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumAllWordFieldLogJet
import all TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumAllWordLabelledActivity
import all TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumSpatialFieldActivity
import TiltedIsing.Impl.Reference.GMT17PureLocalNilpotent

/-! # Evaluate positive native activity at one for every labelled word -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Grassmann Filter
open scoped FirstSourceGaussianBanach Topology

noncomputable local instance allWordFieldActivityRing (n : ℕ) : IsTopologicalRing (Algebra n) :=
  @NonUnitalSeminormedRing.toIsTopologicalRing (Algebra n) inferInstance

noncomputable local instance allWordFieldActivitySMul (n : ℕ) : ContinuousSMul ℂ (Algebra n) :=
  (IsBoundedSMul.of_norm_smul_le
    (FirstSourceGaussianBanach.externalAlgebra n).norm_smul_le).continuousSMul

private theorem allWord_fieldActivity_logJet_of_factor {A : Type*}
    [NormedAddCommGroup A] [NormedSpace ℂ A] {n : ℕ}
    (Z : A → Algebra n) (x : A) (m₀ : ℕ) (v : Fin m₀ → A) (hZ : AnalyticAt ℂ Z x)
    (ε : Algebra n →ₐ[ℂ] ℂ) (hεEq : ε = ExteriorAlgebra.algebraMapInv)
    (hZ₀ : grassmannScalarPart n (Z x) ≠ 0)
    (hEven : ∀ᶠ t in 𝓝 x, GrassmannEven (Z t))
    (S : AllWordLabelledJet (Algebra n) m₀) (hNilS : IsNilpotent S)
    (hFactor : let j := allWordLabelledJet x m₀ v Z
      j = allWordLabelledJetAlgebraMap ((Algebra.ofId ℂ (Algebra n)).comp ε) m₀ j *
        NormedSpace.exp S) :
    allWordLabelledJet x m₀ v
      (fun t => finiteVolumeConnectedInteraction ((grassmannScalarPart n (Z t))⁻¹ • Z t)) =
      S := by
  classical
  subst ε
  let ε : Algebra n →ₐ[ℂ] ℂ := ExteriorAlgebra.algebraMapInv
  letI rBase : _root_.Algebra ℚ (Algebra n) := _root_.Algebra.restrictScalars ℚ ℂ _
  letI rLabelled : _root_.Algebra ℚ (AllWordLabelledJet (Algebra n) m₀) :=
    _root_.Algebra.restrictScalars ℚ ℂ _
  letI rn : NormedAlgebra ℚ (Algebra n) := NormedAlgebra.restrictScalars ℚ ℂ _
  letI rj : NormedAlgebra ℚ (AllWordLabelledJet (Algebra n) m₀) :=
    NormedAlgebra.restrictScalars ℚ ℂ _
  have hε : Continuous ε := ε.toLinearMap.continuous_of_finiteDimensional
  have hZbase : ε (Z x) ≠ 0 := by
    rw [grassmannScalarPart_eq_augmentation] at hZ₀
    exact hZ₀
  let Y (t : A) := (ε (Z t))⁻¹ • Z t
  have hYj : allWordLabelledJet x m₀ v Y = NormedSpace.exp S :=
    allWordLabelledJet_normalize_of_factor ε hε x m₀ v Z hZ hZbase _ hFactor
  let εL : Algebra n →L[ℂ] ℂ := ⟨ε.toLinearMap,hε⟩
  have hεZ : AnalyticAt ℂ (fun t => ε (Z t)) x := (εL.analyticAt _).comp hZ
  have hY : AnalyticAt ℂ Y x := by
    refine (allWord_fieldNormalized_analyticAt Z x hZ hZ₀).congr
      (Eventually.of_forall fun t => ?_)
    exact congrArg (fun s : ℂ => s⁻¹ • Z t)
      (DFunLike.congr_fun (grassmannScalarPart_eq_augmentation n) (Z t))
  let L (t : A) := finiteVolumeConnectedInteraction (Y t)
  have hL : AnalyticAt ℂ L x := by
    unfold L finiteVolumeConnectedInteraction
    apply Finset.analyticAt_fun_sum
    intro k _
    let M : Algebra n →L[ℂ] Algebra n :=
      ((((-1 : ℂ)^(k-1))/(k : ℂ)) • (LinearMap.id : Algebra n →ₗ[ℂ] Algebra n)).toContinuousLinearMap
    exact (M.analyticAt _).comp ((hY.sub (analyticAt_const (v := (1 : Algebra n)))).pow k)
  let L₀ (t : A) := if GrassmannEven (Z t) ∧ ε (Z t) ≠ 0 then L t else 0
  have hNear : ∀ᶠ t in 𝓝 x, GrassmannEven (Z t) ∧ ε (Z t) ≠ 0 :=
    hEven.and (hεZ.continuousAt.eventually_ne hZbase)
  have hL₀ : L₀ =ᶠ[𝓝 x] L := hNear.mono (fun _ h => if_pos h)
  have hRecover (t : A) (ht : GrassmannEven (Z t) ∧ ε (Z t) ≠ 0) :
      IsNilpotent (L t) ∧ IsNilpotent.exp (L t) = Y t := by
    apply finiteVolume_exp_connectedInteraction _ (ht.1.smul _)
    rw [grassmannScalarPart_eq_augmentation]
    change ε ((ε (Z t))⁻¹ • Z t) = 1
    rw [map_smul,smul_eq_mul,inv_mul_cancel₀ ht.2]
  let K := Module.finrank ℂ (GeneratorSpace n) + 1
  have hK (t : A) : L₀ t ^ K = 0 := by
    by_cases ht : GrassmannEven (Z t) ∧ ε (Z t) ≠ 0
    · rw [show L₀ t = L t from if_pos ht]
      exact Reference.ExteriorNilpotent.pow_finrank_succ_eq_zero
        (isNilpotent_iff_eq_zero.mp ((hRecover t ht).1.map ε))
    · rw [show L₀ t = 0 from if_neg ht, zero_pow (Nat.succ_ne_zero _)]
  have hEl : (fun t => NormedSpace.exp (L₀ t)) =ᶠ[𝓝 x] Y := by
    filter_upwards [hNear] with t ht
    exact (congrArg NormedSpace.exp (show L₀ t = L t from ite_eq_left ht)).trans
      ((fieldActivity_exp_eq_of_nilpotent (hRecover t ht).1).trans (hRecover t ht).2)
  let jL := allWordLabelledJet x m₀ v L
  have hExp : NormedSpace.exp jL = NormedSpace.exp S :=
    (congrArg NormedSpace.exp (allWordLabelledJet_congr x m₀ v _ _ hL₀).symm).trans
      ((allWordLabelledJet_exp_of_pow_eq_zero x m₀ v L₀ (hL.congr hL₀.symm) K hK).symm.trans
        ((allWordLabelledJet_congr x m₀ v _ _ hEl).trans hYj))
  have hNilL : IsNilpotent jL := by
    refine ⟨K,?_⟩
    exact (congrArg (· ^ K) (allWordLabelledJet_congr x m₀ v _ _ hL₀).symm).trans
      ((allWordLabelledJet_pow x m₀ v L₀ (hL.congr hL₀.symm) K).symm.trans
        ((congrArg (allWordLabelledJet x m₀ v) (funext hK)).trans
          (allWordLabelledJet_zero x m₀ v)))
  have hExp' : IsNilpotent.exp jL = IsNilpotent.exp S :=
    (fieldActivity_exp_eq_of_nilpotent hNilL).symm.trans
      (hExp.trans (fieldActivity_exp_eq_of_nilpotent hNilS))
  have hEq : jL = S := @fieldActivity_nilpotentExp_injective _ _ rLabelled jL S hNilL hNilS hExp'
  rw [grassmannScalarPart_eq_augmentation]
  exact hEq

/-- The summed positive native activity is the labelled Taylor jet of
the normalized finite field logarithm. The scalar Gaussian moment is
removed before evaluating the activity at one. -/
theorem allWord_fieldActivity_hasSum_of_mass
    {A : Type*} [NormedAddCommGroup A] [NormedSpace ℂ A]
    {m n : ℕ} (F : Algebra m →L[ℂ] Algebra n) (hF : F 1 = 1)
    (X : A → Algebra m) (x : A) (m₀ : ℕ) (v : Fin m₀ → A) (hX : AnalyticAt ℂ X x)
    (N : ℕ) (hN : ∀ t, X t^N = 0) :
    let Z (t : A) := F (NormedSpace.exp (X t))
    let c (r : ℕ) (t : A) := vacuumPlanarSpatial_positivePart n
      (firstSourceOrdinaryLogCoefficient (firstSourceExternalMomentSeries F.toLinearMap (X t)) (r+1))
    let a (r : ℕ) := allWordLabelledJet x m₀ v (c r)
    grassmannScalarPart n (Z x) ≠ 0 →
    (∀ᶠ t in 𝓝 x, GrassmannEven (Z t)) →
    Summable (fun r => ‖a r‖) →
    HasSum a (allWordLabelledJet x m₀ v
      (fun t => finiteVolumeConnectedInteraction ((grassmannScalarPart n (Z t))⁻¹ • Z t))) := by
  classical
  intro Z c a hZ₀ hEven hAbs
  let ε : Algebra n →ₐ[ℂ] ℂ := ExteriorAlgebra.algebraMapInv
  let π := (Algebra.ofId ℂ (Algebra n)).comp ε
  have hε : Continuous ε := ε.toLinearMap.continuous_of_finiteDimensional
  have hπ : Continuous π := (continuous_algebraMap ℂ (Algebra n)).comp hε
  have hc (r : ℕ) (t : A) : c r t =
      let y := firstSourceOrdinaryLogCoefficient (firstSourceExternalMomentSeries F.toLinearMap (X t))
        (r+1)
      y - π y := by
    unfold c vacuumPlanarSpatial_positivePart
    simp only [LinearMap.sub_apply, LinearMap.id_apply, LinearMap.comp_apply,
      grassmannScalarPart_eq_augmentation]
    rfl
  let S := ∑' r, a r
  have hSum : HasSum a S := hAbs.of_norm.hasSum
  have hC := @allWordLabelledActivity_moment_factor A (Algebra m) _ _
    (FirstSourceGaussianBanach.externalRing m) (FirstSourceGaussianBanach.externalAlgebra m)
    (FirstSourceGaussianBanach.externalComplete m) (Algebra n)
    (FirstSourceGaussianBanach.externalRing n) (FirstSourceGaussianBanach.externalOne n)
    (FirstSourceGaussianBanach.externalAlgebra n) (FirstSourceGaussianBanach.externalComplete n)
    F hF π hπ
    (fun y z => Algebra.commutes (ε y) z) x m₀ v X hX N hN S
  let c' (r : ℕ) (t : A) :=
    let y := firstSourceOrdinaryLogCoefficient (firstSourceExternalMomentSeries F.toLinearMap (X t))
      (r+1)
    y - π y
  have ht (r : ℕ) : a r = allWordLabelledJet x m₀ v (c' r) :=
    congrArg (allWordLabelledJet x m₀ v) (funext (hc r))
  have hFactor := hC (hAbs.congr (fun r => congrArg norm (ht r))) (hSum.congr_fun (fun r => (ht r).symm))
  have hZ : AnalyticAt ℂ Z x :=
    (F.analyticAt _).comp ((NormedSpace.exp_analytic (𝕂 := ℂ) (X x)).comp hX)
  have hScalar (r : ℕ) : allWordLabelledJetAlgebraMap ε m₀ (a r) = 0 := by
    have han : AnalyticAt ℂ (c r) x :=
      ((vacuumPlanarSpatial_positivePart n).toContinuousLinearMap.analyticAt _).comp
        (vacuumPlanarSpatial_logOrder_analyticAt F hX (r+1))
    have h0 : ε ∘ c r = fun _ => 0 := by
      funext t
      change ε (c r t) = 0
      rw [hc,map_sub]
      exact sub_eq_zero.mpr (ε.commutes _).symm
    exact (allWordLabelledJet_mapAlgebra ε hε x m₀ v (c r) han).symm.trans
      ((congrArg (allWordLabelledJet x m₀ v) h0).trans (allWordLabelledJet_zero x m₀ v))
  have hScalarS : allWordLabelledJetAlgebraMap ε m₀ S = 0 := by
    let M := allWordLabelledJetAlgebraMap ε m₀
    have hM : Continuous M := allWordLabelledJetAlgebraMap_continuous ε hε m₀
    have ht := hSum.map M.toLinearMap hM
    exact ht.unique (hasSum_zero.congr_fun (fun r => hScalar r))
  have hNilS : IsNilpotent S := by
    have h0 : ∀ m (s : AllWordLabelledJet (Algebra n) m),
        allWordLabelledJetAlgebraMap ε m s = 0 → IsNilpotent s := by
      intro m
      induction m with
      | zero =>
        intro s hs
        exact ⟨_, Reference.ExteriorNilpotent.pow_finrank_succ_eq_zero
          (show ε (s : Algebra n) = 0 from hs)⟩
      | succ m ih =>
        intro s hs
        apply TrivSqZeroExt.isNilpotent_iff_isNilpotent_fst.mpr
        apply ih s.fst
        exact congrArg TrivSqZeroExt.fst hs
    exact h0 m₀ S hScalarS
  exact (allWord_fieldActivity_logJet_of_factor Z x m₀ v hZ ε rfl hZ₀ hEven S hNilS hFactor).symm ▸ hSum

end TiltedIsing.Impl.RG.Packet3

