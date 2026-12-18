-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumSpatialFieldMomentJet
public import Mathlib.Analysis.Normed.Algebra.TrivSqZeroExt
import all TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumSpatialFieldMomentJet
import all TiltedIsing.Impl.RG.JetKernelFiniteVolumeBBFConnectedHistory
import TiltedIsing.Impl.RG.CommonSignedTreeTorusUVPartition
import TiltedIsing.Impl.Reference.GMT17PureLocalNilpotent
import Mathlib.RingTheory.DualNumber

/-! # Evaluate the native connected field activity at one -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Filter Grassmann
open scoped FirstSourceGaussianBanach RightActions Topology

noncomputable local instance fieldActivityRing (n : ℕ) : IsTopologicalRing (Algebra n) :=
  @NonUnitalSeminormedRing.toIsTopologicalRing (Algebra n) inferInstance

noncomputable local instance fieldActivitySMul (n : ℕ) : ContinuousSMul ℂ (Algebra n) :=
  (IsBoundedSMul.of_norm_smul_le
    (FirstSourceGaussianBanach.externalAlgebra n).norm_smul_le).continuousSMul

noncomputable local instance fieldActivityLabelledRing (n : ℕ) :
    NormedRing (VacuumPlanarSpatialLabelledJet (Algebra n)) :=
  (fun (B : Type) [h : NormedRing B] => (inferInstance : NormedRing (VacuumPlanarSpatialLabelledJet B)))
    (Algebra n)

noncomputable local instance fieldActivityLabelledAlgebra (n : ℕ) :
    NormedAlgebra ℂ (VacuumPlanarSpatialLabelledJet (Algebra n)) :=
  (fun (B : Type) [h : NormedRing B] [h' : NormedAlgebra ℂ B] =>
    (inferInstance : NormedAlgebra ℂ (VacuumPlanarSpatialLabelledJet B))) (Algebra n)

local instance fieldActivityLabelledComplete (n : ℕ) :
    CompleteSpace (VacuumPlanarSpatialLabelledJet (Algebra n)) :=
  (fun (B : Type) [h : UniformSpace B] [h' : CompleteSpace B] =>
    (inferInstance : CompleteSpace (VacuumPlanarSpatialLabelledJet B))) (Algebra n)

local instance fieldActivityOne (n : ℕ) : NormOneClass (Algebra n) :=
  FirstSourceGaussianBanach.externalOne n

private theorem fieldActivity_exp_eq_of_nilpotent {R : Type*} [NormedRing R]
    [NormedAlgebra ℂ R] [NormedAlgebra ℚ R] [CompleteSpace R] {a : R} (h : IsNilpotent a) :
    NormedSpace.exp a = IsNilpotent.exp a := by
  obtain ⟨k,hk⟩ := h
  rw [IsNilpotent.exp_eq_sum hk, NormedSpace.exp_eq_tsum_rat]
  exact tsum_eq_sum (fun j hj => by
    rw [pow_eq_zero_of_le (Nat.le_of_not_gt (fun hlt => hj (Finset.mem_range.mpr hlt))) hk,
      smul_zero])

private theorem fieldActivity_nilpotentExp_injective {R : Type*} [Ring R] [Algebra ℚ R]
    {a b : R} (ha : IsNilpotent a) (hb : IsNilpotent b)
    (h : IsNilpotent.exp a = IsNilpotent.exp b) : a = b := by
  let L (m : ℕ) (x : R) := ∑ i ∈ (Finset.range (m+1)).erase 0,
    (((-1 : ℚ)^(i+1))/(i : ℚ)) • (x-1)^i
  obtain ⟨m,hm⟩ := id ha
  obtain ⟨n,hn⟩ := id hb
  obtain ⟨k,hk⟩ := IsNilpotent.isNilpotent_exp_sub_one ha
  let N := m+n+k
  have hlog (x : R) (hp : x^(N+1) = 0)
      (hq : (IsNilpotent.exp x-1)^(N+1) = 0) : L N (IsNilpotent.exp x) = x := by
    let S := _root_.Algebra.adjoin ℚ ({x} : Set R)
    let : CommRing ↥S := { (inferInstance : Ring ↥S) with mul_comm := mul_comm' }
    let v : S := ⟨x,_root_.Algebra.self_mem_adjoin_singleton ℚ x⟩
    have hV : v^(N+1) = 0 := Subtype.ext hp
    have hExp : S.val (IsNilpotent.exp v) = IsNilpotent.exp x :=
      IsNilpotent.map_exp ⟨_,hV⟩ S.val
    have hInc : (IsNilpotent.exp v-1)^(N+1) = 0 := by
      apply Subtype.ext
      change S.val ((IsNilpotent.exp v-1)^(N+1)) = 0
      rw [map_pow,map_sub,map_one,hExp]
      exact hq
    have hLog := congrArg S.val (finiteLog_nilpotentExp v hV hInc)
    change S.val (∑ i ∈ (Finset.range (N+1)).erase 0,
      (((-1 : ℚ)^(i+1))/(i : ℚ)) • (IsNilpotent.exp v-1)^i) = x at hLog
    simpa only [L,map_sum,map_rat_smul,map_pow,map_sub,map_one,hExp] using hLog
  have hA := hlog a (pow_eq_zero_of_le (by dsimp [N]; omega) hm)
    (pow_eq_zero_of_le (by dsimp [N]; omega) hk)
  have hB := hlog b (pow_eq_zero_of_le (by dsimp [N]; omega) hn)
    (h ▸ pow_eq_zero_of_le (by dsimp [N]; omega) hk)
  exact (hA.symm.trans (congrArg (L N) h)).trans hB

private theorem fieldActivity_logJet_of_factor {A : Type*}
    [NormedAddCommGroup A] [NormedSpace ℂ A] {n : ℕ}
    (Z : A → Algebra n) (x u v : A) (hZ : AnalyticAt ℂ Z x)
    (ε : Algebra n →ₐ[ℂ] ℂ) (hεEq : ε = ExteriorAlgebra.algebraMapInv)
    (hZ₀ : grassmannScalarPart n (Z x) ≠ 0)
    (hEven : ∀ᶠ t in 𝓝 x, GrassmannEven (Z t))
    (S : VacuumPlanarSpatialLabelledJet (Algebra n)) (hNilS : IsNilpotent S)
    (hFactor : let j := vacuumPlanarSpatial_labelledJet Z x u v
      j = vacuumPlanarSpatial_labelledAlgMap ((Algebra.ofId ℂ (Algebra n)).comp ε) j *
        NormedSpace.exp S) :
    vacuumPlanarSpatial_labelledJet
      (fun t => finiteVolumeConnectedInteraction ((grassmannScalarPart n (Z t))⁻¹ • Z t)) x u v =
      S := by
  classical
  subst ε
  let ε : Algebra n →ₐ[ℂ] ℂ := ExteriorAlgebra.algebraMapInv
  letI rBase : _root_.Algebra ℚ (Algebra n) := _root_.Algebra.restrictScalars ℚ ℂ _
  letI rLabelled : _root_.Algebra ℚ (VacuumPlanarSpatialLabelledJet (Algebra n)) :=
    _root_.Algebra.restrictScalars ℚ ℂ _
  letI rn : NormedAlgebra ℚ (Algebra n) := NormedAlgebra.restrictScalars ℚ ℂ _
  letI rj : NormedAlgebra ℚ (VacuumPlanarSpatialLabelledJet (Algebra n)) :=
    NormedAlgebra.restrictScalars ℚ ℂ _
  have hε : Continuous ε := ε.toLinearMap.continuous_of_finiteDimensional
  have hZbase : ε (Z x) ≠ 0 := by
    rw [grassmannScalarPart_eq_augmentation] at hZ₀
    exact hZ₀
  let Y (t : A) := (ε (Z t))⁻¹ • Z t
  have hYj : vacuumPlanarSpatial_labelledJet Y x u v = NormedSpace.exp S :=
    vacuumPlanarSpatial_labelledJet_normalize_of_factor ε hε Z x u v hZ hZbase _ hFactor
  let εL : Algebra n →L[ℂ] ℂ := ⟨ε.toLinearMap,hε⟩
  have hεZ : AnalyticAt ℂ (fun t => ε (Z t)) x := (εL.analyticAt _).comp hZ
  have hY : AnalyticAt ℂ Y x := by
    refine (fieldNormalized_analyticAt Z x hZ hZ₀).congr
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
  let jL := vacuumPlanarSpatial_labelledJet L x u v
  have hExp : NormedSpace.exp jL = NormedSpace.exp S :=
    (congrArg NormedSpace.exp (vacuumPlanarSpatial_labelledJet_congr u v hL₀).symm).trans
      ((vacuumPlanarSpatial_labelledJet_exp_of_pow_eq_zero L₀ x u v (hL.congr hL₀.symm) K hK).symm.trans
        ((vacuumPlanarSpatial_labelledJet_congr u v hEl).trans hYj))
  have hNilL : IsNilpotent jL := by
    rw [TrivSqZeroExt.isNilpotent_iff_isNilpotent_fst,
      TrivSqZeroExt.isNilpotent_iff_isNilpotent_fst]
    have h₀ : x ∈ {t | GrassmannEven (Z t) ∧ ε (Z t) ≠ 0} := mem_of_mem_nhds hNear
    exact (hRecover x h₀).1
  have hExp' : IsNilpotent.exp jL = IsNilpotent.exp S :=
    (fieldActivity_exp_eq_of_nilpotent hNilL).symm.trans
      (hExp.trans (fieldActivity_exp_eq_of_nilpotent hNilS))
  have hEq : jL = S := @fieldActivity_nilpotentExp_injective _ _ rLabelled jL S hNilL hNilS hExp'
  rw [grassmannScalarPart_eq_augmentation]
  exact hEq

/-- The summed positive native activity is the labelled Taylor jet of
the normalized finite field logarithm. The scalar Gaussian moment is
removed before evaluating the activity at one. -/
theorem vacuumPlanarSpatial_fieldActivity_hasSum
    {A : Type*} [NormedAddCommGroup A] [NormedSpace ℂ A]
    {m n : ℕ} (F : Algebra m →L[ℂ] Algebra n) (hF : F 1 = 1)
    (X : A → Algebra m) (x u v : A) (hX : AnalyticAt ℂ X x)
    (N : ℕ) (hN : ∀ t, X t^N = 0) :
    let Z (t : A) := F (NormedSpace.exp (X t))
    let c (r : ℕ) (t : A) := vacuumPlanarSpatial_positivePart n
      (firstSourceOrdinaryLogCoefficient (firstSourceExternalMomentSeries F.toLinearMap (X t)) (r+1))
    let a (r : ℕ) := vacuumPlanarSpatial_labelledJet (c r) x u v
    grassmannScalarPart n (Z x) ≠ 0 →
    (∀ᶠ t in 𝓝 x, GrassmannEven (Z t)) →
    Summable (fun r => ‖a r‖) →
    HasSum a (vacuumPlanarSpatial_labelledJet
      (fun t => finiteVolumeConnectedInteraction ((grassmannScalarPart n (Z t))⁻¹ • Z t)) x u v) := by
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
  have hC := @vacuumPlanarSpatial_labelledActivity_moment_factor A (Algebra m) (Algebra n) _ _
    (FirstSourceGaussianBanach.externalRing m) (FirstSourceGaussianBanach.externalAlgebra m)
    (FirstSourceGaussianBanach.externalComplete m)
    (FirstSourceGaussianBanach.externalRing n) (FirstSourceGaussianBanach.externalOne n)
    (FirstSourceGaussianBanach.externalAlgebra n) (FirstSourceGaussianBanach.externalComplete n)
    F hF π hπ (fun y z => Algebra.commutes (ε y) z) X x u v hX N hN S
  let c' (r : ℕ) (t : A) :=
    let y := firstSourceOrdinaryLogCoefficient (firstSourceExternalMomentSeries F.toLinearMap (X t))
      (r+1)
    y - π y
  have ht (r : ℕ) : a r = vacuumPlanarSpatial_labelledJet (c' r) x u v :=
    congrArg (fun g => vacuumPlanarSpatial_labelledJet g x u v) (funext (hc r))
  have hFactor := hC (hAbs.congr (fun r => congrArg norm (ht r))) (hSum.congr_fun (fun r => (ht r).symm))
  have hZ : AnalyticAt ℂ Z x :=
    (F.analyticAt _).comp ((NormedSpace.exp_analytic (𝕂 := ℂ) (X x)).comp hX)
  have hScalar (r : ℕ) : ε ((a r).fst.fst) = 0 := by
    change ε (c r x) = 0
    rw [hc,map_sub]
    exact sub_eq_zero.mpr (ε.commutes _).symm
  have hScalarS : ε S.fst.fst = 0 := by
    let εL : Algebra n →L[ℂ] ℂ := ⟨ε.toLinearMap,hε⟩
    have h := (TrivSqZeroExt.hasSum_fst _ (TrivSqZeroExt.hasSum_fst _ hSum)).map εL hε
    exact h.unique (hasSum_zero.congr_fun (fun r => hScalar r))
  have hNilS : IsNilpotent S := by
    rw [TrivSqZeroExt.isNilpotent_iff_isNilpotent_fst,
      TrivSqZeroExt.isNilpotent_iff_isNilpotent_fst]
    exact ⟨_,Reference.ExteriorNilpotent.pow_finrank_succ_eq_zero hScalarS⟩
  exact (fieldActivity_logJet_of_factor Z x u v hZ ε rfl hZ₀ hEven S hNilS hFactor).symm ▸ hSum

end TiltedIsing.Impl.RG.Packet3

