-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumAllWordLabelledNormalization
import all TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumAllWordLabelledNormalization
import all TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumAllWordLabelledCompensated
import all TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumAllWordLabelledActivity
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumSpatialFieldLogJet

/-! # Invariance of the finite connected field under a labelled scalar factor -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Filter Grassmann
open scoped FirstSourceGaussianBanach Topology

noncomputable local instance allWordFieldLogRing (n : ℕ) : IsTopologicalRing (Algebra n) :=
  @NonUnitalSeminormedRing.toIsTopologicalRing (Algebra n) inferInstance

noncomputable local instance allWordFieldLogSMul (n : ℕ) : ContinuousSMul ℂ (Algebra n) :=
  (IsBoundedSMul.of_norm_smul_le
    (FirstSourceGaussianBanach.externalAlgebra n).norm_smul_le).continuousSMul

/-- Equal normalized moment jets have equal connected field jets. The
finite exterior logarithm is the same polynomial at every labelled
source order. -/
theorem allWord_fieldLog_eq_of_normalizedMomentJet_eq
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] {n : ℕ}
    (Y Z : X → Algebra n) (x : X) (m : ℕ) (v : Fin m → X)
    (hY : AnalyticAt ℂ Y x) (hZ : AnalyticAt ℂ Z x)
    (h : allWordLabelledJet x m v Y = allWordLabelledJet x m v Z) :
    allWordLabelledJet x m v (fun t => finiteVolumeConnectedInteraction (Y t)) =
      allWordLabelledJet x m v (fun t => finiteVolumeConnectedInteraction (Z t)) := by
  let c (k : ℕ) := ((-1 : ℂ)^(k-1)) / (k:ℂ)
  let S := (Finset.range ((Finset.univ : Finset (Finset (Fin (2*n)))).card+1)).erase 0
  let Y' (t : X) := Y t - 1
  let Z' (t : X) := Z t - 1
  have hY' : AnalyticAt ℂ Y' x := hY.sub analyticAt_const
  have hZ' : AnalyticAt ℂ Z' x := hZ.sub analyticAt_const
  have h' : allWordLabelledJet x m v Y' = allWordLabelledJet x m v Z' := by
    exact (allWordLabelledJet_sub x m v Y (fun _ => 1) hY analyticAt_const).trans
      ((congrArg (· - allWordLabelledJet x m v (fun _ => 1)) h).trans
        (allWordLabelledJet_sub x m v Z (fun _ => 1) hZ analyticAt_const).symm)
  change allWordLabelledJet x m v (fun t => ∑ k ∈ S, c k • Y' t ^ k) =
    allWordLabelledJet x m v (fun t => ∑ k ∈ S, c k • Z' t ^ k)
  have hc (F : X → Algebra n) (hF : AnalyticAt ℂ F x) (k : ℕ) :
      AnalyticAt ℂ (fun t => c k • F t ^ k) x := by
    let L := ((c k) • (LinearMap.id : Algebra n →ₗ[ℂ] Algebra n)).toContinuousLinearMap
    exact (L.analyticAt _).comp (hF.pow k)
  refine (allWordLabelledJet_sum S x m v (fun k t => c k • Y' t ^ k)
    (fun k _ => hc Y' hY' k)).trans (Eq.trans ?_
      (allWordLabelledJet_sum S x m v (fun k t => c k • Z' t ^ k)
        (fun k _ => hc Z' hZ' k)).symm)
  apply Finset.sum_congr rfl
  intro k _
  have hpow := (allWordLabelledJet_pow x m v Y' hY' k).trans
    ((congrArg (· ^ k) h').trans (allWordLabelledJet_pow x m v Z' hZ' k).symm)
  exact (allWordLabelledJet_smul (c k) x m v _ (hY'.pow k)).trans
    ((congrArg (c k • ·) hpow).trans (allWordLabelledJet_smul (c k) x m v _ (hZ'.pow k)).symm)

private theorem allWord_fieldNormalized_analyticAt
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] {n : ℕ}
    (Y : X → Algebra n) (x : X) (hY : AnalyticAt ℂ Y x)
    (hBase : grassmannScalarPart n (Y x) ≠ 0) :
    AnalyticAt ℂ (fun t => (grassmannScalarPart n (Y t))⁻¹ • Y t) x := by
  let ψ := (grassmannScalarPart n).toContinuousLinearMap
  let ι : ℂ →L[ℂ] Algebra n := (Algebra.linearMap ℂ (Algebra n)).toContinuousLinearMap
  have hInv : AnalyticAt ℂ (fun t => (ψ (Y t))⁻¹) x := ((ψ.analyticAt _).comp hY).inv hBase
  refine (((ι.analyticAt _).comp hInv).mul hY).congr (Eventually.of_forall fun t => ?_)
  exact (Algebra.smul_def ((grassmannScalarPart n (Y t))⁻¹) (Y t)).symm

private theorem allWord_connected_analyticAt_of_normalized
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] {n : ℕ}
    (Y : X → Algebra n) (x : X) (hY : AnalyticAt ℂ Y x) :
    AnalyticAt ℂ (fun t => finiteVolumeConnectedInteraction (Y t)) x := by
  unfold finiteVolumeConnectedInteraction
  apply Finset.analyticAt_fun_sum
  intro k _
  let L : Algebra n →L[ℂ] Algebra n :=
    ((((-1 : ℂ)^(k-1))/(k : ℂ)) • (LinearMap.id : Algebra n →ₗ[ℂ] Algebra n)).toContinuousLinearMap
  exact (L.analyticAt _).comp ((hY.sub (analyticAt_const (v := (1 : Algebra n)))).pow k)

/-- A nonzero scalar factor on the full labelled moment cancels in the
connected field. Only its empty-subword coefficient is required to be
nonzero. -/
theorem allWord_fieldLog_eq_of_scalarFactor
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] {n : ℕ}
    (Y Z : X → Algebra n) (x : X) (m : ℕ) (v : Fin m → X)
    (hY : AnalyticAt ℂ Y x) (hZ : AnalyticAt ℂ Z x)
    (hY₀ : grassmannScalarPart n (Y x) ≠ 0) (hZ₀ : grassmannScalarPart n (Z x) ≠ 0)
    (a : AllWordLabelledJet ℂ m)
    (h : allWordLabelledJet x m v Y =
      allWordLabelledJetAlgebraMap (Algebra.ofId ℂ (Algebra n)) m a * allWordLabelledJet x m v Z) :
    let conn (F : X → Algebra n) (t : X) :=
      finiteVolumeConnectedInteraction ((grassmannScalarPart n (F t))⁻¹ • F t)
    allWordLabelledJet x m v (conn Y) = allWordLabelledJet x m v (conn Z) := by
  intro conn
  let ε : Algebra n →ₐ[ℂ] ℂ := ExteriorAlgebra.algebraMapInv
  let π := (Algebra.ofId ℂ (Algebra n)).comp ε
  let jε := allWordLabelledJetAlgebraMap ε m
  let jι := allWordLabelledJetAlgebraMap (Algebra.ofId ℂ (Algebra n)) m
  let Yj := allWordLabelledJet x m v Y
  let Zj := allWordLabelledJet x m v Z
  let Yn (t : X) := (ε (Y t))⁻¹ • Y t
  let Zn (t : X) := (ε (Z t))⁻¹ • Z t
  let Znj := allWordLabelledJet x m v Zn
  have hε : Continuous ε := ε.toLinearMap.continuous_of_finiteDimensional
  let εL : Algebra n →L[ℂ] ℂ := ⟨ε.toLinearMap,hε⟩
  let ιL : ℂ →L[ℂ] Algebra n := (Algebra.linearMap ℂ (Algebra n)).toContinuousLinearMap
  have hBase (F : X → Algebra n) (h : grassmannScalarPart n (F x) ≠ 0) : ε (F x) ≠ 0 := by
    intro he
    apply h
    rw [grassmannScalarPart_eq_augmentation]
    exact he
  have hZbase := hBase Z hZ₀
  have hYbase := hBase Y hY₀
  have hN (F : X → Algebra n) (hF : AnalyticAt ℂ F x) (hb : grassmannScalarPart n (F x) ≠ 0) :
      AnalyticAt ℂ (fun t => (ε (F t))⁻¹ • F t) x := by
    refine (allWord_fieldNormalized_analyticAt F x hF hb).congr (Eventually.of_forall fun t => ?_)
    rw [grassmannScalarPart_eq_augmentation]
    rfl
  have hNormZ := hN Z hZ hZ₀
  have ha : AnalyticAt ℂ (fun t => ε (Z t)) x := (εL.analyticAt _).comp hZ
  have hId : (fun t => π (Z t) * Zn t) =ᶠ[𝓝 x] Z := by
    filter_upwards [ha.continuousAt.eventually_ne hZbase] with t ht
    change algebraMap ℂ (Algebra n) (ε (Z t)) * ((ε (Z t))⁻¹ • Z t) = Z t
    rw [Algebra.smul_def,← mul_assoc,← map_mul,mul_inv_cancel₀ ht,map_one,one_mul]
  have hπ : Continuous π := (continuous_algebraMap ℂ (Algebra n)).comp hε
  have hπZ : AnalyticAt ℂ (π ∘ Z) x := ((ιL.analyticAt _).comp (εL.analyticAt _)).comp hZ
  have hFactorZ : Zj = jι (jε Zj) * Znj := by
    exact (allWordLabelledJet_congr x m v _ _ hId).symm.trans
      ((allWordLabelledJet_mul x m v (π ∘ Z) Zn hπZ hNormZ).trans
        (congrArg (fun j => j * Znj)
          ((allWordLabelledJet_mapAlgebra π hπ x m v Z hZ).trans
            (allWordLabelled_map_scalar_projection ε m Zj))))
  have hAug : jε Yj = a * jε Zj := by
    change Yj = jι a * Zj at h
    exact (congrArg jε h).trans ((map_mul jε _ _).trans
      (congrArg (· * jε Zj) (allWordLabelled_map_scalar_section ε m a)))
  have hFactorY : Yj = allWordLabelledJetAlgebraMap π m Yj * Znj := by
    calc
      Yj = jι a * Zj := h
      _ = jι a * (jι (jε Zj) * Znj) := congrArg (jι a * ·) hFactorZ
      _ = jι (a * jε Zj) * Znj := by rw [map_mul,mul_assoc]
      _ = jι (jε Yj) * Znj := congrArg (fun z => jι z * Znj) hAug.symm
      _ = allWordLabelledJetAlgebraMap π m Yj * Znj :=
        congrArg (· * Znj) (allWordLabelled_map_scalar_projection ε m Yj).symm
  have hJet := allWordLabelledJet_normalize_of_factor ε hε x m v Y hY hYbase Znj hFactorY
  have hm (F : X → Algebra n) :
      conn F = fun t => finiteVolumeConnectedInteraction ((ε (F t))⁻¹ • F t) := by
    funext t
    unfold conn
    rw [grassmannScalarPart_eq_augmentation]
    rfl
  rw [hm Y,hm Z]
  exact allWord_fieldLog_eq_of_normalizedMomentJet_eq Yn Zn x m v (hN Y hY hY₀) hNormZ hJet

end TiltedIsing.Impl.RG.Packet3

