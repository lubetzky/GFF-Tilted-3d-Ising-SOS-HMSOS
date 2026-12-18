-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumSpatialNativeIndex
import all TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumSpatialNativeOccurrences
import Mathlib.Tactic

/-! # Labelled Taylor coefficients of one finite native logarithm order -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Grassmann Transfer
open scoped ContDiff

private theorem vacuumPlanarSpatial_nativeSectionTerm_analytic
    {A : Type*} [NormedAddCommGroup A] [NormedSpace ℂ A]
    {r : ℕ} {p : Fin 2 → ℝ × ℝ} (d : SourceRGVacuumColorDatum (r+1))
    (g : JetKernelOneStepPairingData p) (V : Finset Pt)
    (z₀ : VacuumPlanarSpatialNativePosition d V) (f : A → Raw) (x₀ : A)
    (hf : ∀ n a x, AnalyticAt ℂ (fun t => f t n a x) x₀) :
    AnalyticAt ℂ (fun t => ((r+1).factorial : ℂ)⁻¹ *
      vacuumPlanarSpatial_nativeSectionTerm d g V z₀
        (vacuumPlanarSpatialRestrict V (fun _ => f t) [])) x₀ := by
  unfold vacuumPlanarSpatial_nativeSectionTerm jetKernelOneStepInputProduct
  dsimp only
  refine analyticAt_const.mul (analyticAt_const.mul (AnalyticAt.mul ?_ analyticAt_const))
  apply Finset.univ.analyticAt_fun_prod
  intro i _
  unfold sourceRGRawMaskedInput vacuumPlanarSpatialRestrict
  dsimp only
  split_ifs
  · exact hf _ _ _
  · exact analyticAt_const
  · exact analyticAt_const

private theorem vacuumPlanarSpatial_nativeSectionTerm_taylor_eq_rows
    {A : Type*} [NormedAddCommGroup A] [NormedSpace ℂ A]
    {r m : ℕ} {p : Fin 2 → ℝ × ℝ} (d : SourceRGVacuumColorDatum (r+1))
    (g : JetKernelOneStepPairingData p) (V : Finset Pt)
    (ix : Fin m ≃ JetLeg × V) (z₀ : VacuumPlanarSpatialNativePosition d V)
    (e : SourceWord) (f : A → Raw) (x₀ : A) (direction : CoefficientRgEdge → A)
    (hf : ∀ n a x, AnalyticAt ℂ (fun t => f t n a x) x₀) :
    let z : BulkVacuumOccurrences d := fun i => ((z₀ i).1,(z₀ i).2.val)
    let F (t : A) := ((r+1).factorial : ℂ)⁻¹ *
      vacuumPlanarSpatial_nativeSectionTerm d g V z₀
        (vacuumPlanarSpatialRestrict V (fun _ => f t) [])
    (e.length.factorial : ℂ)⁻¹ * iteratedFDeriv ℂ e.length F x₀ (direction ∘ e.get) =
      ∑ o : Fin e.length → Fin (r+1), ∑ h : JetKernelOneStepWickHistories
          d.family.blackVertex d.family.whiteVertex,
        bulkVacuumBBFRow g
          (vacuumPlanarSpatialRestrict V (vacuumPlanarSpatialTaylorInput f direction x₀))
          e ⟨r,d,o,z,h⟩ := by
  intro z F
  let hz (i) : (z i).2 ∈ V := (z₀ i).2.property
  let b := vacuumPlanarSpatial_nativeSectionIndex d V ix z hz
  let C : Matrix (Fin m) (Fin m) ℂ := fun a b =>
    g.value ((ix a).1,(ix a).2.val) ((ix b).1,(ix b).2.val)
  have hs := vacuumPlanarSpatial_vacuumDatum_scalar d g C b b
    (fun _ => (0 : GeneratorSpace m)) z (by
      intro i k
      simp only [C, b, vacuumPlanarSpatial_nativeSectionIndex, dite_eq_left (hz _),
        Equiv.apply_symm_apply])
  have ht := vacuumPlanarSpatial_nativeDatum_taylor_eq_rows d g V ix z hz f x₀ direction hf e
  simp only [Function.comp_def, C, b] at hs ht
  simp only [hs, mul_assoc] at ht
  exact ht

private theorem vacuumPlanarSpatial_nativeSectionTerm_restrict
    {r : ℕ} {p : Fin 2 → ℝ × ℝ} (d : SourceRGVacuumColorDatum (r+1))
    (g : JetKernelOneStepPairingData p) (V : Finset Pt)
    (z₀ : VacuumPlanarSpatialNativePosition d V) (U : Raw) :
    vacuumPlanarSpatial_nativeSectionTerm d g V z₀ (vacuumPlanarSpatialRestrict V (fun _ => U) []) =
      vacuumPlanarSpatial_nativeSectionTerm d g V z₀ U := by
  let z : BulkVacuumOccurrences d := fun i => ((z₀ i).1,(z₀ i).2.val)
  let α := fun i => (Fin.cast d.vacuum i).elim0 (α := JetLeg)
  let x := fun i => (Fin.cast d.vacuum i).elim0 (α := Pt)
  let occ := jetKernelOneStepOccurrences z α x
  have hOcc (i) : (occ i).2 ∈ V := by
    unfold occ
    rw [vacuumPlanarSpatial_vacuumAppend_eq_cast d.vacuum]
    exact (z₀ _).2.property
  have hProd : jetKernelOneStepInputProduct d.family
      (sourceRGRawMaskedInput d.family d.mask (fun _ => vacuumPlanarSpatialRestrict V (fun _ => U) [])) occ =
      jetKernelOneStepInputProduct d.family (sourceRGRawMaskedInput d.family d.mask (fun _ => U)) occ := by
    unfold jetKernelOneStepInputProduct
    apply Finset.prod_congr rfl
    intro j _
    change sourceRGRawMaskedInput _ _ _ j _ _ = sourceRGRawMaskedInput _ _ _ j _ _
    unfold sourceRGRawMaskedInput
    split_ifs
    · exact ite_eq_left (fun l => hOcc ((d.family.words j).get l))
    · rfl
  exact congrArg (fun a : ℂ => jetKernelOneStepDatumNormalization d.family *
    (a * gaussianMarkedTreeCoefficient d.family id id (renormalizedExternalVectors _)
      (jetKernelOneStepCovariance g.value z) (renormalizedExternalMonomial _))) hProd

/-- The labelled coefficient of a native connected order on the actual
finite section is the original finite signed row sum with the same
degree bounds. Each occurrence assignment uses the fixed datum identity
before summing over colour or degree. -/
theorem vacuumPlanarSpatial_nativeOrder_taylor_eq_boundedRows
    {A : Type*} [NormedAddCommGroup A] [NormedSpace ℂ A]
    {m : ℕ} {p : Fin 2 → ℝ × ℝ} (g : JetKernelOneStepPairingData p)
    (V : Finset Pt) (cut : ℕ) (ix : Fin m ≃ JetLeg × V) (r : ℕ)
    (e : SourceWord) (f : A → Raw) (x₀ : A) (direction : CoefficientRgEdge → A)
    (hf : ∀ n a x, AnalyticAt ℂ (fun t => f t n a x) x₀) :
    let C : Matrix (Fin m) (Fin m) ℂ := fun i j =>
      g.value ((ix i).1,(ix i).2.val) ((ix j).1,(ix j).2.val)
    let E := (externalCovarianceFunctional C).comp
      (ExteriorAlgebra.map (LinearMap.id.prod LinearMap.id)).toLinearMap
    let L (t : A) := grassmannScalarPart m (firstSourceOrdinaryLogCoefficient
      (firstSourceExternalMomentSeries E (vacuumPlanarSpatial_rawPolynomial V (2*cut) ix (f t))) (r+1))
    let U := vacuumPlanarSpatialRestrict V (vacuumPlanarSpatialTaylorInput f direction x₀)
    (e.length.factorial : ℂ)⁻¹ * iteratedFDeriv ℂ e.length L x₀ (direction ∘ e.get) =
      ∑ i : VacuumPlanarSpatialNativeIndex V r cut,
        let d := vacuumPlanarSpatial_nativeBoundedDatum i.1 i.2.1
        let z : BulkVacuumOccurrences d := fun j => ((i.2.2 j).1,(i.2.2 j).2.val)
        ∑ o : Fin e.length → Fin (r+1), ∑ h : JetKernelOneStepWickHistories
          d.family.blackVertex d.family.whiteVertex,
          bulkVacuumBBFRow g U e ⟨r,d,o,z,h⟩ := by
  classical
  intro C E L U
  let J := VacuumPlanarSpatialNativeIndex V r cut
  let datum (i : J) := vacuumPlanarSpatial_nativeBoundedDatum i.1 i.2.1
  let fac := ((r+1).factorial : ℂ)⁻¹
  let term (i : J) (t : A) := fac * vacuumPlanarSpatial_nativeSectionTerm (datum i) g V i.2.2
    (vacuumPlanarSpatialRestrict V (fun _ => f t) [])
  have hEq : L = (fun t => ∑ i : J, term i t) := by
    funext t
    have ho : L t = fac * ∑ i : J,
        vacuumPlanarSpatial_nativeSectionTerm (datum i) g V i.2.2 (f t) :=
      vacuumPlanarSpatial_nativeOrder_eq_index g V cut ix (f t) r
    refine ho.trans ((Finset.mul_sum ..).trans ?_)
    exact Finset.sum_congr rfl (fun i _ => congrArg (fun a : ℂ => fac * a)
      (vacuumPlanarSpatial_nativeSectionTerm_restrict (datum i) g V i.2.2 (f t)).symm)
  have ha (i : J) : AnalyticAt ℂ (term i) x₀ :=
    vacuumPlanarSpatial_nativeSectionTerm_analytic (datum i) g V i.2.2 f x₀ hf
  rw [hEq, iteratedFDeriv_fun_sum_apply (fun i _ => (ha i).contDiffAt)]
  simp only [sum_apply, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  exact vacuumPlanarSpatial_nativeSectionTerm_taylor_eq_rows (datum i) g V ix i.2.2 e f x₀ direction hf

end TiltedIsing.Impl.RG.Packet3

