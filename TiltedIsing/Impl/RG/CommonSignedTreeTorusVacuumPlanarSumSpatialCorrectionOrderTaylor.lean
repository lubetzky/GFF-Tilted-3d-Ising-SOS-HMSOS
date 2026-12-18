-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumSpatialCorrectionBranching
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumSpatialCorrectionTaylor
import Mathlib.Tactic

/-! # Labelled coefficients of the positive finite correction logarithm -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Grassmann Transfer
open scoped ContDiff FirstSourceGaussianBanach

noncomputable local instance vacuumPlanarCorrectionOrderTaylorRing (d : ℕ) :
    IsTopologicalRing (Algebra d) :=
  @NonUnitalSeminormedRing.toIsTopologicalRing (Algebra d) inferInstance

noncomputable local instance vacuumPlanarCorrectionOrderTaylorSMul (d : ℕ) :
    ContinuousSMul ℂ (Algebra d) :=
  (IsBoundedSMul.of_norm_smul_le (FirstSourceGaussianBanach.externalAlgebra d).norm_smul_le).continuousSMul

/-- All positive canonical data at one complete-word cutoff. -/
@[expose] noncomputable def VacuumPlanarSpatialBoundedColorIndex (r cut : ℕ) :=
  Σ F : Fin (r+1) → Fin cut,
    let f := fun i => (hmsosSampledShell_completeDegreeEquiv cut (F i)).val
    Σ e : ↥(jetKernelOneStepRetainedBox f),
      Σ S : JetKernelOneStepSelections (fun i => f i+2) e.val,
        JetKernelOneStepColorFiber f e.val S

noncomputable instance vacuumPlanarSpatialBoundedColorIndexFintype (r cut : ℕ) :
    Fintype (VacuumPlanarSpatialBoundedColorIndex r cut) := by
  unfold VacuumPlanarSpatialBoundedColorIndex
  infer_instance

/-- The canonical datum carried by the finite degree, selection and
colour index. -/
@[expose] noncomputable def vacuumPlanarSpatial_boundedColorDatum {r cut : ℕ}
    (i : VacuumPlanarSpatialBoundedColorIndex r cut) : JetKernelOneStepColorDatum (r+1) :=
  jetKernelOneStepDatumOfFiber (Nat.succ_pos r)
    (fun k => (hmsosSampledShell_completeDegreeEquiv cut (i.1 k)).val)
    i.2.1.val i.2.2.1 i.2.2.2

private theorem vacuumPlanarSpatial_correctionDatum_analytic
    {A : Type*} [NormedAddCommGroup A] [NormedSpace ℂ A]
    {r m d : ℕ} {p : Fin 2 → ℝ × ℝ} (a : JetKernelOneStepColorDatum (r+1))
    (g : JetKernelOneStepPairingData p) (V : Finset Pt)
    (ix : Fin m ≃ JetLeg × V) (v : JetLeg × V → GeneratorSpace d)
    (f : A → Raw) (x₀ : A) (hf : ∀ n α x, AnalyticAt ℂ (fun t => f t n α x) x₀) :
    AnalyticAt ℂ (fun t =>
      (a.external.factorial : ℂ)⁻¹ •
        (∑ α : Fin a.external → JetLeg, ∑ x : Fin a.external → V,
          sourceRGRawColorContraction g (r+1) a
            (fun _ => vacuumPlanarSpatialRestrict V (fun _ => f t) [])
            a.external α (Subtype.val ∘ x) •
            ExteriorAlgebra.ιMulti ℂ a.external (fun j => v (α j,x j)))) x₀ := by
  classical
  let C : Matrix (Fin m) (Fin m) ℂ := fun i j =>
    g.value ((ix i).1, (ix i).2.val) ((ix j).1, (ix j).2.val)
  let slot := jetKernelOneStepInputEnum (fun i => a.degree i + 2)
  let role := jetKernelOneStepInputRole a.selection
    (fun i j => jetKernelOneStepColorRepresentative (a.color i j))
  let Y := (i : Fin (r+1)) → Fin (a.degree i + 2) → JetLeg × V
  let P (y : Y) :=
    let coord := fun k => y (slot.symm k).1 (slot.symm k).2
    finiteVolumeBBFChoicePolynomial C (jetKernelOneStepInputFamily (fun i => a.degree i + 2))
      role a.balanced (ix.symm ∘ coord) (ix.symm ∘ coord) (v ∘ coord)
  let b (y : Y) (t : A) :=
    ∏ i, sourceRGRawMaskedInput a.family a.mask (fun _ => f t) i
      (fun j => (y i (Fin.cast (a.length i) j)).1)
      (fun j => (y i (Fin.cast (a.length i) j)).2.val)
  let c := (∏ i, ((a.family.words i).length.factorial : ℂ))⁻¹
  let L : Algebra d →L[ℂ] Algebra d := (c • LinearMap.id).toContinuousLinearMap
  have hp (t : A) := (vacuumPlanarSpatial_correctionSection_colorPolynomial
    a g V (fun _ => f t) ix v).symm
  simp_rw [hp]
  change AnalyticAt ℂ (L ∘ fun t => ∑ y, b y t • P y) x₀
  apply (L.analyticAt _).comp
  apply Finset.univ.analyticAt_fun_sum
  intro y _
  let Q : ℂ →L[ℂ] Algebra d := (LinearMap.id.smulRight (P y)).toContinuousLinearMap
  change AnalyticAt ℂ (Q ∘ b y) x₀
  apply (Q.analyticAt _).comp
  apply Finset.univ.analyticAt_fun_prod
  intro i _
  unfold sourceRGRawMaskedInput
  split_ifs
  · exact hf _ _ _
  · exact analyticAt_const

/-- The labelled coefficient of the positive exterior correction at
one connected order is exactly the original allocated canonical row
polynomial. The cutoff applies only to complete incoming degrees. -/
theorem vacuumPlanarSpatial_correctionOrder_taylor_eq_boundedRows
    {A : Type*} [NormedAddCommGroup A] [NormedSpace ℂ A]
    {m : ℕ} {p : Fin 2 → ℝ × ℝ} (g : JetKernelOneStepPairingData p)
    (V : Finset Pt) (cut : ℕ) (ix : Fin m ≃ JetLeg × V) (r : ℕ)
    (e : SourceWord) (f : A → Raw) (x₀ : A) (direction : CoefficientRgEdge → A)
    (hf : ∀ n α x, AnalyticAt ℂ (fun t => f t n α x) x₀) :
    let C : Matrix (Fin m) (Fin m) ℂ := fun i j =>
      g.value ((ix i).1, (ix i).2.val) ((ix j).1, (ix j).2.val)
    let E := (externalCovarianceFunctional C).comp
      (ExteriorAlgebra.map (LinearMap.id.prod LinearMap.id)).toLinearMap
    let v := vacuumPlanarSpatial_jetGenerator ix
    let T := vacuumPlanarSpatialTaylorInput f direction x₀
    let F (t : A) := vacuumPlanarSpatial_positivePart m
      (firstSourceOrdinaryLogCoefficient
        (firstSourceExternalMomentSeries E (vacuumPlanarSpatial_rawPolynomial V (2*cut) ix (f t)))
        (r+1))
    (e.length.factorial : ℂ)⁻¹ • iteratedFDeriv ℂ e.length F x₀ (direction ∘ e.get) =
      ((r+1).factorial : ℂ)⁻¹ •
        ∑ i : VacuumPlanarSpatialBoundedColorIndex r cut,
          let a := vacuumPlanarSpatial_boundedColorDatum i
          (a.external.factorial : ℂ)⁻¹ •
            (∑ α : Fin a.external → JetLeg, ∑ x : Fin a.external → V,
              allocate e T (fun K => sourceRGRawColorContraction g (r+1) a
                (fun j => vacuumPlanarSpatialRestrict V (fun _ => K j) [])
                a.external α (Subtype.val ∘ x)) •
              ExteriorAlgebra.ιMulti ℂ a.external (fun j => v (α j,x j))) := by
  classical
  intro C E v T F
  let poly (i : VacuumPlanarSpatialBoundedColorIndex r cut) (K : Fin (r+1) → Raw) :=
    let a := vacuumPlanarSpatial_boundedColorDatum i
    (a.external.factorial : ℂ)⁻¹ •
      (∑ α : Fin a.external → JetLeg, ∑ x : Fin a.external → V,
        sourceRGRawColorContraction g (r+1) a (fun j => vacuumPlanarSpatialRestrict V (fun _ => K j) [])
          a.external α (Subtype.val ∘ x) •
        ExteriorAlgebra.ιMulti ℂ a.external (fun j => v (α j,x j)))
  let row (i : VacuumPlanarSpatialBoundedColorIndex r cut) (t : A) := poly i (fun _ => f t)
  let fac := ((r+1).factorial : ℂ)⁻¹
  have hEq : F = (fun t => fac • ∑ i, row i t) := by
    funext t
    have h := congrArg (vacuumPlanarSpatial_positivePart m)
      (vacuumPlanarSpatial_correctionOrder_eq_logCoefficient g V (2*cut) ix (f t) r).symm
    refine h.trans ?_
    have hrow := vacuumPlanarSpatial_correctionOrder_positive_eq_boundedRows g V cut ix (f t) r
    refine hrow.trans ?_
    simp only [fac, row, poly, v, VacuumPlanarSpatialBoundedColorIndex,
      vacuumPlanarSpatial_boundedColorDatum, Fintype.sum_sigma]
    congr 1
  have ha (i : VacuumPlanarSpatialBoundedColorIndex r cut) : AnalyticAt ℂ (row i) x₀ :=
    vacuumPlanarSpatial_correctionDatum_analytic (vacuumPlanarSpatial_boundedColorDatum i) g V
      ix v f x₀ hf
  let S (t : A) := ∑ i, row i t
  have hs : AnalyticAt ℂ S x₀ := Finset.univ.analyticAt_fun_sum (fun i _ => ha i)
  let L : Algebra m →L[ℂ] Algebra m := (fac • LinearMap.id).toContinuousLinearMap
  have hd := L.iteratedFDeriv_comp_left
    (show ContDiffAt ℂ (e.length : ℕ∞ω) S x₀ from hs.contDiffAt)
    (i := e.length) le_rfl
  have hsum : iteratedFDeriv ℂ e.length S x₀ =
      ∑ i, iteratedFDeriv ℂ e.length (row i) x₀ :=
    iteratedFDeriv_fun_sum_apply (fun i _ => (ha i).contDiffAt)
  have hDeriv (i : VacuumPlanarSpatialBoundedColorIndex r cut) :
      (e.length.factorial : ℂ)⁻¹ •
          iteratedFDeriv ℂ e.length (row i) x₀ (direction ∘ e.get) =
        (e.length.factorial : ℂ)⁻¹ • ∑ owner : Fin e.length → Fin (r+1),
          (∏ j, ((subword e owner j).length.factorial : ℂ)) •
            poly i (fun j => T (subword e owner j)) :=
    vacuumPlanarSpatial_correctionColor_taylor_eq_allocations
      (vacuumPlanarSpatial_boundedColorDatum i) g V ix v e f x₀ direction hf
  rw [hEq]
  change (e.length.factorial : ℂ)⁻¹ • iteratedFDeriv ℂ e.length (L ∘ S) x₀
    (direction ∘ e.get) = _
  refine (congrArg (fun z : Algebra m => (e.length.factorial : ℂ)⁻¹ • z)
    (DFunLike.congr_fun hd (direction ∘ e.get))).trans ?_
  change (e.length.factorial : ℂ)⁻¹ • (fac •
    iteratedFDeriv ℂ e.length S x₀ (direction ∘ e.get)) = _
  rw [smul_comm ((e.length.factorial : ℂ)⁻¹) fac, hsum, sum_apply, Finset.smul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  rw [hDeriv i]
  let a := vacuumPlanarSpatial_boundedColorDatum i
  let weight (owner : Fin e.length → Fin (r+1)) :=
    ∏ j, ((subword e owner j).length.factorial : ℂ)
  let Z (owner : Fin e.length → Fin (r+1)) (α : Fin a.external → JetLeg) (x : Fin a.external → V) :=
    sourceRGRawColorContraction g (r+1) a
      (fun j => vacuumPlanarSpatialRestrict V (fun _ => T (subword e owner j)) [])
      a.external α (Subtype.val ∘ x)
  let w (α : Fin a.external → JetLeg) (x : Fin a.external → V) :=
    ExteriorAlgebra.ιMulti ℂ a.external (fun j => v (α j,x j))
  change (e.length.factorial : ℂ)⁻¹ • (∑ owner, weight owner •
     (a.external.factorial : ℂ)⁻¹ • ∑ α, ∑ x, Z owner α x • w α x) =
     (a.external.factorial : ℂ)⁻¹ •
       ∑ α, ∑ x, (((e.length.factorial : ℂ)⁻¹) * ∑ owner, weight owner * Z owner α x) • w α x
  have hTerm (owner : Fin e.length → Fin (r+1)) :
      weight owner • (a.external.factorial : ℂ)⁻¹ • (∑ α, ∑ x, Z owner α x • w α x) =
        (a.external.factorial : ℂ)⁻¹ • ∑ α, ∑ x, (weight owner * Z owner α x) • w α x := by
    rw [smul_comm (weight owner)]
    simp only [Finset.smul_sum, smul_smul]
  simp_rw [hTerm]
  rw [← Finset.smul_sum, smul_comm ((e.length.factorial : ℂ)⁻¹)]
  congr 1
  rw [Finset.sum_comm, Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro α _
  rw [Finset.sum_comm, Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro x _
  rw [← Finset.sum_smul, smul_smul]

end TiltedIsing.Impl.RG.Packet3

