-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumSpatialFieldBareTuple
import TiltedIsing.Impl.RG.CoefficientRgSourceRunningAllocation
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic

/-! # Labelled finite primitive plane logarithm -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Grassmann Lozenge Transfer Weak51
open scoped FirstSourceGaussianBanach

/-- The source factor of a primitive plane input on a list of labelled
directions. A free endpoint contributes the exponential minus one. The
coefficient uses the original Berezin factors in physical pair order. -/
@[expose] noncomputable def physicalT3PlanarLabelledWindowAmplitude
    {Ξ : Type} [TopologicalSpace Ξ] (D : RGAdmissible Ξ) (β : ℝ) (ξ : Ξ)
    (w : LiquidHoneycombWeights) {m : ℕ} (e : Fin m → CoefficientRgEdge)
    (A : Fin m → ℂ) (P : TorusFirstTreesPlanarInput) : ℂ :=
  let b := (-1 : ℂ)^P.edges.card * (P.bareCoefficient D β ξ *
    ∏ t ∈ P.edges, rgPlanarBerezinEdgeCoefficient w (fun _ => 1) t)
  let x := ∑ i, if torusFirstStepSourceEdge (e i) ∈ P.edges then A i else 0
  b * (if P.isRight then Complex.exp x - 1 else Complex.exp x)

private noncomputable def vacuumPlanarWindowMarkedLinear
    {m : ℕ} (e : Fin m → CoefficientRgEdge) (P : TorusFirstTreesPlanarInput) : (Fin m → ℂ) →L[ℂ] ℂ :=
  ∑ i, if torusFirstStepSourceEdge (e i) ∈ P.edges then ContinuousLinearMap.proj i else 0

private theorem vacuumPlanarWindowMarkedLinear_apply
    {m : ℕ} (e : Fin m → CoefficientRgEdge) (P : TorusFirstTreesPlanarInput) (A : Fin m → ℂ) :
    vacuumPlanarWindowMarkedLinear e P A =
      ∑ i, if torusFirstStepSourceEdge (e i) ∈ P.edges then A i else 0 := by
  unfold vacuumPlanarWindowMarkedLinear
  rw [sum_apply]
  apply Finset.sum_congr rfl
  intro i _
  split_ifs <;> rfl

private theorem vacuumPlanarWindowMarkedLinear_single
    {m : ℕ} (e : Fin m → CoefficientRgEdge) (P : TorusFirstTreesPlanarInput) (i : Fin m) :
    vacuumPlanarWindowMarkedLinear e P (Pi.single i 1) =
      if torusFirstStepSourceEdge (e i) ∈ P.edges then 1 else 0 := by
  rw [vacuumPlanarWindowMarkedLinear_apply, Finset.sum_eq_single i]
  · simp
  · intro j _ hj
    simp [Pi.single_eq_of_ne hj]
  · simp

private theorem vacuumPlanar_scaledExp_fderiv {X : Type*}
    [NormedAddCommGroup X] [NormedSpace ℂ X]
    (M : X →L[ℂ] ℂ) (c d : ℂ) (x v : X) :
    fderiv ℂ (fun y => c * (Complex.exp (M y) - d)) x v =
      (c * M v) * Complex.exp (M x) := by
  have h := (((M.hasFDerivAt (x := x)).cexp).sub_const d).const_mul c
  rw [h.fderiv]
  simp only [smul_apply, smul_eq_mul]
  ring

private theorem physicalT3PlanarLabelledWindowAmplitude_analyticAt
    {Ξ : Type} [TopologicalSpace Ξ] (D : RGAdmissible Ξ) (β : ℝ) (ξ : Ξ)
    (w : LiquidHoneycombWeights) {m : ℕ} (e : Fin m → CoefficientRgEdge)
    (P : TorusFirstTreesPlanarInput) (x : Fin m → ℂ) :
    AnalyticAt ℂ (fun A => physicalT3PlanarLabelledWindowAmplitude D β ξ w e A P) x := by
  let M := vacuumPlanarWindowMarkedLinear e P
  let d : ℂ := if P.isRight then 1 else 0
  let c := (-1 : ℂ)^P.edges.card * (P.bareCoefficient D β ξ *
    ∏ t ∈ P.edges, rgPlanarBerezinEdgeCoefficient w (fun _ => 1) t)
  refine ((analyticAt_const (v := c)).fun_mul ((M.analyticAt x).cexp'.sub
    (analyticAt_const (v := d)))).congr (Filter.Eventually.of_forall fun A => ?_)
  change c * (Complex.exp (M A) - d) = physicalT3PlanarLabelledWindowAmplitude D β ξ w e A P
  unfold physicalT3PlanarLabelledWindowAmplitude M
  rw [vacuumPlanarWindowMarkedLinear_apply]
  unfold c d
  split_ifs <;> simp

/-- At zero source, differentiating one window endpoint in its
allocated labelled directions gives exactly the original planar
amplitude. Each label contributes its own indicator factor; a free endpoint with no mark contributes zero. -/
private theorem physicalT3PlanarLabelledWindowAmplitude_directional_zero_eq_allocated
    {Ξ : Type} [TopologicalSpace Ξ] (D : RGAdmissible Ξ) (β : ℝ) (ξ : Ξ)
    (w : LiquidHoneycombWeights) {m : ℕ} (e : Fin m → CoefficientRgEdge)
    (P : TorusFirstTreesPlanarInput) (marks : List (Fin m)) :
    sourceDirectionalDerivative (marks.map (fun i => (Pi.single i 1 : Fin m → ℂ)))
      (fun A => physicalT3PlanarLabelledWindowAmplitude D β ξ w e A P) 0 =
    vacuumPlanarAllocatedAmplitude D β ξ w P (marks.map e) := by
  classical
  let c := (-1 : ℂ)^P.edges.card * (P.bareCoefficient D β ξ *
    ∏ t ∈ P.edges, rgPlanarBerezinEdgeCoefficient w (fun _ => 1) t)
  let M := vacuumPlanarWindowMarkedLinear e P
  let v (i : Fin m) : Fin m → ℂ := Pi.single i 1
  let ind (i : Fin m) : ℂ := if torusFirstStepSourceEdge (e i) ∈ P.edges then 1 else 0
  let d : ℂ := if P.isRight then 1 else 0
  have he : (fun A => physicalT3PlanarLabelledWindowAmplitude D β ξ w e A P) =
      fun A => c * (Complex.exp (M A) - d) := by
    funext A
    unfold physicalT3PlanarLabelledWindowAmplitude M
    rw [vacuumPlanarWindowMarkedLinear_apply]
    unfold d c
    split_ifs <;> simp
  have hg (i : Fin m) (is : List (Fin m)) :
      sourceDirectionalDerivative ((i :: is).map v) (fun A => c * (Complex.exp (M A) - d)) =
        fun A => (c * ((i :: is).map ind).prod) * Complex.exp (M A) := by
    induction is generalizing i with
    | nil =>
      funext A
      simp only [List.map_cons, List.map_nil, sourceDirectionalDerivative, List.prod_cons,
        List.prod_nil, mul_one]
      rw [vacuumPlanar_scaledExp_fderiv]
      rw [show M (v i) = ind i from vacuumPlanarWindowMarkedLinear_single e P i]
    | cons j is ih =>
      funext A
      simp only [List.map_cons, sourceDirectionalDerivative]
      have htail : (fun A => fderiv ℂ (sourceDirectionalDerivative (is.map v)
            (fun y => c * (Complex.exp (M y) - d))) A (v j)) =
          fun A => (c * ((j :: is).map ind).prod) * Complex.exp (M A) := ih j
      rw [htail]
      have he' : (fun A => (c * ((j :: is).map ind).prod) * Complex.exp (M A)) =
          fun A => (c * ((j :: is).map ind).prod) * (Complex.exp (M A) - 0) := by
        simp only [sub_zero]
      rw [he', vacuumPlanar_scaledExp_fderiv,
        show M (v i) = ind i from vacuumPlanarWindowMarkedLinear_single e P i]
      simp only [List.map_cons, List.prod_cons]
      ring
  change sourceDirectionalDerivative (marks.map v) _ 0 = _
  rw [he]
  cases marks with
  | nil =>
    simp only [List.map_nil, sourceDirectionalDerivative, map_zero, Complex.exp_zero]
    unfold vacuumPlanarAllocatedAmplitude d c
    split_ifs <;> simp_all
  | cons i is =>
    rw [hg]
    change c * ((i :: is).map ind).prod * Complex.exp (M 0) = _
    rw [map_zero, Complex.exp_zero, mul_one]
    simp [vacuumPlanarAllocatedAmplitude, c, ind, List.map_map, Function.comp_def]

private theorem allocatedDirections_map {k m : ℕ} (owner : Fin m → Fin k)
    (i : Fin k) {X : Type*} (v : Fin m → X) :
    sourceAllocatedDirections owner v i = (sourceAllocatedDirections owner id i).map v := by
  classical
  simp only [sourceAllocatedDirections, List.ofFn_eq_map, List.filterMap_map, List.map_filterMap]
  congr 1
  funext j
  by_cases h : owner j = i <;> simp [h]

private theorem fieldTuple_eq_allocatedSum
    {Ξ : Type} [TopologicalSpace Ξ] (D : RGAdmissible Ξ) (β : ℝ) (ξ : Ξ)
    (w : LiquidHoneycombWeights) {m : ℕ} (e : Fin m → CoefficientRgEdge)
    {n d k : ℕ} (C : Matrix (Fin n) (Fin n) ℂ)
    (loc : HexVertex → Fin n) (emit : GeneratorSpace n →ₗ[ℂ] GeneratorSpace d)
    (P : Fin (k+1) → TorusFirstTreesPlanarInput) (I : Finset (Fin (2*d))) :
    let v (i : Fin m) : Fin m → ℂ := Pi.single i 1
    let word := vacuumBarePlanarWords P
    let label := firstTreeInputSlotLabel word
    let M := C.submatrix (loc ∘ label) (loc ∘ label)
    let wave (x : HexVertex) := emit (if x.2 then whiteVector (loc x) else blackVector (loc x))
    let H (h : PhysicalFieldBarePlanarHistory P d) :=
      torusFirstStepBBFCoordinateEntry M (firstTreeInputWordFamily word)
        (fun l => !(label l).2) id id (wave ∘ label) I h
    let F (A : Fin m → ℂ) := ((k+1).factorial : ℂ)⁻¹ *
      (monomialBasis d).coord I (gaussianCovarianceJointCumulant C (fun i =>
        ExteriorAlgebra.map (LinearMap.id.prod emit)
          (vacuumPlanarWindowInput loc (physicalT3PlanarLabelledWindowAmplitude D β ξ w e A) (P i))))
    (m.factorial : ℂ)⁻¹ * iteratedFDeriv ℂ m F 0 v =
      ∑ owner : Fin m → Fin (k+1), ∑' h : PhysicalFieldBarePlanarHistory P d,
        (m.factorial : ℂ)⁻¹ * ((k+1).factorial : ℂ)⁻¹ * (∏ i,
          vacuumPlanarAllocatedAmplitude D β ξ w (P i) (sourceAllocatedDirections owner e i)) * H h := by
  classical
  intro v word label M wave H F
  let amp (i : Fin (k+1)) := fun A => physicalT3PlanarLabelledWindowAmplitude D β ξ w e A (P i)
  let c := ((k+1).factorial : ℂ)⁻¹ * ∑' h, H h
  have han (i : Fin (k+1)) : AnalyticAt ℂ (amp i) 0 :=
    physicalT3PlanarLabelledWindowAmplitude_analyticAt D β ξ w e (P i) 0
  have hprod : AnalyticAt ℂ (fun A => ∏ i, amp i A) 0 :=
    Finset.univ.analyticAt_fun_prod (fun i _ => han i)
  have he : F = fun A => c • ∏ i, amp i A := by
    funext A
    unfold F
    rw [vacuumPlanarWindow_fieldCumulant_eq_histories]
    change ((k+1).factorial : ℂ)⁻¹ * ((∏ i, amp i A) * ∑' h, H h) = c * ∏ i, amp i A
    unfold c
    ring
  rw [he, iteratedFDeriv_const_smul_apply' hprod.contDiffAt, smul_apply, smul_eq_mul,
    iteratedFDeriv_prod_eq_sourceAllocations amp han m v]
  have hall (owner : Fin m → Fin (k+1)) (i : Fin (k+1)) :
      sourceDirectionalDerivative (sourceAllocatedDirections owner v i) (amp i) 0 =
        vacuumPlanarAllocatedAmplitude D β ξ w (P i) (sourceAllocatedDirections owner e i) := by
    rw [allocatedDirections_map owner i v, allocatedDirections_map owner i e]
    exact physicalT3PlanarLabelledWindowAmplitude_directional_zero_eq_allocated D β ξ w e (P i)
      (sourceAllocatedDirections owner id i)
  simp only [hall, Finset.mul_sum, tsum_mul_left]
  apply Finset.sum_congr rfl
  intro owner _
  unfold c
  ring

/-- At every finite primitive input cutoff and positive formal connected
order, the original planar logarithm reads as a finite sum of labelled
allocations and BBF histories. The cutoff retains interactions that
do not project injectively to a torus. With the empty exterior coordinate
the same identity reads the scalar at this primitive contraction. -/
theorem physicalT3PlanarWindow_fieldLogOrder_eq_allocatedSum
    {Ξ : Type} [TopologicalSpace Ξ] (D : RGAdmissible Ξ) (β : ℝ) (ξ : Ξ)
    (w : LiquidHoneycombWeights) {m : ℕ} (e : Fin m → CoefficientRgEdge)
    {n d k : ℕ} (C : Matrix (Fin n) (Fin n) ℂ) (loc : HexVertex → Fin n)
    (emit : GeneratorSpace n →ₗ[ℂ] GeneratorSpace d)
    (A : Finset TorusFirstTreesPlanarInput) (I : Finset (Fin (2*d))) :
    let v (i : Fin m) : Fin m → ℂ := Pi.single i 1
    let amp := physicalT3PlanarLabelledWindowAmplitude D β ξ w e
    let Y t := ∑ P ∈ A, vacuumPlanarWindowInput loc (amp t) P
    let J := ExteriorAlgebra.map (LinearMap.id.prod emit)
    let order t := (monomialBasis d).coord I (firstSourceOrdinaryLogCoefficient
      (firstSourceExternalMomentSeries (externalCovarianceFunctional C) (J (Y t))) (k+1))
    let H (P : Fin (k+1) → TorusFirstTreesPlanarInput) :=
      let word := vacuumBarePlanarWords P
      let label := firstTreeInputSlotLabel word
      let M := C.submatrix (loc ∘ label) (loc ∘ label)
      let wave (x : HexVertex) := emit (if x.2 then whiteVector (loc x) else blackVector (loc x))
      fun h : PhysicalFieldBarePlanarHistory P d =>
        torusFirstStepBBFCoordinateEntry M (firstTreeInputWordFamily word)
          (fun l => !(label l).2) id id (wave ∘ label) I h
    (m.factorial : ℂ)⁻¹ * iteratedFDeriv ℂ m order 0 v =
      ∑ P : Fin (k+1) → A, ∑ owner : Fin m → Fin (k+1),
        ∑ h : PhysicalFieldBarePlanarHistory (Subtype.val ∘ P) d,
          (m.factorial : ℂ)⁻¹ * ((k+1).factorial : ℂ)⁻¹ * (∏ i,
            vacuumPlanarAllocatedAmplitude D β ξ w (P i).val
              (sourceAllocatedDirections owner e i)) * H (Subtype.val ∘ P) h := by
  classical
  intro v amp Y J order H
  let F (P : Fin (k+1) → A) (t : Fin m → ℂ) :=
    ((k+1).factorial : ℂ)⁻¹ * (monomialBasis d).coord I (gaussianCovarianceJointCumulant C
      (fun i => J (vacuumPlanarWindowInput loc (amp t) (P i).val)))
  have horder : order = fun t => ∑ P : Fin (k+1) → A, F P t := by
    funext t
    have hY : J (Y t) = ∑ P : A, J (vacuumPlanarWindowInput loc (amp t) P.val) := by
      rw [show Y t = _ from rfl, map_sum, ← Finset.attach_eq_univ]
      exact (Finset.sum_attach A (fun P => J (vacuumPlanarWindowInput loc (amp t) P))).symm
    unfold order
    rw [hY, ← firstSourceGaussianTupleCumulant_log_coefficient (m := k+1) C
      (fun P : A => J (vacuumPlanarWindowInput loc (amp t) P.val)), map_sum]
    simp only [F, map_smul, smul_eq_mul]
  have han (P : Fin (k+1) → A) : AnalyticAt ℂ (F P) 0 := by
    have hF : F P = fun t => ((k+1).factorial : ℂ)⁻¹ *
        ((∏ i, amp t (P i).val) * ∑' h, H (Subtype.val ∘ P) h) := by
      funext t
      unfold F
      exact congrArg (((k+1).factorial : ℂ)⁻¹ * ·)
        (vacuumPlanarWindow_fieldCumulant_eq_histories C loc emit (amp t) (Subtype.val ∘ P) I)
    rw [hF]
    exact analyticAt_const.mul ((Finset.univ.analyticAt_fun_prod (fun i _ =>
      physicalT3PlanarLabelledWindowAmplitude_analyticAt D β ξ w e (P i).val 0)).mul analyticAt_const)
  rw [horder, iteratedFDeriv_fun_sum_apply (u := Finset.univ) (fun P _ => (han P).contDiffAt)]
  simp only [sum_apply, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro P _
  simpa only [tsum_fintype, F, J, H, amp, v, Function.comp_apply] using
    fieldTuple_eq_allocatedSum D β ξ w e C loc emit (Subtype.val ∘ P) I

end TiltedIsing.Impl.RG.Packet3

