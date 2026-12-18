-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumWindowReadoutLimit
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic

/-! # Read the labelled marks of the original planar window insertion -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Grassmann Lozenge

private noncomputable def vacuumPlanarWindowMarkedLinear
    (e : Fin 2 → CoefficientRgEdge) (P : TorusFirstTreesPlanarInput) : (Fin 2 → ℂ) →L[ℂ] ℂ :=
  ∑ i, if torusFirstStepSourceEdge (e i) ∈ P.edges then ContinuousLinearMap.proj i else 0

private theorem vacuumPlanarWindowMarkedLinear_apply
    (e : Fin 2 → CoefficientRgEdge) (P : TorusFirstTreesPlanarInput) (A : Fin 2 → ℂ) :
    vacuumPlanarWindowMarkedLinear e P A =
      ∑ i, if torusFirstStepSourceEdge (e i) ∈ P.edges then A i else 0 := by
  unfold vacuumPlanarWindowMarkedLinear
  rw [sum_apply]
  apply Finset.sum_congr rfl
  intro i _
  split_ifs <;> rfl

private theorem vacuumPlanarWindowMarkedLinear_single
    (e : Fin 2 → CoefficientRgEdge) (P : TorusFirstTreesPlanarInput) (i : Fin 2) :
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

private theorem vacuumPlanarWindowAmplitude_analyticAt
    {Ξ : Type} [TopologicalSpace Ξ] (D : RGAdmissible Ξ) (β : ℝ) (ξ : Ξ)
    (w : LiquidHoneycombWeights) (e : Fin 2 → CoefficientRgEdge)
    (P : TorusFirstTreesPlanarInput) (x : Fin 2 → ℂ) :
    AnalyticAt ℂ (fun A => vacuumPlanarWindowAmplitude D β ξ w e A P) x := by
  let M := vacuumPlanarWindowMarkedLinear e P
  let d : ℂ := if P.isRight then 1 else 0
  let c := (-1 : ℂ)^P.edges.card * (P.bareCoefficient D β ξ *
    ∏ t ∈ P.edges, rgPlanarBerezinEdgeCoefficient w (fun _ => 1) t)
  refine ((analyticAt_const (v := c)).fun_mul ((M.analyticAt x).cexp'.sub
    (analyticAt_const (v := d)))).congr (Filter.Eventually.of_forall fun A => ?_)
  change c * (Complex.exp (M A) - d) = vacuumPlanarWindowAmplitude D β ξ w e A P
  unfold vacuumPlanarWindowAmplitude M
  rw [vacuumPlanarWindowMarkedLinear_apply]
  unfold c d
  split_ifs <;> simp

/-- At zero source, differentiating one window endpoint in its
allocated labelled directions gives exactly the original planar
amplitude. Two labels on the same edge contribute two indicator
factors; a free endpoint with no mark contributes zero. -/
theorem vacuumPlanarWindowAmplitude_directional_zero_eq_allocated
    {Ξ : Type} [TopologicalSpace Ξ] (D : RGAdmissible Ξ) (β : ℝ) (ξ : Ξ)
    (w : LiquidHoneycombWeights) (e : Fin 2 → CoefficientRgEdge)
    (P : TorusFirstTreesPlanarInput) (marks : List (Fin 2)) :
    sourceDirectionalDerivative (marks.map (fun i => (Pi.single i 1 : Fin 2 → ℂ)))
      (fun A => vacuumPlanarWindowAmplitude D β ξ w e A P) 0 =
    vacuumPlanarAllocatedAmplitude D β ξ w P (marks.map e) := by
  classical
  let c := (-1 : ℂ)^P.edges.card * (P.bareCoefficient D β ξ *
    ∏ t ∈ P.edges, rgPlanarBerezinEdgeCoefficient w (fun _ => 1) t)
  let M := vacuumPlanarWindowMarkedLinear e P
  let v (i : Fin 2) : Fin 2 → ℂ := Pi.single i 1
  let ind (i : Fin 2) : ℂ := if torusFirstStepSourceEdge (e i) ∈ P.edges then 1 else 0
  let d : ℂ := if P.isRight then 1 else 0
  have he : (fun A => vacuumPlanarWindowAmplitude D β ξ w e A P) =
      fun A => c * (Complex.exp (M A) - d) := by
    funext A
    unfold vacuumPlanarWindowAmplitude M
    rw [vacuumPlanarWindowMarkedLinear_apply]
    unfold d c
    split_ifs <;> simp
  have hg (i : Fin 2) (is : List (Fin 2)) :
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

private theorem vacuumPlanar_allocatedDirections_map {k : ℕ} (owner : Fin 2 → Fin k)
    (a : Fin k) {X : Type*} (v : Fin 2 → X) :
    sourceAllocatedDirections owner v a = (sourceAllocatedDirections owner id a).map v := by
  simp only [sourceAllocatedDirections, List.ofFn_succ, List.ofFn_zero,
    List.filterMap_cons, List.filterMap_nil, id_eq]
  by_cases h₀ : owner 0 = a <;> by_cases h₁ : owner 1 = a <;> simp [h₀,h₁]

/-- The two-mark coefficient of a complete original window cumulant
is its BBF sum with the literal allocations and a single global
source factorial. The sum includes the allocation putting both
marks on one endpoint, including in the unary connected order. -/
theorem vacuumPlanarWindow_cumulant_twoReadout_eq_allocatedHistories
    {Ξ : Type} [TopologicalSpace Ξ] (D : RGAdmissible Ξ) (β : ℝ) (ξ : Ξ)
    (w : LiquidHoneycombWeights) (e : Fin 2 → CoefficientRgEdge)
    {n k : ℕ} (C : Matrix (Fin n) (Fin n) ℂ) (loc : HexVertex → Fin n)
    (P : Fin (k+1) → TorusFirstTreesPlanarInput) :
    let v (i : Fin 2) : Fin 2 → ℂ := Pi.single i 1
    let word := vacuumBarePlanarWords P
    let label := firstTreeInputSlotLabel word
    let M := C.submatrix (loc ∘ label) (loc ∘ label)
    let H := ∑' h : VacuumBarePlanarHistory P,
      torusFirstStepBBFCoordinateEntry M (firstTreeInputWordFamily word)
        (fun l => !(label l).2) id id (fun _ => 0) ∅ h
    (2 : ℂ)⁻¹ * iteratedFDeriv ℂ 2 (fun A =>
      firstSourceCumulantMultilinear (gaussianCovarianceFunctional C)
        (fun i => vacuumPlanarWindowInput loc (vacuumPlanarWindowAmplitude D β ξ w e A) (P i))) 0 v =
      (2 : ℂ)⁻¹ * (∑ owner : Fin 2 → Fin (k+1), ∏ i,
        vacuumPlanarAllocatedAmplitude D β ξ w (P i) (sourceAllocatedDirections owner e i)) * H := by
  classical
  intro v word label M H
  let amp (i : Fin (k+1)) := fun A => vacuumPlanarWindowAmplitude D β ξ w e A (P i)
  have han (i : Fin (k+1)) : AnalyticAt ℂ (amp i) 0 :=
    vacuumPlanarWindowAmplitude_analyticAt D β ξ w e (P i) 0
  have hprod : AnalyticAt ℂ (fun A => ∏ i, amp i A) 0 :=
    Finset.univ.analyticAt_fun_prod (fun i _ => han i)
  have he : (fun A => firstSourceCumulantMultilinear (gaussianCovarianceFunctional C)
      (fun i => vacuumPlanarWindowInput loc (vacuumPlanarWindowAmplitude D β ξ w e A) (P i))) =
      fun A => H • ∏ i, amp i A := by
    funext A
    rw [vacuumPlanarWindow_cumulant_eq_histories]
    change (∏ i, amp i A) * H = H * (∏ i, amp i A)
    exact mul_comm _ _
  rw [he, iteratedFDeriv_const_smul_apply' hprod.contDiffAt, smul_apply, smul_eq_mul,
    iteratedFDeriv_prod_eq_sourceAllocations amp han 2 v]
  have hall (owner : Fin 2 → Fin (k+1)) (i : Fin (k+1)) :
      sourceDirectionalDerivative (sourceAllocatedDirections owner v i) (amp i) 0 =
        vacuumPlanarAllocatedAmplitude D β ξ w (P i) (sourceAllocatedDirections owner e i) := by
    rw [vacuumPlanar_allocatedDirections_map owner i v, vacuumPlanar_allocatedDirections_map owner i e]
    exact vacuumPlanarWindowAmplitude_directional_zero_eq_allocated D β ξ w e (P i)
      (sourceAllocatedDirections owner id i)
  simp only [hall]
  ring

end TiltedIsing.Impl.RG.Packet3

