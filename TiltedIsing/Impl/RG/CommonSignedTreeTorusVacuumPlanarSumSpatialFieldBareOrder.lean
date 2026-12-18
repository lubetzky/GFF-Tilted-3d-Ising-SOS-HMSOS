-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumSpatialFieldBareTuple
import all TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumContactCoefficient
import Mathlib.Tactic

/-! # Allocations of a complete bare field order in a site window -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Grassmann Lozenge Transfer Weak51
open scoped FirstSourceGaussianBanach

/-- At each finite site-window order, the labelled field derivative is the
sum of the original allocated tuples, with the exterior assignment retained
in every history. -/
theorem vacuumPlanarWindow_fieldOrder_twoReadout_eq_allocatedHistories
    {Ξ : Type} [TopologicalSpace Ξ] (D : RGAdmissible Ξ) (β : ℝ) (ξ : Ξ)
    (w : LiquidHoneycombWeights) (e : Fin 2 → CoefficientRgEdge)
    {n d k : ℕ} (C : Matrix (Fin n) (Fin n) ℂ) (loc : HexVertex → Fin n)
    (emit : GeneratorSpace n →ₗ[ℂ] GeneratorSpace d)
    (A : Finset TorusFirstTreesPlanarInput) (I : Finset (Fin (2*d))) :
    let v (i : Fin 2) : Fin 2 → ℂ := Pi.single i 1
    let amp := vacuumPlanarWindowAmplitude D β ξ w e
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
    (2 : ℂ)⁻¹ * iteratedFDeriv ℂ 2 order 0 v =
      ∑ P : Fin (k+1) → A, ∑ owner : Fin 2 → Fin (k+1),
        ∑' h : PhysicalFieldBarePlanarHistory (Subtype.val ∘ P) d,
          (2 : ℂ)⁻¹ * ((k+1).factorial : ℂ)⁻¹ * (∏ i,
            vacuumPlanarAllocatedAmplitude D β ξ w (P i).val
              (sourceAllocatedDirections owner e i)) * H (Subtype.val ∘ P) h := by
  classical
  intro v amp Y J order H
  let F (P : Fin (k+1) → A) (t : Fin 2 → ℂ) :=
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
      vacuumPlanarWindowAmplitude_analyticAt D β ξ w e (P i).val 0)).mul analyticAt_const)
  rw [horder, iteratedFDeriv_fun_sum_apply (u := Finset.univ) (fun P _ => (han P).contDiffAt)]
  simp only [sum_apply, Finset.mul_sum]
  exact Finset.sum_congr rfl (fun P _ =>
    vacuumPlanarWindow_fieldTuple_twoReadout_eq_allocatedHistories D β ξ w e C loc emit
      (Subtype.val ∘ P) I)

end TiltedIsing.Impl.RG.Packet3

