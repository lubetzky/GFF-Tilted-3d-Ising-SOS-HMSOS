-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumAllWordOuterActivity
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumAllWordLabelledPolynomial
import all TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumAllWordLabelledPolynomial
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Analytic.IteratedFDeriv
import Mathlib.Tactic

/-! # Permuting labelled source directions on the same patch window -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Grassmann Lozenge
open scoped FirstSourceGaussianBanach

/-- Relabelling the slots of a fixed original patch window preserves the
normalized based scalar derivative. The coordinate permutation acts before
the derivative, so coincident physical edges retain their distinct slots. -/
theorem physicalT3_nativeUV_windowTaylor_eq_of_permutation
    {Ξ : Type} [TopologicalSpace Ξ] (D : RGAdmissible Ξ) (β : ℝ) (ξ : Ξ)
    (w : LiquidHoneycombWeights) {m n : ℕ} (e : Fin m → CoefficientRgEdge)
    (τ : Equiv.Perm (Fin m)) (W : Finset HexVertex) (loc : HexVertex → Fin n)
    (L : Algebra n →L[ℂ] ℂ) :
    let Z (marks : Fin m → CoefficientRgEdge) := allWordPlanarWindowPolynomial D β ξ w marks W loc
    let f marks (t : Fin m → ℂ) := Complex.log (L (Z marks t) / L (Z marks 0))
    L (Z e 0) ≠ 0 →
    L (Z (e ∘ τ) 0) ≠ 0 ∧
    iteratedFDeriv ℂ m (f (e ∘ τ)) 0 (allWordCoordinateDirection m) =
      iteratedFDeriv ℂ m (f e) 0 (allWordCoordinateDirection m) := by
  classical
  intro Z f hNonzero
  let P : (Fin m → ℂ) →L[ℂ] (Fin m → ℂ) :=
    ContinuousLinearMap.pi fun i => ContinuousLinearMap.proj (τ.symm i)
  have hZ (t : Fin m → ℂ) : Z (e ∘ τ) t = Z e (P t) := by
    unfold Z allWordPlanarWindowPolynomial
    congr 1
    apply Finset.sum_congr rfl
    intro v _
    unfold vacuumPlanarWindowInput physicalT3PlanarLabelledWindowAmplitude
    dsimp only [Function.comp_apply]
    have hSum : (∑ i, if torusFirstStepSourceEdge (e (τ i)) ∈ v.edges then t i else 0) =
        ∑ i, if torusFirstStepSourceEdge (e i) ∈ v.edges then P t i else 0 := by
      simpa only [P, ContinuousLinearMap.pi_apply, ContinuousLinearMap.proj_apply,
        Equiv.symm_apply_apply] using
        Equiv.sum_comp τ (fun j => if torusFirstStepSourceEdge (e j) ∈ v.edges then P t j else 0)
    rw [hSum]
  refine ⟨by simpa only [hZ 0, map_zero] using hNonzero, ?_⟩
  have hEq : f (e ∘ τ) = f e ∘ P := by
    funext t
    change Complex.log (L (Z (e ∘ τ) t) / L (Z (e ∘ τ) 0)) =
      Complex.log (L (Z e (P t)) / L (Z e 0))
    rw [hZ t,hZ 0,map_zero]
  let X (t : Fin m → ℂ) := ∑ v ∈ vacuumPlanarWindowInputs W,
    vacuumPlanarWindowInput loc (physicalT3PlanarLabelledWindowAmplitude D β ξ w e t) v
  have hX := allWord_outerInsertion_analyticAt D β ξ w e W loc 0
  have hAnalyticZ : AnalyticAt ℂ (Z e) 0 := (NormedSpace.exp_analytic (𝕂 := ℂ) (X 0)).comp hX
  have hAnalytic : AnalyticAt ℂ (f e) 0 :=
    (((L.analyticAt _).comp hAnalyticZ).div_const (c := L (Z e 0))).clog
      (by
        change L (Z e 0) / L (Z e 0) ∈ Complex.slitPlane
        rw [div_self hNonzero]
        exact Complex.one_mem_slitPlane)
  obtain ⟨p, r, hp⟩ := hAnalytic
  have hp₀ : HasFPowerSeriesOnBall (f e) p (P (0 : Fin m → ℂ)) r := by rwa [map_zero]
  have hP := hp₀.compContinuousLinearMap (u := P)
  let v := allWordCoordinateDirection m
  have hDir (i : Fin m) : P (v i) = v (τ i) := by
    funext j
    change v i (τ.symm j) = v (τ i) j
    simp only [v, allWordCoordinateDirection]
    have he : τ.symm j = i ↔ j = τ i := by rw [Equiv.symm_apply_eq]
    by_cases hj : j = τ i <;> simp [hj, he]
  rw [hEq, hP.iteratedFDeriv_eq_sum_of_completeSpace, hp.iteratedFDeriv_eq_sum_of_completeSpace]
  change (∑ π : Equiv.Perm (Fin m), p m (fun i => P (v (π i)))) =
    ∑ π : Equiv.Perm (Fin m), p m (fun i => v (π i))
  simp_rw [hDir]
  exact Equiv.sum_comp (Equiv.mulLeft τ) (fun π : Equiv.Perm (Fin m) => p m (v ∘ π))

end TiltedIsing.Impl.RG.Packet3
