-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarAmplitude
public import TiltedIsing.Impl.RG.FirstTreesCanonicalFamily
import TiltedIsing.Impl.RG.CoefficientRgSourceRunningAllocation
import Mathlib.Tactic

/-! # Small free activities with the exact two-mark allocation -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Lozenge

/-- Allocating labelled sources to an interaction endpoint keeps the
 thin and fat rates. The incidence multipliers have modulus at
most one, including at a repeated mark. -/
theorem vacuumPlanar_allocatedAmplitude_norm_le_split
    {Ξ : Type} [TopologicalSpace Ξ] {D : RGAdmissible Ξ} {β : ℝ} {hβ : β ∈ D.betaRange}
    {ξ : Ξ} {hξ : ξ ∈ D.parameterRange} (Q : RGCoefficientSplitCertificate D β hβ ξ hξ)
    (w : LiquidHoneycombWeights) (P : RGPlanarPattern) (e : List CoefficientRgEdge) :
    ‖vacuumPlanarAllocatedAmplitude D β ξ w (.inl P) e‖ ≤
      ‖firstTreeCanonicalInputCoefficient Q w (fun _ => 1) (P,false)‖ +
        ‖firstTreeCanonicalInputCoefficient Q w (fun _ => 1) (P,true)‖ := by
  classical
  let edges := rgPlanarPatternEdges P
  let a (f : CoefficientRgEdge) : ℂ := if torusFirstStepSourceEdge f ∈ edges then 1 else 0
  have ha (es : List CoefficientRgEdge) : ‖(es.map a).prod‖ ≤ 1 := by
    induction es with
    | nil => simp
    | cons x xs ih =>
      simp only [List.map_cons, List.prod_cons, norm_mul]
      by_cases hx : torusFirstStepSourceEdge x ∈ edges
      · simpa only [a, if_pos hx, norm_one, one_mul] using ih
      · simp [a, hx]
  have hs := firstTreeCanonicalInputCoefficient_add Q w (fun _ => 1) P
  unfold vacuumPlanarAllocatedAmplitude
  simp only [Sum.isRight_inl, Bool.false_eq_true, false_and, ite_false]
  change ‖(-1 : ℂ) ^ edges.card * (((D.planarCoefficient β ξ P : ℝ) : ℂ) *
    ∏ f ∈ rgPlanarPatternEdges P, rgPlanarBerezinEdgeCoefficient w (fun _ => 1) f) * (e.map a).prod‖ ≤ _
  rw [← hs, norm_mul, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul]
  rw [mul_comm]
  exact (mul_le_of_le_one_left (norm_nonneg _) (ha e)).trans (norm_add_le _ _)

/-- Assigning a small activity to the free inputs costs at most its
inverse square. A tuple with a nonzero coefficient has at most two
free inputs, even when the labels are coincident. -/
theorem vacuumPlanar_allocatedAmplitude_prod_le_of_freeReserve
    {Ξ : Type} {V : Type*} [TopologicalSpace Ξ] [Fintype V] [DecidableEq V]
    (D : RGAdmissible Ξ) (β : ℝ) (ξ : Ξ) (w : LiquidHoneycombWeights)
    (P : V → TorusFirstTreesPlanarInput) (owner : Fin 2 → V) (e : Fin 2 → CoefficientRgEdge)
    {a : ℝ} (ha : 0 < a) (ha₁ : a ≤ 1) :
    let u v := ‖vacuumPlanarAllocatedAmplitude D β ξ w (P v) (sourceAllocatedDirections owner e v)‖
    (∏ v, u v) ≤ (∏ v, (if (P v).isRight then a else 1) * u v) / a ^ 2 := by
  classical
  intro u
  by_cases hprod : (∏ v, u v) = 0
  · rw [hprod]
    apply div_nonneg _ (sq_nonneg _)
    apply Finset.prod_nonneg
    intro v _
    exact mul_nonneg (by split_ifs <;> positivity) (norm_nonneg _)
  let J : Finset V := Finset.univ.filter (fun v => (P v).isRight)
  have hJ : J ⊆ Finset.univ.image owner := by
    intro v hv
    have hPv : (P v).isRight = true := (Finset.mem_filter.mp hv).2
    by_contra h
    have howner (j : Fin 2) : owner j ≠ v := fun hj => h (Finset.mem_image.mpr ⟨j, Finset.mem_univ _, hj⟩)
    have hnil : sourceAllocatedDirections owner e v = [] := by
      rw [sourceAllocatedDirections, List.filterMap_eq_nil_iff]
      intro p hp
      obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hp
      simp [howner j]
    have hz : u v = 0 := by simp [u, vacuumPlanarAllocatedAmplitude, hPv, hnil]
    exact hprod (Finset.prod_eq_zero (Finset.mem_univ v) hz)
  have hcount : J.card ≤ 2 := (Finset.card_le_card hJ).trans (by simpa using
    (Finset.card_image_le (s := (Finset.univ : Finset (Fin 2))) (f := owner)))
  have hp : (∏ v, if (P v).isRight then a else 1) = a ^ J.card := by
    rw [← Finset.prod_filter]
    exact Finset.prod_const a
  rw [Finset.prod_mul_distrib, hp, le_div_iff₀ (sq_pos_of_pos ha), mul_comm (∏ v, u v)]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one ha.le ha₁ hcount)
    (Finset.prod_nonneg fun _ _ => norm_nonneg _)

end TiltedIsing.Impl.RG.Packet3

