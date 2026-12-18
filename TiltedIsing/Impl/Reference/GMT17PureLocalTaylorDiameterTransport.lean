-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PureLocalTaylorNonlinearActivity
public import TiltedIsing.Impl.Reference.GMT17PureLocalTaylorSegment
public import TiltedIsing.Impl.Reference.GMT17PureLocalTaylorTrimPatches
import Mathlib.Tactic

/-! # Comparing physical and dimensionless diameters

The Taylor estimate is written in physical coordinates, while the
shell activity uses a rescaled torus. The period and all distances
dilate together. This identifies the support weights in the two
estimates and permits passage to subsets after a sampled replacement.
-/

public section

namespace TiltedIsing.Impl.Reference.GMT20Parameters

open TiltedIsing.Impl.RG SiteCluster

/-- Pairwise grid distances in scale units are the physical quotient
distances divided by the dyadic dilation. -/
theorem dist_scaleTorusPoint_eq_div {L : ℝ} (hL : 0 < L) (N k : ℕ)
    (a b : Fin N × Fin N) :
    dist (scaleTorusPoint L N k a) (scaleTorusPoint L N k b) =
      dist (taylorTorusPoint L (samplePoint L N a)) (taylorTorusPoint L (samplePoint L N b)) /
        (2 : ℝ)^k := by
  have hk : 0 < (2 : ℝ)^k := by positivity
  have hpos (j : Fin N × Fin N) : scaleTorusPoint L N k j =
      taylorTorusPoint (L / (2 : ℝ)^k) (((2 : ℝ)^k)⁻¹ • samplePoint L N j) := by
    simp only [scaleTorusPoint, taylorTorusPoint, Prod.smul_fst, Prod.smul_snd, smul_eq_mul,
      div_eq_inv_mul]
  rw [hpos, hpos, dist_taylorTorusPoint (div_pos hL hk), dist_taylorTorusPoint hL,
    ← smul_sub, quotientRadius_div L _ hk]

/-- The diameter of a finite grid support rescales with the period. -/
theorem diam_scaleTorusPoint_image_eq_div {L : ℝ} (hL : 0 < L) (N k : ℕ)
    (S : Finset (Fin N × Fin N)) :
    Metric.diam (↑(S.image (scaleTorusPoint L N k)) :
      Set (AddCircle (L / 2^k) × AddCircle (L / 2^k))) =
      Metric.diam (↑(S.image (fun j => taylorTorusPoint L (samplePoint L N j))) :
        Set (AddCircle L × AddCircle L)) / (2 : ℝ)^k := by
  classical
  let F := scaleTorusPoint L N k
  let G := fun j => taylorTorusPoint L (samplePoint L N j)
  let A := (↑(S.image F) : Set (AddCircle (L / 2^k) × AddCircle (L / 2^k)))
  let B := (↑(S.image G) : Set (AddCircle L × AddCircle L))
  have hk : 0 < (2 : ℝ)^k := by positivity
  have hA : Bornology.IsBounded A := (S.image F).finite_toSet.isBounded
  have hB : Bornology.IsBounded B := (S.image G).finite_toSet.isBounded
  change Metric.diam A = Metric.diam B / (2 : ℝ)^k
  apply le_antisymm
  · apply Metric.diam_le_of_forall_dist_le (div_nonneg Metric.diam_nonneg hk.le)
    intro x hx y hy
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hx)
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hy)
    rw [show dist (F i) (F j) = dist (G i) (G j) / (2 : ℝ)^k from
      dist_scaleTorusPoint_eq_div hL N k i j]
    exact div_le_div_of_nonneg_right (Metric.dist_le_diam_of_mem hB
      (Finset.mem_coe.mpr (Finset.mem_image_of_mem G hi))
      (Finset.mem_coe.mpr (Finset.mem_image_of_mem G hj))) hk.le
  · rw [div_le_iff₀ hk]
    apply Metric.diam_le_of_forall_dist_le (mul_nonneg Metric.diam_nonneg hk.le)
    intro x hx y hy
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hx)
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hy)
    apply (div_le_iff₀ hk).mp
    rw [← show dist (F i) (F j) = dist (G i) (G j) / (2 : ℝ)^k from
      dist_scaleTorusPoint_eq_div hL N k i j]
    exact Metric.dist_le_diam_of_mem hA
      (Finset.mem_coe.mpr (Finset.mem_image_of_mem F hi))
      (Finset.mem_coe.mpr (Finset.mem_image_of_mem F hj))

/-- The degree gained by moving a single leg is the exact power of its
displacement in the sampled Taylor term. -/
theorem taylorTrimPatch_addedOrder {N : ℕ} (word : List (TaylorTrimLeg N))
    (ps : List (TaylorTrimPatch N)) (hps : taylorTrimPatches word = some ps)
    (p : TaylorTrimPatch N) (hp : p ∈ ps) (i : Fin 3) :
    taylorJetDegree (p.replacement.order i) =
      taylorJetDegree p.moved.order + p.replacement.moment := by
  have hzero : taylorJetDegree (0, 0) = 0 := rfl
  have hcoordinate (a : Bool) : taylorJetDegree (taylorCoordinateOrder a) = 1 := by
    cases a <;> rfl
  match word with
  | [] => simp_all [taylorTrimPatches]
  | [_] | [_, _, _] | _ :: _ :: _ :: _ :: _ :: _ => simp [taylorTrimPatches] at hps
  | [a, b] =>
    simp only [taylorTrimPatches] at hps
    split_ifs at hps with h₂ h₁ hₓ hᵧ
    all_goals
      simp only [Option.some.injEq] at hps
      subst ps
      simp only [List.mem_singleton] at hp
      subst p
    · simp [TaylorReplacement.degree_order, TaylorReplacement.moment, h₂.2, hzero]
    · simp [TaylorReplacement.degree_order, TaylorReplacement.moment, h₁.1, hzero]
    · simp [TaylorReplacement.degree_order, TaylorReplacement.moment, hₓ.2, hcoordinate]
    · simp [TaylorReplacement.degree_order, TaylorReplacement.moment, hᵧ.2, hcoordinate]
  | [a, b, d, e] =>
    simp only [taylorTrimPatches] at hps
    split_ifs at hps with h
    simp only [Option.some.injEq] at hps
    subst ps
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl <;>
      simp [TaylorReplacement.degree_order, TaylorReplacement.moment, h.1, h.2.1, h.2.2.1, hzero]

/-- A Taylor patch increases the total derivative order by exactly its
first or second displacement moment. -/
theorem taylorTrimPatch_totalOrder {N : ℕ} (word : List (TaylorTrimLeg N))
    (ps : List (TaylorTrimPatch N)) (hps : taylorTrimPatches word = some ps)
    (p : TaylorTrimPatch N) (hp : p ∈ ps) (j : Fin N × Fin N) (i : Fin 3) :
    ((p.word j i).map (fun a => taylorJetDegree a.order)).sum =
      (word.map (fun a => taylorJetDegree a.order)).sum + p.replacement.moment := by
  have hsrc := (taylorTrimPatch_support word ps hps p hp j i).1
  have h := taylorTrimPatch_addedOrder word ps hps p hp i
  rw [← hsrc]
  simp only [TaylorTrimPatch.word, TaylorTrimPatch.sourceWord, List.map_cons, List.map_append,
    List.map_map, List.sum_cons, List.sum_append, Function.comp_def, TaylorTrimLeg.anchorAt,
    TaylorReplacement.leg, TaylorTrimLeg.order] at ⊢ h
  omega

end TiltedIsing.Impl.Reference.GMT20Parameters
