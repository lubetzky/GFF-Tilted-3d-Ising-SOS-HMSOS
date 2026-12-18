-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CoefficientRgPhysicalSourceFiniteInitialMovingActiveMark
import TiltedIsing.Impl.RG.CoefficientRgPhysicalSourceFiniteInitialMarkBound

/-! # Source reserve for the actual moving connected coefficient

A positive source radius pays for the absolute sum of the active slots,
with no loss in the tuple order or the volume (the proof of Theorem 5.15 [`thm:torus-first-step`]).
-/

public section

namespace TiltedIsing.Impl.RG

open Lozenge Grassmann
open scoped Classical

/-- Saturating all sources at a nonnegative radius controls the number
of active appearances of a single queried edge with one power of the radius. -/
theorem torusFirstTrees_activeMarkSlots_card_mul_le
    {T : RGTorusShape} {J : Finset (RGTorusEdgeOrbit T)} {r : ℕ}
    (p : Fin r → TorusFirstTreesInput T J) (E : RGTorusEdgeOrbit T)
    {ρ : ℝ} (hρ : 0 ≤ ρ) :
    let active := Finset.univ.filter fun v => E ∈ torusFirstTreesInputSourceEdges (p v) ∧
      ∀ j ≠ v, (p j).isLeft
    ρ * (active.card : ℝ) ≤ ∏ v, ‖torusFirstTreesInputSourceFactor (fun _ => (ρ : ℂ)) (p v)‖ := by
  intro active
  let a (f : RGTorusEdgeOrbit T) : ℂ := if f = E then 1 else 0
  let ordinary (v : Fin r) := ‖torusFirstTreesInputSourceFactor 0 (p v)‖
  let marked (v : Fin r) := ρ * ‖∑ f ∈ torusFirstTreesInputSourceEdges (p v), a f‖
  let weight (s : Finset (Fin r)) := (∏ v ∈ s, marked v) * ∏ j ∈ Finset.univ \ s, ordinary j
  have ha f : ‖a f‖ ≤ 1 := by by_cases hf : f = E <;> simp [a, hf]
  have hweight (v : Fin r) :
      weight {v} = if v ∈ active then ρ else 0 := by
    simp only [weight, Finset.prod_singleton, Finset.sdiff_singleton_eq_erase, marked, ordinary]
    rw [mul_assoc, ← norm_prod, ← norm_mul, mul_comm (∑ f ∈ torusFirstTreesInputSourceEdges (p v), a f)]
    dsimp only [a]
    rw [torusFirstTrees_singleMark_slotFactor]
    simp only [active, Finset.mem_filter, Finset.mem_univ, true_and]
    split <;> simp
  calc
    ρ * (active.card : ℝ) = ∑ v : Fin r, weight {v} := by
      have hfilter : Finset.univ.filter (· ∈ active) = active := by ext; simp
      simp only [hweight, ← Finset.sum_filter, hfilter, Finset.sum_const, nsmul_eq_mul, mul_comm]
    _ ≤ ∑ s ∈ Finset.univ.powerset, weight s := by
      have hinj : Set.InjOn (fun v : Fin r => ({v} : Finset (Fin r))) (↑(Finset.univ : Finset (Fin r))) :=
        fun _ _ _ _ he => Finset.singleton_inj.mp he
      rw [← Finset.sum_image hinj]
      apply Finset.sum_le_sum_of_subset_of_nonneg (by simp)
      intro s _ _
      exact mul_nonneg (Finset.prod_nonneg fun _ _ => mul_nonneg hρ (norm_nonneg _))
        (Finset.prod_nonneg fun _ _ => norm_nonneg _)
    _ = ∏ v : Fin r, (marked v + ordinary v) := by rw [Finset.prod_add]
    _ ≤ _ := by
      apply Finset.prod_le_prod₀ (fun _ _ => add_nonneg (mul_nonneg hρ (norm_nonneg _)) (norm_nonneg _))
      intro v _
      exact (add_comm (marked v) (ordinary v)).le.trans
        (torusFirstTreesInputSourceFactor_zero_add_mark_le (p v) a ha hρ)

/-- A multiplicative coefficient, with its original connected sign,
keeps the same source-radius estimate. -/
theorem torusFirstTrees_activeMarkSlots_weightedMass_le
    {T : RGTorusShape} {J : Finset (RGTorusEdgeOrbit T)} {r : ℕ}
    (p : Fin r → TorusFirstTreesInput T J) (E : RGTorusEdgeOrbit T)
    {ρ : ℝ} (hρ : 0 ≤ ρ) (z : ℂ) :
    let active := Finset.univ.filter fun v => E ∈ torusFirstTreesInputSourceEdges (p v) ∧
      ∀ j ≠ v, (p j).isLeft
    ρ * ‖(active.card : ℂ) * z‖ ≤
      ‖(∏ v, torusFirstTreesInputSourceFactor (fun _ => (ρ : ℂ)) (p v)) * z‖ := by
  intro active
  rw [norm_mul, norm_mul, norm_prod, Complex.norm_natCast, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (torusFirstTrees_activeMarkSlots_card_mul_le p E hρ)
    (norm_nonneg z)

end TiltedIsing.Impl.RG
