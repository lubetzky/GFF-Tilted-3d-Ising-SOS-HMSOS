-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import Mathlib

import Mathlib.Tactic

/-!
# Route B, (iii): an abstract finite resampling identity

Let `X` be a finite set, `σ : X → Y` the exterior data and `ρ : X → Ξ` the interior data of an
element of `X`, with `(σ, ρ)` injective.  Let the mass of `M` be `U (σ M) * V (ρ M)` with
`V > 0`.  Then the mass of the event `{σ ∈ P, ρ = ξ₀}` equals the mass of `{σ ∈ P}` weighted by
the conditional probability `V ξ₀ / Z (σ M)` of `ξ₀` among the admissible interior data
(`input3_resample_identity`).  Both sides are multiplied by the normalizing constant of the
Boltzmann law on `X`, which cancels.
-/

@[expose] public section

namespace TiltedIsing.Impl.Dimers

open scoped BigOperators Classical

section Resample

variable {X Y Ξ : Type*} [Fintype X] [Fintype Ξ]

/-- The sum over the fibre of `σ` over `y` of a function of `ρ`. -/
theorem input3_fiber_sum (σ : X → Y) (ρ : X → Ξ)
    (hinj : ∀ M M', σ M = σ M' → ρ M = ρ M' → M = M') (y : Y) (G : Ξ → ℝ) :
    ∑ M ∈ Finset.univ.filter (fun M => σ M = y), G (ρ M) =
      ∑ ξ, if (∃ M, σ M = y ∧ ρ M = ξ) then G ξ else 0 := by
  have hinjOn : Set.InjOn ρ ↑(Finset.univ.filter (fun M => σ M = y)) := by
    intro M hM M' hM' h
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hM hM'
    exact hinj M M' (hM.trans hM'.symm) h
  rw [← Finset.sum_image hinjOn]
  have himg : (Finset.univ.filter (fun M => σ M = y)).image ρ =
      Finset.univ.filter (fun ξ => ∃ M, σ M = y ∧ ρ M = ξ) := by
    ext ξ
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
  rw [himg, Finset.sum_filter]

theorem input3_sum_eq_fibers (σ : X → Y) (ρ : X → Ξ)
    (hinj : ∀ M M', σ M = σ M' → ρ M = ρ M' → M = M') (a : Y → ℝ) (b : Ξ → ℝ) :
    ∑ M, a (σ M) * b (ρ M) =
      ∑ y ∈ Finset.univ.image σ, a y * ∑ ξ, if (∃ M, σ M = y ∧ ρ M = ξ) then b ξ else 0 := by
  rw [← Finset.sum_fiberwise_of_maps_to (g := σ) (t := Finset.univ.image σ)
    (fun M _ => Finset.mem_image_of_mem σ (Finset.mem_univ M))]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [← input3_fiber_sum σ ρ hinj y b, Finset.mul_sum]
  refine Finset.sum_congr rfl fun M hM => ?_
  rw [(Finset.mem_filter.1 hM).2]

/-- **Finite resampling identity.** -/
theorem input3_resample_identity (σ : X → Y) (ρ : X → Ξ)
    (hinj : ∀ M M', σ M = σ M' → ρ M = ρ M' → M = M')
    (U : Y → ℝ) (V : Ξ → ℝ) (hV : ∀ ξ, 0 < V ξ) (P : Set Y) (ξ₀ : Ξ) :
    ∑ M, U (σ M) * V (ρ M) * (if σ M ∈ P ∧ ρ M = ξ₀ then 1 else 0) =
      ∑ M, U (σ M) * V (ρ M) *
        (if σ M ∈ P then
          (if (∃ M', σ M' = σ M ∧ ρ M' = ξ₀) then
            V ξ₀ / (∑ ξ, if (∃ M', σ M' = σ M ∧ ρ M' = ξ) then V ξ else 0) else 0)
        else 0) := by
  set Zl : Y → ℝ := fun y => ∑ ξ, if (∃ M', σ M' = y ∧ ρ M' = ξ) then V ξ else 0 with hZl
  have hL : ∀ M, U (σ M) * V (ρ M) * (if σ M ∈ P ∧ ρ M = ξ₀ then 1 else 0) =
      (U (σ M) * (if σ M ∈ P then 1 else 0)) * (V (ρ M) * (if ρ M = ξ₀ then 1 else 0)) := by
    intro M
    by_cases h1 : σ M ∈ P <;> by_cases h2 : ρ M = ξ₀ <;> simp [h1, h2]
  have hR : ∀ M, U (σ M) * V (ρ M) *
      (if σ M ∈ P then (if (∃ M', σ M' = σ M ∧ ρ M' = ξ₀) then V ξ₀ / Zl (σ M) else 0) else 0) =
      (U (σ M) * (if σ M ∈ P then
        (if (∃ M', σ M' = σ M ∧ ρ M' = ξ₀) then V ξ₀ / Zl (σ M) else 0) else 0)) * V (ρ M) := by
    intro M
    ring
  simp only [hL]
  rw [show (∑ M, U (σ M) * V (ρ M) *
        (if σ M ∈ P then
          (if (∃ M', σ M' = σ M ∧ ρ M' = ξ₀) then
            V ξ₀ / (∑ ξ, if (∃ M', σ M' = σ M ∧ ρ M' = ξ) then V ξ else 0) else 0)
        else 0)) = ∑ M, U (σ M) * V (ρ M) *
      (if σ M ∈ P then (if (∃ M', σ M' = σ M ∧ ρ M' = ξ₀) then V ξ₀ / Zl (σ M) else 0) else 0)
    from rfl]
  simp only [hR]
  rw [input3_sum_eq_fibers σ ρ hinj (fun y => U y * if y ∈ P then 1 else 0)
      (fun ξ => V ξ * if ξ = ξ₀ then 1 else 0),
    input3_sum_eq_fibers σ ρ hinj (fun y => U y * if y ∈ P then
        (if (∃ M', σ M' = y ∧ ρ M' = ξ₀) then V ξ₀ / Zl y else 0) else 0) V]
  refine Finset.sum_congr rfl fun y hy => ?_
  obtain ⟨M₀, -, rfl⟩ := Finset.mem_image.1 hy
  have hZ : 0 < Zl (σ M₀) := by
    refine lt_of_lt_of_le (hV (ρ M₀)) ?_
    have hle := Finset.single_le_sum (f := fun ξ => if (∃ M', σ M' = σ M₀ ∧ ρ M' = ξ) then V ξ else 0)
      (fun ξ _ => by split_ifs; exacts [(hV ξ).le, le_rfl]) (Finset.mem_univ (ρ M₀))
    simpa [hZl, show ∃ M', σ M' = σ M₀ ∧ ρ M' = ρ M₀ from ⟨M₀, rfl, rfl⟩] using hle
  have h1 : (∑ ξ, if (∃ M', σ M' = σ M₀ ∧ ρ M' = ξ) then V ξ * (if ξ = ξ₀ then 1 else 0) else 0) =
      if (∃ M', σ M' = σ M₀ ∧ ρ M' = ξ₀) then V ξ₀ else 0 := by
    rw [Finset.sum_eq_single ξ₀]
    · by_cases h : ∃ M', σ M' = σ M₀ ∧ ρ M' = ξ₀ <;> simp [h]
    · intro ξ _ hne
      simp [hne]
    · simp
  rw [h1]
  show _ * (if _ then _ else _) = _ * Zl (σ M₀)
  by_cases hP : σ M₀ ∈ P <;> by_cases hA : ∃ M', σ M' = σ M₀ ∧ ρ M' = ξ₀ <;>
    simp [hP, hA, hZ.ne', mul_assoc]

end Resample

end TiltedIsing.Impl.Dimers

end
