-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.DiracParityGraphSums
import Mathlib.Tactic

/-! # Spatial first moments of connected graph amplitudes

Infrastructure for the Fourier jets. Connectivity
controls a vertex position by finitely many edge increments, and each
edge's first moment can be charged to an independent summable factor.
-/

public section
open Classical
open scoped BigOperators
namespace TiltedIsing.Impl.RG

/-- Every anchored vertex position is bounded by a graph-dependent
multiple of the sum of the actual edge-increment lengths. -/
theorem DiracConnectedIncidence.position_le_increments {V : Type*} {edges : ℕ}
    (G : DiracConnectedIncidence V edges) (v : V) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : DiracAnchoredPositions G,
      ‖x.val v‖ ≤ C * ∑ i, ‖G.increments x i‖ := by
  have hrel : ∀ u v, Relation.EqvGen
      (fun u w => ∃ i, G.source i = u ∧ G.target i = w) u v →
      ∃ C : ℝ, 0 ≤ C ∧ ∀ x : DiracAnchoredPositions G,
        ‖x.val u - x.val v‖ ≤ C * ∑ i, ‖G.increments x i‖ := by
    intro u v huv
    induction huv with
    | rel u v h =>
      obtain ⟨i, rfl, rfl⟩ := h
      refine ⟨1, by norm_num, ?_⟩
      intro x
      simp only [one_mul]
      exact Finset.single_le_sum (f := fun j => ‖G.increments x j‖)
        (fun _ _ => norm_nonneg _) (Finset.mem_univ i)
    | refl u => exact ⟨0, le_rfl, fun (x : DiracAnchoredPositions G) => by simp⟩
    | symm u v _ ih =>
      obtain ⟨C, hC, hb⟩ := ih
      exact ⟨C, hC, fun x => by rw [norm_sub_rev]; exact hb x⟩
    | trans u v w _ _ ih₁ ih₂ =>
      obtain ⟨C₁, hC₁, hb₁⟩ := ih₁
      obtain ⟨C₂, hC₂, hb₂⟩ := ih₂
      refine ⟨C₁ + C₂, add_nonneg hC₁ hC₂, fun x => ?_⟩
      calc
        _ ≤ ‖x.val u - x.val v‖ + ‖x.val v - x.val w‖ := by simpa only [dist_eq_norm] using dist_triangle (x.val u) (x.val v) (x.val w)
        _ ≤ C₁ * (∑ i, ‖G.increments x i‖) + C₂ * (∑ i, ‖G.increments x i‖) := add_le_add (hb₁ x) (hb₂ x)
        _ = _ := by ring
  obtain ⟨C, hC, hb⟩ := hrel G.root v (G.connected v)
  refine ⟨C, hC, fun x => ?_⟩
  have h := hb x
  simpa only [x.property, zero_sub, norm_neg] using h

/-- A single marked position has a summable first moment whenever every
edge propagator has a summable first moment. -/
theorem diracConnectedGraph_firstMoment_summable {V : Type*} {edges : ℕ}
    (G : DiracConnectedIncidence V edges) (v : V) (g : Fin edges → ℤ × ℤ → ℂ)
    (hg : ∀ i, Summable (fun z => (1 + ‖z‖) * ‖g i z‖)) :
    Summable (fun x : DiracAnchoredPositions G => ‖x.val v‖ * ‖∏ i, g i (G.increments x i)‖) := by
  let f := fun (i : Fin edges) (z : ℤ × ℤ) => (1 + ‖z‖) * ‖g i z‖
  have hf := dirac_independent_edge_product_summable edges f hg
    (fun i z => mul_nonneg (by positivity) (norm_nonneg _))
  have hprod := hf.comp_injective G.increments_injective
  obtain ⟨C, hC, hb⟩ := G.position_le_increments v
  apply (hprod.mul_left (C * edges)).of_nonneg_of_le
    (fun x => mul_nonneg (norm_nonneg _) (norm_nonneg _))
  intro x
  rw [norm_prod]
  have hterm (i : Fin edges) : ‖G.increments x i‖ * (∏ j, ‖g j (G.increments x j)‖) ≤
      ∏ j, f j (G.increments x j) := by
    have hle (j : Fin edges) : ‖g j (G.increments x j)‖ ≤ f j (G.increments x j) := by
      dsimp [f]
      exact le_mul_of_one_le_left (norm_nonneg _) (by linarith [norm_nonneg (G.increments x j)])
    calc
      _ ≤ (1 + ‖G.increments x i‖) * ∏ j, ‖g j (G.increments x j)‖ := by gcongr; linarith
      _ = ((1 + ‖G.increments x i‖) * ‖g i (G.increments x i)‖) *
          ∏ j ∈ Finset.univ.erase i, ‖g j (G.increments x j)‖ := by
        rw [← Finset.mul_prod_erase Finset.univ (fun j => ‖g j (G.increments x j)‖) (Finset.mem_univ i)]
        ring
      _ ≤ f i (G.increments x i) * ∏ j ∈ Finset.univ.erase i, f j (G.increments x j) := by
        apply mul_le_mul_of_nonneg_left
          (Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) (fun j _ => hle j))
          (mul_nonneg (by positivity) (norm_nonneg _))
      _ = _ := Finset.mul_prod_erase Finset.univ (fun j => f j (G.increments x j)) (Finset.mem_univ i)
  calc
    _ ≤ (C * ∑ i, ‖G.increments x i‖) * ∏ j, ‖g j (G.increments x j)‖ := by gcongr; exact hb x
    _ = C * ∑ i, ‖G.increments x i‖ * (∏ j, ‖g j (G.increments x j)‖) := by
      rw [mul_assoc, Finset.sum_mul]
    _ ≤ C * ∑ _i : Fin edges, ∏ j, f j (G.increments x j) :=
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun i _ => hterm i)) hC
    _ = _ := by simp only [Finset.sum_const, nsmul_eq_mul, Fintype.card_fin, Finset.card_univ, Function.comp_apply]; ring

end TiltedIsing.Impl.RG
