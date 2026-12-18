-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferenceUVSteinerTreeRank
import Mathlib.Tactic

/-! # Scaled Steiner weights on the planar chart of a placed history -/

public section

open scoped BigOperators

namespace TiltedIsing.Impl.RG

/-- The scaled output weight of a placed planar contraction is paid by
the weights of its incoming blocks and one factor per oriented tree edge.
The incoming block weights depend only on the original relative positions. -/
theorem referencePlanar_placedSteinerWeight_le_tree
    {r : ℕ} {J : Fin (r+1) → Type*} [∀ i, Fintype (J i)]
    {O : Type*} [Fintype O] [Nonempty O]
    (κ s : ℝ) (hκ : 0 ≤ κ)
    (root : Fin (r+1)) (rank : Fin (r+1) → ℕ)
    (hr : ∀ i, i ≠ root → rank root < rank i)
    (p : {i : Fin (r+1) // i ≠ root} → Fin (r+1)) (hp : ∀ i, rank (p i) < rank i.val)
    (v : ∀ i, J i → ℝ × ℝ) (z : Fin (r+1) → ℝ × ℝ) (out : O → Σ i, J i)
    (a : ∀ i : {i : Fin (r+1) // i ≠ root}, J (p i))
    (b : ∀ i : {i : Fin (r+1) // i ≠ root}, J i.val)
    (fwd : {i : Fin (r+1) // i ≠ root} → Bool) :
    let x (i : Fin (r+1)) (k : J i) := v i k + z i
    let D i := if fwd i then x i.val (b i) - x (p i) (a i) else x (p i) (a i) - x i.val (b i)
    let W (i : Fin (r+1)) := referenceUV_steinerWeight κ (Finset.univ.image fun k => s • v i k)
    referenceUV_steinerWeight κ (Finset.univ.image fun j => s • x (out j).1 (out j).2) ≤
      (∏ i, W i) * ∏ i, referenceUV_steinerEdgeWeight κ (s • D i) (0 : ℝ × ℝ) := by
  classical
  intro x D W
  let X (i : Fin (r+1)) := Finset.univ.image fun k => s • x i k
  let A (i : {i : Fin (r+1) // i ≠ root}) := s • x (p i) (a i)
  let B (i : {i : Fin (r+1) // i ≠ root}) := s • x i.val (b i)
  let O' := Finset.univ.image fun j => s • x (out j).1 (out j).2
  have hsub : O' ⊆ Finset.univ.biUnion X := by
    intro y hy
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hy
    exact Finset.mem_biUnion.mpr ⟨(out j).1, Finset.mem_univ _, Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩
  have hNonempty : (Finset.univ.biUnion X).Nonempty := (Finset.univ_nonempty.image _).mono hsub
  refine (referenceUV_steinerWeight_mono κ hκ hNonempty hsub).trans ?_
  refine (referenceUV_steinerWeight_tree_of_rank κ hκ root rank hr p hp X A B
    (fun _ => Finset.mem_image_of_mem _ (Finset.mem_univ _))
    (fun _ => Finset.mem_image_of_mem _ (Finset.mem_univ _))).trans_eq ?_
  have hW (i : Fin (r+1)) : referenceUV_steinerWeight κ (X i) = W i := by
    let e := Equiv.addRight (s • z i)
    have he : Isometry e := Isometry.of_dist_eq (by intro u w; exact dist_add_right u w (s • z i))
    have hX : X i = (Finset.univ.image (fun k => s • v i k)).map e.toEmbedding := by
      rw [Finset.map_eq_image, Finset.image_image]
      change (Finset.univ.image fun k : J i => s • (v i k + z i)) =
        Finset.univ.image (fun k : J i => s • v i k + s • z i)
      exact congrArg (fun F => Finset.univ.image F) (funext fun k => smul_add s (v i k) (z i))
    rw [hX, referenceUV_steinerWeight_map e he]
  have hD (i : {i : Fin (r+1) // i ≠ root}) :
      referenceUV_steinerEdgeWeight κ (A i) (B i) = referenceUV_steinerEdgeWeight κ (s • D i) 0 := by
    have hd : dist (A i) (B i) = dist (s • D i) 0 := by
      rw [dist_zero_right]
      dsimp only [D]
      split_ifs
      · rw [smul_sub, ← dist_eq_norm]
        exact dist_comm _ _
      · rw [smul_sub, ← dist_eq_norm]
    simp only [referenceUV_steinerEdgeWeight, hd]
  simp only [hW, hD]

end TiltedIsing.Impl.RG
