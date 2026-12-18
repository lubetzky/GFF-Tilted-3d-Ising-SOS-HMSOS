-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferencePlanarHistoryTestWeight
import Mathlib.Tactic

/-! # Scaled quotient Steiner weights for incoming torus histories -/

public section

open MeasureTheory
open scoped BigOperators ENNReal

namespace TiltedIsing.Impl.RG

/-- The signed output test is controlled using incoming weights on the
same scaled quotient. The selected line may be charged at its real lift. -/
theorem referencePlanar_scaledWrappedTest_le_tree_of_torusInputs
    {r : ℕ} {J : Fin (r+1) → Type*} [∀ i, Fintype (J i)]
    {O : Type*} [Fintype O] [Nonempty O]
    (L s κ : ℝ) [Fact (0 < L)] [Fact (0 < s * L)] (hκ : 0 ≤ κ)
    (root : Fin (r+1)) (rank : Fin (r+1) → ℕ)
    (hr : ∀ i, i ≠ root → rank root < rank i)
    (p : {i : Fin (r+1) // i ≠ root} → Fin (r+1)) (hp : ∀ i, rank (p i) < rank i.val)
    (v : ∀ i, J i → ℝ × ℝ) (z : Fin (r+1) → ℝ × ℝ) (out : O → Σ i, J i)
    (a : ∀ i : {i : Fin (r+1) // i ≠ root}, J (p i))
    (b : ∀ i : {i : Fin (r+1) // i ≠ root}, J i.val)
    (fwd : {i : Fin (r+1) // i ≠ root} → Bool)
    (j : O) (F : (O → ℝ × ℝ) → ℂ) (K : ℝ) (hK : 0 ≤ K)
    (hF : ∀ x, ‖F x‖ₑ ≤ ENNReal.ofReal K * referenceUV_torusSteinerWeight (s*L) κ (fun i => s • x i)) :
    let x (i : Fin (r+1)) (k : J i) := v i k + z i
    let D i := if fwd i then x i.val (b i) - x (p i) (a i) else x (p i) (a i) - x i.val (b i)
    let W (i : Fin (r+1)) := referenceUV_steinerWeight κ (Finset.univ.image fun k => referenceUV_toSquareTorus (s*L) (s • v i k))
    let y := fun i => x (out i).1 (out i).2
    ‖F (referenceUV_wrapReanchor L j y)‖ ≤
      (K * ∏ i, W i) * ∏ i, referenceUV_steinerEdgeWeight κ (s • D i) (0 : ℝ × ℝ) := by
  classical
  intro x D W y
  let X (i : Fin (r+1)) := Finset.univ.image fun k =>
    referenceUV_toSquareTorus (s*L) (s • x i k)
  let A (i : {i : Fin (r+1) // i ≠ root}) := referenceUV_toSquareTorus (s*L) (s • x (p i) (a i))
  let B (i : {i : Fin (r+1) // i ≠ root}) := referenceUV_toSquareTorus (s*L) (s • x i.val (b i))
  let O' := Finset.univ.image fun j => referenceUV_toSquareTorus (s*L) (s • y j)
  have hsub : O' ⊆ Finset.univ.biUnion X := by
    intro y hy
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hy
    exact Finset.mem_biUnion.mpr ⟨(out j).1, Finset.mem_univ _, Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩
  have hNonempty : (Finset.univ.biUnion X).Nonempty := (Finset.univ_nonempty.image _).mono hsub
  have hX (i : Fin (r+1)) : referenceUV_steinerWeight κ (X i) = W i := by
    let z₀ := referenceUV_toSquareTorus (s*L) (s • z i)
    let e := Equiv.addRight z₀
    have he : Isometry e := Isometry.of_dist_eq (by intro u w; exact dist_add_right u w z₀)
    have hset : X i =
        (Finset.univ.image (fun k => referenceUV_toSquareTorus (s*L) (s • v i k))).map e.toEmbedding := by
      rw [Finset.map_eq_image, Finset.image_image]
      apply congrArg (Finset.univ.image (α := J i))
      funext k
      change referenceUV_toSquareTorus (s*L) (s • (v i k + z i)) =
        referenceUV_toSquareTorus (s*L) (s • v i k) + z₀
      rw [smul_add]
      rfl
    rw [hset, referenceUV_steinerWeight_map e he]
  have hline (i : {i : Fin (r+1) // i ≠ root}) :
      referenceUV_steinerEdgeWeight κ (A i) (B i) ≤
        referenceUV_steinerEdgeWeight κ (s • D i) 0 := by
    have hdist : dist (A i) (B i) ≤ dist (s • D i) 0 := by
      have hnorm (x y : ℝ × ℝ) :
          dist (referenceUV_toSquareTorus (s*L) x) (referenceUV_toSquareTorus (s*L) y) ≤ dist x y := by
        rw [dist_eq_norm, dist_eq_norm, ← referencePlanar_toSquareTorus_sub]
        exact max_le_max QuotientAddGroup.norm_mk_le_norm QuotientAddGroup.norm_mk_le_norm
      refine (hnorm _ _).trans_eq ?_
      rw [dist_zero_right]
      dsimp only [D]
      split_ifs
      · rw [smul_sub, ← dist_eq_norm, dist_comm]
      · rw [smul_sub, ← dist_eq_norm]
    unfold referenceUV_steinerEdgeWeight
    exact mul_le_mul
      (pow_le_pow_left₀ (by positivity) (add_le_add (le_refl 1) hdist) 2)
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hdist) (by positivity)))
      (Real.exp_nonneg _) (by positivity)
  let Wline (i : {i : Fin (r+1) // i ≠ root}) :=
    referenceUV_steinerEdgeWeight κ (s • D i) 0
  have hw (i : Fin (r+1)) : 0 ≤ W i := by unfold W referenceUV_steinerWeight; positivity
  have hR : 0 ≤ (K * ∏ i, W i) * ∏ i, Wline i := by
    apply mul_nonneg (mul_nonneg hK (Finset.prod_nonneg fun i _ => hw i))
    exact Finset.prod_nonneg fun _ _ => by unfold Wline referenceUV_steinerEdgeWeight; positivity
  have htree : referenceUV_steinerWeight κ O' ≤ (∏ i, W i) * ∏ i, Wline i := by
    refine (referenceUV_steinerWeight_mono κ hκ hNonempty hsub).trans ?_
    refine (referenceUV_steinerWeight_tree_of_rank κ hκ root rank hr p hp X A B
      (fun _ => Finset.mem_image_of_mem _ (Finset.mem_univ _))
      (fun _ => Finset.mem_image_of_mem _ (Finset.mem_univ _))).trans ?_
    simp_rw [hX]
    exact mul_le_mul_of_nonneg_left
      (Finset.prod_le_prod₀ (fun _ _ => by unfold referenceUV_steinerEdgeWeight; positivity)
        (fun i _ => hline i))
      (Finset.prod_nonneg fun i _ => hw i)
  have h := hF (referenceUV_wrapReanchor L j y)
  rw [referencePlanar_scaledTorusSteinerWeight_wrap] at h
  apply (ENNReal.ofReal_le_ofReal_iff hR).mp
  rw [mul_assoc, ENNReal.ofReal_mul hK, ofReal_norm]
  exact h.trans (mul_le_mul' le_rfl (ENNReal.ofReal_le_ofReal htree))

end TiltedIsing.Impl.RG
