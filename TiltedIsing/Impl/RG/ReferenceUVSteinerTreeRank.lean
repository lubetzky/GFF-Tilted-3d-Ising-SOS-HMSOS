-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferenceUVSteinerWeight
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Tactic

/-! # Steiner gluing in the vertex order of a Wick tree -/

public section

open scoped BigOperators

namespace TiltedIsing.Impl.RG

/-- Orienting the tree toward a root turns the cluster-weight inequality
into one factor per vertex and one per Wick line. -/
theorem referenceUV_steinerWeight_tree_of_rank {G : Type*}
    [PseudoMetricSpace G] [DecidableEq G] (κ : ℝ) (hκ : 0 ≤ κ) {n : ℕ}
    (root : Fin (n+1)) (rank : Fin (n+1) → ℕ)
    (hr : ∀ i, i ≠ root → rank root < rank i)
    (p : {i : Fin (n+1) // i ≠ root} → Fin (n+1)) (hp : ∀ i, rank (p i) < rank i.val)
    (X : Fin (n+1) → Finset G)
    (a b : {i : Fin (n+1) // i ≠ root} → G)
    (ha : ∀ i, a i ∈ X (p i)) (hb : ∀ i, b i ∈ X i.val) :
    referenceUV_steinerWeight κ (Finset.univ.biUnion X) ≤
      (∏ i, referenceUV_steinerWeight κ (X i)) *
        ∏ i, referenceUV_steinerEdgeWeight κ (a i) (b i) := by
  classical
  let I := {i : Fin (n+1) // i ≠ root}
  let σ := Tuple.sort rank
  have hσ : Monotone (rank ∘ σ) := Tuple.monotone_sort rank
  have hidx (i j : Fin (n+1)) (h : rank i < rank j) : σ.symm i < σ.symm j := by
    by_contra! hh
    have h' := hσ hh
    simp only [Function.comp_apply, Equiv.apply_symm_apply] at h'
    exact (not_le_of_gt h) h'
  have hroot : σ.symm root = 0 := by
    by_contra hh
    have hi : σ 0 ≠ root := by
      intro h
      apply hh
      rw [← h, σ.symm_apply_apply]
    have h := hidx root (σ 0) (hr _ hi)
    rw [σ.symm_apply_apply] at h
    exact (Fin.not_lt_zero _) h
  let f (i : Fin n) : I := ⟨σ i.succ, by
    intro h
    have he := congrArg σ.symm h
    rw [σ.symm_apply_apply, hroot] at he
    exact Fin.succ_ne_zero i he⟩
  let e : Fin n ≃ I := Equiv.ofBijective f ⟨by
    intro i j h
    exact Fin.succ_injective _ (σ.injective (congrArg Subtype.val h)), by
    intro v
    have h0 : σ.symm v.val ≠ 0 := by
      rw [← hroot]
      exact fun h => v.property (σ.symm.injective h)
    refine ⟨(σ.symm v.val).pred h0, Subtype.ext ?_⟩
    change σ ((σ.symm v.val).pred h0).succ = v.val
    rw [Fin.succ_pred, σ.apply_symm_apply]⟩
  let p' (i : Fin n) : Fin (n+1) := σ.symm (p (e i))
  have hpa (i : Fin n) : (p' i).val ≤ i.val := by
    have h := hidx (p (e i)) (e i).val (hp (e i))
    change p' i < σ.symm (σ i.succ) at h
    rw [σ.symm_apply_apply] at h
    exact Nat.le_of_lt_succ h
  have he : Finset.univ.biUnion (X ∘ σ) = Finset.univ.biUnion X := by
    ext x
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Function.comp_apply]
    exact ⟨fun ⟨i,hi⟩ => ⟨σ i,hi⟩, fun ⟨i,hi⟩ => ⟨σ.symm i, by simpa using hi⟩⟩
  have h := referenceUV_steinerWeight_tree κ hκ (X ∘ σ) p' hpa (a ∘ e) (b ∘ e)
    (fun i => by simpa [p'] using ha (e i)) (fun i => hb (e i))
  rw [he] at h
  exact h.trans_eq (congrArg₂ (· * ·)
    (Equiv.prod_comp σ (fun i => referenceUV_steinerWeight κ (X i)))
    (Equiv.prod_comp e (fun i => referenceUV_steinerEdgeWeight κ (a i) (b i))))

end TiltedIsing.Impl.RG
