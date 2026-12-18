-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.JetKernelOneStepTreeOrder
public import TiltedIsing.Impl.RG.JetKernelOneStepWeightGluing
public import TiltedIsing.Impl.RG.JetKernelOneStepCoordinates
import Mathlib.Tactic

/-!
# Diameter-weight gluing on the actual connected BBF graph

(W2). Parent edges are those already used by the spatial
coordinate bijection. Sorting only reindexes the proof; the product in
the conclusion is indexed by the original non-root children.
-/

public section
open Classical
open scoped BigOperators
namespace TiltedIsing.Impl.RG

/-- A root-first bijection restricts to the original non-root children. -/
@[expose] def jetKernelOneStepNonrootEquiv {r : ℕ}
    (e : Fin (r + 1) ≃ Fin (r + 1)) (root : Fin (r + 1)) (he : e 0 = root) :
    Fin r ≃ {v : Fin (r + 1) // v ≠ root} where
  toFun i := ⟨e i.succ, by
    intro h
    have hh : i.succ = 0 := e.injective (h.trans he.symm)
    have hv := congrArg Fin.val hh
    simp at hv⟩
  invFun v := ⟨(e.symm v.val).val - 1, by
    have hv : e.symm v.val ≠ 0 := by
      intro h
      have hh := congrArg e h
      simp only [e.apply_symm_apply, he] at hh
      exact v.property hh
    have hp := (e.symm v.val).isLt
    have hz : (e.symm v.val).val ≠ 0 := fun h => hv (Fin.ext h)
    omega⟩
  left_inv i := by
    apply Fin.ext
    simp
  right_inv v := by
    apply Subtype.ext
    have hv : (e.symm v.val).val ≠ 0 := by
      intro h
      have hh : e.symm v.val = 0 := Fin.ext h
      have h' := congrArg e hh
      simp only [e.apply_symm_apply, he] at h'
      exact v.property h'
    change e _ = v.val
    rw [← e.apply_symm_apply v.val]
    apply congrArg e
    apply Fin.ext
    simp only [Fin.val_succ]
    omega

/-- `G,hc` is the actual connected graph; `root` is its
selected anchor; `X` are complete child point sets. The two endpoints
`a v,b v` belong to the actual parent and child clusters. The conclusion
uses each child diameter and each actual parent line once. For a BBF
tree the parent edges exhaust the original edge set bijectively by
`renormalizedAnchorParentEdge_bijective`. -/
theorem jetKernelOneStep_weight_connected_tree {E : Type*} [PseudoMetricSpace E]
    {r : ℕ} (G : SimpleGraph (Fin (r + 1))) (hc : G.Connected) (root : Fin (r + 1))
    (X : Fin (r + 1) → Set E)
    (a b : {v : Fin (r + 1) // v ≠ root} → E)
    (ha : ∀ v, a v ∈ X (renormalizedAnchorParent G hc root v))
    (hb : ∀ v, b v ∈ X v.val)
    (κ s : ℝ) (hκ : 0 ≤ κ) (hs : 0 ≤ s) :
    Real.exp (κ * Real.sqrt (s * Metric.diam (⋃ i, X i))) ≤
      (∏ i, Real.exp (κ * Real.sqrt (s * Metric.diam (X i)))) *
      ∏ v, Real.exp (κ * Real.sqrt (s * dist (a v) (b v))) := by
  obtain ⟨e, he, hp⟩ := jetKernelOneStep_tree_order G hc root
  let ev := jetKernelOneStepNonrootEquiv e root he
  let parent : Fin r → Fin (r + 1) := fun i =>
    e.symm (renormalizedAnchorParent G hc root (ev i))
  have hparent (i : Fin r) : (parent i).val ≤ i.val := by
    have h := hp (ev i)
    change (parent i).val < (e.symm (e i.succ)).val at h
    simpa only [e.symm_apply_apply, Fin.val_succ, Nat.lt_add_one_iff] using h
  have hpa (i : Fin r) : a (ev i) ∈ X (e (parent i)) := by
    simpa only [parent, e.apply_symm_apply] using ha (ev i)
  have hpb (i : Fin r) : b (ev i) ∈ X (e i.succ) := hb (ev i)
  have h := jetKernelOneStep_weight_tree_fin r (fun i => X (e i)) parent hparent
    (fun i => a (ev i)) (fun i => b (ev i)) hpa hpb κ s hκ hs
  rw [e.surjective.iUnion_comp X] at h
  rw [Equiv.prod_comp e (fun i => Real.exp (κ * Real.sqrt (s * Metric.diam (X i))))] at h
  rw [Equiv.prod_comp ev (fun v => Real.exp (κ * Real.sqrt (s * dist (a v) (b v))))] at h
  exact h

/-- `d` is the actual complete occurrence family,
`z` its actual lattice configuration, and `u,v` the local slots of the
chosen parent lines. Retained occurrences are the final block of `d`.
The conclusion is precisely (W1)–(W2) for those retained occurrences;
no geometry inequality or output estimate is supplied as a premise. -/
theorem jetKernelOneStep_weight_occurrences
    {r q n : ℕ} (d : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + n))
    (G : SimpleGraph (Fin (r + 1))) (hc : G.Connected) (root : Fin (r + 1))
    (u : (v : {v : Fin (r + 1) // v ≠ root}) →
      Fin (d.words (renormalizedAnchorParent G hc root v)).length)
    (v : (v : {v : Fin (r + 1) // v ≠ root}) → Fin (d.words v.val).length)
    (z : Fin (q + q + n) → ℤ × ℤ)
    (κ s : ℝ) (hκ : 0 ≤ κ) (hs : 0 ≤ s) :
    jetPositionWeight κ s (fun i => z (Fin.natAdd (q + q) i)) ≤
      (∏ i, jetPositionWeight κ s (fun j => z ((d.words i).get j))) *
      ∏ i, Real.exp (κ * Real.sqrt (s * ‖rgIntegerDisplacement
        (z ((d.words (renormalizedAnchorParent G hc root i)).get (u i)) -
          z ((d.words i.val).get (v i)))‖)) := by
  let X := fun i => Set.range (fun j : Fin (d.words i).length =>
    rgIntegerDisplacement (z ((d.words i).get j)))
  have hsub : Set.range (fun j : Fin n => rgIntegerDisplacement (z (Fin.natAdd (q + q) j))) ⊆
      ⋃ i, X i := by
    rintro _ ⟨j, rfl⟩
    let slot := d.wordSlotsEquiv.symm (Fin.natAdd (q + q) j)
    apply Set.mem_iUnion.mpr
    refine ⟨slot.1, slot.2, ?_⟩
    exact congrArg (fun k => rgIntegerDisplacement (z k))
      (d.wordSlotsEquiv.apply_symm_apply (Fin.natAdd (q + q) j))
  have hbound : Bornology.IsBounded (⋃ i, X i) :=
    (Set.finite_iUnion (fun i => Set.finite_range _)).isBounded
  have hd := Metric.diam_mono hsub hbound
  rw [← jetKernelOneStep_diameter_eq_range] at hd
  have hm := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left
    (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hd hs)) hκ)
  apply hm.trans
  have ht := jetKernelOneStep_weight_connected_tree G hc root X
    (fun i => rgIntegerDisplacement
      (z ((d.words (renormalizedAnchorParent G hc root i)).get (u i))))
    (fun i => rgIntegerDisplacement (z ((d.words i.val).get (v i))))
    (fun i => Set.mem_range_self _) (fun i => Set.mem_range_self _) κ s hκ hs
  have hdiff (a b : ℤ × ℤ) :
      rgIntegerDisplacement a - rgIntegerDisplacement b = rgIntegerDisplacement (a - b) := by
    ext <;> simp [rgIntegerDisplacement]
  dsimp only [X] at ht
  simp_rw [← jetKernelOneStep_diameter_eq_range, dist_eq_norm, hdiff] at ht
  exact ht

end TiltedIsing.Impl.RG
