-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.LastModeMovingUltravioletWinding
import Mathlib.Tactic

/-! # The residual winding rate on a lifted BBF forest -/

public section

namespace TiltedIsing.Impl.Transfer

open RG Lozenge
open scoped BigOperators

/-- Orient the selected BBF lines away from a fixed root. The reindexing
preserves the product of line weights regardless of the original line
orientations (the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]). -/
theorem lastMode_movingForest_rootedPorts {m : ℕ}
    (S : Finset (ForestPair (Fin (m + 1)))) (hS : S ∈ wickSpanningTrees (V := Fin (m + 1)))
    (row col : Fin S.toList.length → Fin (m + 1))
    (hends : ∀ i, s(row i, col i) = s((S.toList.get i).1.1, (S.toList.get i).1.2))
    (root : Fin (m + 1)) (black white : Fin S.toList.length → ℂ)
    (P : Fin (m + 1) → Set ℂ)
    (hblack : ∀ i, black i ∈ P (col i)) (hwhite : ∀ i, white i ∈ P (row i)) :
    let G := forestEdgeSetGraph (fun e : ForestPair (Fin (m + 1)) => e.1.1) (fun e => e.1.2) S
    let ht : G.IsTree := wickSpanningTrees_isTree hS
    ∃ child parent : {v : Fin (m + 1) // v ≠ root} → ℂ,
      (∀ v, child v ∈ P v.val) ∧ (∀ v, parent v ∈ P (renormalizedAnchorParent G ht.connected root v)) ∧
      ∀ a : ℝ, (∏ v, Real.exp (2 * a * Real.sqrt ‖child v - parent v‖)) =
        ∏ i, Real.exp (2 * a * Real.sqrt ‖black i - white i‖) := by
  classical
  intro G ht
  let f (i : Fin S.toList.length) := s(row i, col i)
  have hf (i : Fin S.toList.length) : f i ∈ G.edgeSet := by
    change f i ∈ (forestEdgeSetGraph (fun e : ForestPair (Fin (m + 1)) => e.1.1)
      (fun e => e.1.2) S).edgeSet
    rw [← SimpleGraph.mem_edgeFinset, forestEdgeSetGraph_edgeFinset, show f i = _ from hends i]
    exact Finset.mem_image.mpr ⟨_, Finset.mem_toList.mp (List.get_mem _ _), rfl⟩
  let edge (i : Fin S.toList.length) : G.edgeSet := ⟨f i, hf i⟩
  have he : Function.Bijective edge := by
    constructor
    · intro i j hij
      have h := congrArg Subtype.val hij
      change f i = f j at h
      dsimp only [f] at h
      rw [hends i, hends j] at h
      exact (Finset.nodup_toList S).get_inj_iff.mp (forestPair_endpoints_injective h)
    · intro e
      have he' : e.val ∈ G.edgeFinset := SimpleGraph.mem_edgeFinset.mpr e.property
      rw [forestEdgeSetGraph_edgeFinset] at he'
      obtain ⟨j, hj, eq⟩ := Finset.mem_image.mp he'
      obtain ⟨i, hi⟩ := List.mem_iff_get.mp (Finset.mem_toList.mpr hj)
      exact ⟨i, Subtype.ext ((hends i).trans (by rw [hi, eq]))⟩
  let E := (Equiv.ofBijective _ (renormalizedAnchorParentEdge_bijective G ht root)).trans
    (Equiv.ofBijective _ he).symm
  let p := renormalizedAnchorParent G ht.connected root
  have hE (v : {v : Fin (m + 1) // v ≠ root}) :
      s(row (E v), col (E v)) = s(v.val, p v) := by
    exact congrArg Subtype.val ((Equiv.ofBijective _ he).apply_symm_apply
      (renormalizedAnchorParentEdge G ht.connected root v))
  let child (v : {v : Fin (m + 1) // v ≠ root}) :=
    if row (E v) = v.val then white (E v) else black (E v)
  let parent (v : {v : Fin (m + 1) // v ≠ root}) :=
    if row (E v) = v.val then black (E v) else white (E v)
  have hgeom (v : {v : Fin (m + 1) // v ≠ root}) :
      child v ∈ P v.val ∧ parent v ∈ P (p v) ∧
        ‖child v - parent v‖ = ‖black (E v) - white (E v)‖ := by
    have hp : v.val ≠ p v := by
      intro h
      have hd := renormalizedAnchorParent_decreases G ht.connected root v
      change G.dist (p v) root < G.dist v.val root at hd
      rw [h] at hd
      exact (lt_irrefl _ hd)
    rcases Sym2.eq_iff.mp (hE v) with ⟨hr, hc⟩ | ⟨hr, hc⟩
    · simp only [child, parent, hr, ite_true]
      refine ⟨?_, ?_, norm_sub_rev _ _⟩
      · rw [← hr]
        exact hwhite (E v)
      · rw [← hc]
        exact hblack (E v)
    · simp only [child, parent, hr, ite_eq_right hp.symm]
      refine ⟨?_, ?_, trivial⟩
      · rw [← hc]
        exact hblack (E v)
      · rw [← hr]
        exact hwhite (E v)
  refine ⟨child, parent, fun v => (hgeom v).1, fun v => (hgeom v).2.1, ?_⟩
  intro a
  simp only [fun v => (hgeom v).2.2]
  exact E.prod_comp (fun i => Real.exp (2 * a * Real.sqrt ‖black i - white i‖))

/-- The forest's actual selected lines pay for the nonprincipal
residual image. The two endpoint maps are precisely the ones from
the contraction history. The geometric input is a bound on hops
between ports of the same lifted input, counted twice per input
(the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]; the proof of Proposition 5.37 [`prop:last-mode-source-formula`]). -/
theorem lastMode_movingForest_modePeriodRate_le
    {Ξ : Type} [TopologicalSpace Ξ] (A : RGAdmissible Ξ)
    {T : RGTorusShape} (hT : T ∈ A.tori)
    {m : ℕ} {n : Fin (m + 1) → ℕ}
    (S : Finset (ForestPair (Fin (m + 1)))) (hS : S ∈ wickSpanningTrees (V := Fin (m + 1)))
    (rows columns : Fin S.toList.length → Σ v, Fin (n v))
    (hends : ∀ i, s((rows i).1, (columns i).1) = s((S.toList.get i).1.1, (S.toList.get i).1.2))
    (root : Fin (m + 1))
    (black white : (v : Fin (m + 1)) → Fin (n v) → HexCoord)
    (Z : Fin (m + 1) → rgPeriodLattice T.basis)
    (x₀ : ℂ) (budget : Fin (m + 1) → ℝ) (hbudget : ∀ v, 0 ≤ budget v)
    (markRow markCol : Σ v, Fin (n v)) (a : ℝ) (ha : 0 ≤ a)
    (γ : torusFirstStepModePeriodLattice T) (hγ : γ ≠ 0) :
    let B (i : Σ v, Fin (n v)) :=
      jetShellSite (black i.1 i.2 - torusFirstStepModeCoordinates (Z i.1).val)
    let W (i : Σ v, Fin (n v)) :=
      jetShellSite (white i.1 i.2 - torusFirstStepModeCoordinates (Z i.1).val)
    let P (v : Fin (m + 1)) :=
      {z | ∃ j, z = B ⟨v, j⟩ ∨ z = W ⟨v, j⟩}
    x₀ ∈ P root →
    (∀ v x y, x ∈ P v → y ∈ P v → Real.sqrt ‖x - y‖ ≤ budget v) →
    Real.exp (a * Real.sqrt ((T.scale : ℝ) / (6 * A.shapeConstant))) ≤
      Real.exp (a * Real.sqrt ‖B markCol - W markRow + jetShellSite γ.val‖) *
        (∏ v, Real.exp (2 * a * budget v)) *
          ∏ i, Real.exp (2 * a * Real.sqrt ‖B (columns i) - W (rows i)‖) := by
  classical
  intro B W P hx₀ hhop
  let G := forestEdgeSetGraph (fun e : ForestPair (Fin (m + 1)) => e.1.1) (fun e => e.1.2) S
  have ht : G.IsTree := wickSpanningTrees_isTree hS
  obtain ⟨child, parent, hchild, hparent, hprod⟩ :=
    lastMode_movingForest_rootedPorts S hS (fun i => (rows i).1) (fun i => (columns i).1)
      hends root (fun i => B (columns i)) (fun i => W (rows i)) P
      (fun i => ⟨(columns i).2, Or.inl rfl⟩) (fun i => ⟨(rows i).2, Or.inr rfl⟩)
  have h := lastMode_liftedPort_modePeriodRate_le A hT G ht.connected root P x₀ hx₀ child parent
    hchild hparent budget hbudget hhop markCol.1 markRow.1 (B markCol) (W markRow)
    ⟨markCol.2, Or.inl rfl⟩ ⟨markRow.2, Or.inr rfl⟩ γ hγ a ha
  rw [hprod] at h
  exact h

end TiltedIsing.Impl.Transfer
