-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Ising.IsingContourKernelMatchingPathWeight
public import TiltedIsing.Impl.Ising.ContourKernelDeletion

import Mathlib.Tactic

/-! # A path witness for the removed-component event

This records the graph-theoretic part of the switching argument in the proof of Proposition 6.25 [`prop:ising-contour-kernel`]. A separate
probability estimate must still sum the simple colored paths using collection deletion.
-/

@[expose] public section
noncomputable section

namespace TiltedIsing.Impl.Ising.ContourGas

variable {G : ContourGasCarrier}
attribute [local instance] Classical.propDecidable

/-- Every vertex on a walk in the sampled union graph belongs to the sampled union. -/
theorem gasUnionWalk_support_subset {U : Finset G.Carrier} {α γ : G.Carrier}
    (w : (gasUnionGraph (G := G) U).Walk α γ) (hγ : γ ∈ U) :
    ∀ x ∈ w.support, x ∈ U := by
  induction w with
  | nil =>
      intro x hx
      rw [SimpleGraph.Walk.mem_support_nil_iff] at hx
      subst x
      exact hγ
  | @cons u v w hadj tail ih =>
      intro x hx
      rw [SimpleGraph.Walk.support_cons] at hx
      rcases List.mem_cons.mp hx with rfl | htail
      · exact hadj.2.1
      · exact ih hγ x htail

/-- A removed-component witness has a simple graph path from a window type to a removed type.
The support inclusion keeps every intermediate type inside one of the two sampled gases
(the proof of Proposition 6.25 [`prop:ising-contour-kernel`]). -/
theorem removedComponentEvent_exists_isPath {L M A : Set G.Carrier}
    (p : GasAllowedPair (G := G) L M)
    (he : removedComponentEvent (G := G) L M A p) :
    ∃ α γ, ∃ w : (gasUnionGraph (G := G)
      (p.1.val.val ∪ p.2.val.val)).Walk α γ,
      α ∈ A ∧ γ ∈ p.1.val.val ∪ p.2.val.val ∧ γ ∈ L \ M ∧
        w.IsPath ∧ ∀ x ∈ w.support, x ∈ p.1.val.val ∪ p.2.val.val := by
  obtain ⟨γ, hγU, hγrem, α, hα, hreach⟩ := he
  obtain ⟨w, hw⟩ := hreach.exists_isPath
  exact ⟨α, γ, w, hα, hγU, hγrem, hw,
    gasUnionWalk_support_subset w hγU⟩

end TiltedIsing.Impl.Ising.ContourGas

end
