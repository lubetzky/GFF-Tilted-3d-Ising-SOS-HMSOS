-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CoefficientRgReferenceWickMomentumRouting
import Mathlib.Tactic

/-! # Fourier phase after routing the center sums of a Wick graph -/

public section

open Classical
open scoped BigOperators

namespace TiltedIsing.Impl.RG

private theorem reference_incidence_pairing {V X Y Z : Type*} [Fintype V]
    [AddCommGroup X] [AddCommGroup Y] [AddCommGroup Z] {q : ℕ}
    (G : DiracConnectedIncidence V q) (B : X →+ Y →+ Z) (k : Fin q → X) (x : V → Y) :
    (∑ u, B (G.momentumDivergence k u) (x u)) =
      ∑ e, B (k e) (x (G.source e) - x (G.target e)) := by
  unfold DiracConnectedIncidence.momentumDivergence
  simp only [map_sum, map_sub, AddMonoidHom.finsetSum_apply, AddMonoidHom.sub_apply,
    Finset.sum_sub_distrib]
  rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)
    (f := fun u e => B (if G.source e = u then k e else 0) (x u)),
    Finset.sum_comm (s := Finset.univ) (t := Finset.univ)
      (f := fun u e => B (if G.target e = u then k e else 0) (x u))]
  simp [apply_ite, ite_apply, sub_eq_add_neg]

/-- Fourier duality for the actual orientation of every line. External
center characters and the loop characters collapse to the opposite
tree phase at the uniquely routed tree momentum. The position split
keeps the original pinned vertex (the proof of Lemma 5.19 [`lem:all-order-reference-sampling`]). -/
theorem DiracConnectedIncidence.routedPhase_eq
    {V X Y Z : Type*} [Fintype V] [AddCommGroup X] [AddCommGroup Y] [AddCommGroup Z] {q : ℕ}
    (G : DiracConnectedIncidence V q) (B : X →+ Y →+ Z)
    (a : V → X) (k : {e : Fin q // e ∉ Set.range G.parentLine} → X)
    (x : {x : V → Y // x G.root = 0}) :
    (∑ u, B (a u) (x.val u)) +
      (∑ e : {e : Fin q // e ∉ Set.range G.parentLine},
        B (k e) (x.val (G.source e.val) - x.val (G.target e.val))) =
      -(∑ v, B (G.routeMomenta a k (G.parentLine v)) (G.orientedAnchorEquiv.symm x v)) := by
  have hzero : ∑ u, B (a u + G.momentumDivergence (G.routeMomenta a k) u) (x.val u) = 0 := by
    apply Finset.sum_eq_zero
    intro u _
    by_cases hu : u = G.root
    · simp [hu, x.property]
    · rw [G.routeMomenta_conserves a k u hu]
      simp
  simp only [map_add, AddMonoidHom.add_apply, Finset.sum_add_distrib,
    reference_incidence_pairing] at hzero
  rw [← G.treeLoopEquiv.sum_comp, Fintype.sum_sum_type] at hzero
  simp only [G.treeLoopEquiv_inl, G.treeLoopEquiv_inr, G.routeMomenta_loop,
    ← G.orientedAnchorEquiv_symm_apply] at hzero
  exact eq_neg_of_add_eq_zero_left (by simpa only [add_assoc, add_left_comm, add_comm] using hzero)

end TiltedIsing.Impl.RG
