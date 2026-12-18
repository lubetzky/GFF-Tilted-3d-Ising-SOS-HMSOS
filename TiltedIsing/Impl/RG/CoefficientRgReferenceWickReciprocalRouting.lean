-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CoefficientRgReferenceWickSchwartzRouting
import Mathlib.Tactic

/-! # Removing reciprocal shifts at supported original Wick vertices -/

public section

open Classical
open scoped BigOperators

namespace TiltedIsing.Impl.RG

private theorem referenceLatticePoint_norm_coordinate_lt_one
    {z : Fin 2 → ℤ} (h : ∀ i, |referenceLatticePoint z i| < 1) : z = 0 := by
  funext i
  by_contra hi
  have h' : (1 : ℝ) ≤ |(z i : ℝ)| := by exact_mod_cast Int.one_le_abs hi
  exact (not_lt_of_ge h') (h i)

/-- A system of reciprocal translates consistent with the low support
at the original vertices has no shifted tree momentum. Here momenta
are in cycles per lattice unit. The bound is on the sum at one vertex,
so it uses the original valence and stays independent of graph order.
Loop momenta are held fixed (the proof of Lemma 5.19 [`lem:all-order-reference-sampling`]). -/
theorem DiracConnectedIncidence.routeMomenta_eq_of_reciprocalShifts_of_vertexBound
    {V : Type*} [Fintype V] {q : ℕ} (G : DiracConnectedIncidence V q)
    (a : V → ReferenceSamplingPlane)
    (k : {e : Fin q // e ∉ Set.range G.parentLine} → ReferenceSamplingPlane)
    (z : Fin q → Fin 2 → ℤ) (hz : ∀ e ∉ Set.range G.parentLine, z e = 0) :
    let k' (e : Fin q) := G.routeMomenta a k e + referenceLatticePoint (z e)
    (∀ u, u ≠ G.root → ∀ i, |(a u + G.momentumDivergence k' u) i| < 1) →
      k' = G.routeMomenta a k := by
  intro k' h
  let L : (Fin 2 → ℤ) →+ ReferenceSamplingPlane :=
    { toFun := referenceLatticePoint
      map_zero' := by
        apply WithLp.ofLp_injective
        funext i
        exact Int.cast_zero
      map_add' := by
        intro x y
        apply WithLp.ofLp_injective
        funext i
        exact Int.cast_add _ _ }
  have hdiv (u : V) :
      G.momentumDivergence k' u =
        G.momentumDivergence (G.routeMomenta a k) u + L (G.momentumDivergence z u) := by
    simp only [DiracConnectedIncidence.momentumDivergence, map_sum, map_sub, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro e _
    change ((if G.source e = u then G.routeMomenta a k e + L (z e) else 0) -
      (if G.target e = u then G.routeMomenta a k e + L (z e) else 0)) = _
    split_ifs <;> simp
    abel
  have hc (u : V) (hu : u ≠ G.root) : a u + G.momentumDivergence k' u = 0 := by
    rw [hdiv, ← add_assoc, G.routeMomenta_conserves a k u hu, zero_add]
    suffices G.momentumDivergence z u = 0 by rw [this, map_zero]
    apply referenceLatticePoint_norm_coordinate_lt_one
    intro i
    have hu' := h u hu i
    rwa [hdiv, ← add_assoc, G.routeMomenta_conserves a k u hu, zero_add] at hu'
  rw [G.eq_routeMomenta_of_conserves a k' hc]
  congr 1
  funext e
  change G.routeMomenta a k e.val + L (z e.val) = k e
  rw [G.routeMomenta_loop, hz e.val e.property, map_zero, add_zero]

/-- The divergence bound pays only for genuine incident lines: a
tadpole contributes with both orientations and cancels. -/
theorem DiracConnectedIncidence.momentumDivergence_norm_le
    {V X : Type*} [SeminormedAddCommGroup X] {q : ℕ}
    (G : DiracConnectedIncidence V q) (k : Fin q → X) (u : V) {R : ℝ}
    (hk : ∀ e, ‖k e‖ ≤ R) :
    ‖G.momentumDivergence k u‖ ≤
      (((Finset.univ : Finset (Fin q)).filter fun e =>
        (G.source e = u ∧ G.target e ≠ u) ∨ (G.target e = u ∧ G.source e ≠ u)).card : ℝ) * R := by
  let S := (Finset.univ : Finset (Fin q)).filter fun e =>
    (G.source e = u ∧ G.target e ≠ u) ∨ (G.target e = u ∧ G.source e ≠ u)
  let d (e : Fin q) := (if G.source e = u then k e else 0) -
    (if G.target e = u then k e else 0)
  have hz (e : Fin q) (he : e ∉ S) : d e = 0 := by
    have hh : ¬ ((G.source e = u ∧ G.target e ≠ u) ∨
        (G.target e = u ∧ G.source e ≠ u)) := by simpa [S] using he
    by_cases hs : G.source e = u <;> by_cases ht : G.target e = u <;> simp_all [d]
  have hd : G.momentumDivergence k u = ∑ e ∈ S, d e := by
    unfold momentumDivergence
    symm
    exact Finset.sum_subset (Finset.subset_univ _) (fun e _ he => hz e he)
  rw [hd]
  calc
    _ ≤ ∑ e ∈ S, ‖d e‖ := norm_sum_le _ _
    _ ≤ ∑ _e ∈ S, R := by
      apply Finset.sum_le_sum
      intro e he
      rcases (Finset.mem_filter.mp he).2 with h | h <;> simpa [d, h.1, h.2] using hk e
    _ = _ := by simp [S, nsmul_eq_mul]

/-- The bound excluding shifted routes follows from the individual
line support and the original incident-line count. The external charge
uses the unused part of the same reciprocal-spacing margin. -/
theorem DiracConnectedIncidence.routeMomenta_eq_of_reciprocalShifts_of_lineBounds
    {V : Type*} [Fintype V] {q : ℕ} (G : DiracConnectedIncidence V q)
    (a : V → ReferenceSamplingPlane)
    (k : {e : Fin q // e ∉ Set.range G.parentLine} → ReferenceSamplingPlane)
    (z : Fin q → Fin 2 → ℤ) (hz : ∀ e ∉ Set.range G.parentLine, z e = 0)
    (R : ℝ) :
    let k' (e : Fin q) := G.routeMomenta a k e + referenceLatticePoint (z e)
    (∀ e, ‖k' e‖ ≤ R) →
    (∀ u, u ≠ G.root → ‖a u‖ +
      (((Finset.univ : Finset (Fin q)).filter fun e =>
        (G.source e = u ∧ G.target e ≠ u) ∨ (G.target e = u ∧ G.source e ≠ u)).card : ℝ) * R < 1) →
      k' = G.routeMomenta a k := by
  intro k' hk hmargin
  apply G.routeMomenta_eq_of_reciprocalShifts_of_vertexBound a k z hz
  intro u hu i
  calc
    _ ≤ ‖a u + G.momentumDivergence k' u‖ := PiLp.norm_apply_le _ _
    _ ≤ ‖a u‖ + ‖G.momentumDivergence k' u‖ := norm_add_le _ _
    _ ≤ _ := add_le_add_right (G.momentumDivergence_norm_le k' u hk) _
    _ < 1 := hmargin u hu

end TiltedIsing.Impl.RG
