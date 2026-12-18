-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PrintedSecondMixedRelative
public import TiltedIsing.Impl.Reference.GMT17PrintedSecondParentPermutation
public import TiltedIsing.Impl.Reference.GMT17PrintedSecondTopRepin
import all TiltedIsing.Impl.Reference.GMT17PrintedSecondMixedRelative
import all TiltedIsing.Impl.Reference.GMT17PrintedSecondParentPermutation
import Mathlib.Tactic

/-! # Alternation of a tested parent after repinning permuted children -/

@[expose] public section

namespace TiltedIsing.Impl.Reference.GMT17Printed

open GMT17Native

/-- Test a fixed tuple of point children after integrating all their
relative translations and summing the ordered retained embeddings.
Each occurrence carries its Fermi phase at the placed site. -/
noncomputable def secondPhasedRelativeTupleTest {s d : ℕ} {degree : Fin (s + 1) → ℕ}
    (z : ℝ) (q : Probe 2 (2 * (d + 1)))
    (u : ∀ i, Fin (2 * (degree i + 1)) → Leg) : ℂ :=
  ∑' t : Fin s → Position, ∑ e : Fin (2 * (d + 1)) ↪ PlaneSlot degree,
    torusPairing q (secondPhasedParentSymbol z
      (secondParentPlacedLegs (fun b => u b.1 b.2) t) e q.color)

/-- A permutation of the child slots changes the integrated parent by
the product of the child signatures. Translating the new first slots
back to the anchors reindexes the joint translation and leaves its
value unchanged. The finite retained embedding and the Pfaffian are
permuted together as in GMT17 (6.58), p. 58. -/
theorem secondPhasedRelativeTupleTest_repinned_permute {s d : ℕ} {degree : Fin (s + 1) → ℕ}
    (z : ℝ) (hz : ‖(z : ℂ)‖ < 1) (q : Probe 2 (2 * (d + 1)))
    (u : ∀ i, Fin (2 * (degree i + 1)) → Leg)
    (σ : ∀ i, Equiv.Perm (Fin (2 * (degree i + 1)))) :
    secondPhasedRelativeTupleTest z q
      (fun i => (rootedParentInput (d := degree i) (u i ∘ σ i)).val) =
      (∏ i, ((Equiv.Perm.sign (σ i) : ℤ) : ℂ)) * secondPhasedRelativeTupleTest z q u := by
  classical
  let U (b : PlaneSlot degree) := u b.1 b.2
  let Uσ (b : PlaneSlot degree) := u b.1 (σ b.1 b.2)
  let V (b : PlaneSlot degree) := (rootedParentInput (d := degree b.1) (u b.1 ∘ σ b.1)).val b.2
  let δ (i : Fin (s + 1)) := (u i (σ i 0)).1
  let p := Equiv.sigmaCongrRight σ
  let I := Fin (2 * (d + 1)) ↪ PlaneSlot degree
  let B : ℂ := ∏ i, ((Equiv.Perm.sign (σ i) : ℤ) : ℂ)
  let F (w : PlaneSlot degree → Leg) (t : Fin s → Position) :=
    ∑ e : I, torusPairing q (secondPhasedParentSymbol z (secondParentPlacedLegs w t) e q.color)
  have hshift (t : Fin s → Position) : F Uσ t = F V ((secondParentChildShift δ) t) := by
    apply Finset.sum_congr rfl
    intro e _
    apply secondPhasedParentTest_eq_of_rooted
    exact secondParentRootedLegs_eq_of_childShift Uσ t e δ
  have hsign (t : Fin s → Position) : F Uσ t = B * F U t := by
    let v := secondParentPlacedLegs U t
    let vσ := secondParentPlacedLegs Uσ t
    have hu : vσ = v ∘ p := by funext b; cases b; rfl
    let φ (w : PlaneSlot degree → Leg) :=
      ∏ i, ∏ j : Fin (2 * (degree i + 1)), fermiPhase (w ⟨i, j⟩).2 (w ⟨i, j⟩).1
    have hφ : φ vσ = φ v := by
      rw [hu]
      apply Finset.prod_congr rfl
      intro i _
      exact Equiv.prod_comp (σ i) (fun j => fermiPhase (v ⟨i, j⟩).2 (v ⟨i, j⟩).1)
    let E : I ≃ I :=
      ⟨fun e => e.trans p.toEmbedding, fun e => e.trans p.symm.toEmbedding,
        fun e => Function.Embedding.ext fun _ => p.symm_apply_apply _,
        fun e => Function.Embedding.ext fun _ => p.apply_symm_apply _⟩
    have hC (a b : Leg) : dressedLine 1 z a b = -dressedLine 1 z b a :=
      planeCovariance_skew_of_norm_lt_one 1 hz a b
    have hterm (e : I) :
        torusPairing q (secondPhasedParentSymbol z vσ e q.color) =
          B * torusPairing q (secondPhasedParentSymbol z v (E e) q.color) := by
      refine Eq.trans ?_ (torusPairing_const_mul q B (secondPhasedParentSymbol z v (E e) q.color))
      apply congrArg (torusPairing q)
      funext k
      change φ vσ * parentOrderedSymbol (dressedLine 1 z)
        (fun b => planeFieldAt (vσ b)) e q.color k =
        B * (φ v * parentOrderedSymbol (dressedLine 1 z)
          (fun b => planeFieldAt (v b)) (E e) q.color k)
      rw [hφ, hu]
      have h := parentOrderedSymbol_permute_inputs
        (dressedLine 1 z) hC v σ e q.color k
      change parentOrderedSymbol (dressedLine 1 z) (fun b => planeFieldAt ((v ∘ p) b))
        e q.color k = B * parentOrderedSymbol (dressedLine 1 z)
          (fun b => planeFieldAt (v b)) (E e) q.color k at h
      rw [h, mul_left_comm]
    simp only [F, Finset.mul_sum]
    exact Fintype.sum_equiv E _ _ hterm
  change (∑' t, F V t) = B * ∑' t, F U t
  calc
    _ = ∑' t, F V (secondParentChildShift δ t) := ((secondParentChildShift δ).tsum_eq (F V)).symm
    _ = ∑' t, F Uσ t := tsum_congr fun t => (hshift t).symm
    _ = _ := (tsum_congr hsign).trans tsum_mul_left

end TiltedIsing.Impl.Reference.GMT17Printed
