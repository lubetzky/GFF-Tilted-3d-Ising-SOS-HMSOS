-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferencePlanarTwistCancellation
import Mathlib.Tactic

/-! # Restoring the planar sampled coefficients

The unprojected restored coefficients are exactly the plain sampled values
with their Fermi phases. Exterior projection is a separate operation.
-/

public section

open MeasureTheory
open scoped BigOperators

namespace TiltedIsing.Impl.RG

/-- Restoring the pinned sampling formula gives the plain sampled formula at
arbitrary lattice positions, before the exterior projection. -/
theorem referencePlanar_restoreRelative_eq_sampled
    (p : Fin 2 → ℝ × ℝ) (k : ℝ × ℝ → ℂ)
    (μ : (n : ℕ) → (Fin (n + 1) → Fin 4) →
      VectorMeasure (Fin (n + 1) → ℝ × ℝ) ℂ)
    (n : ℕ) (a : Fin (n + 1) → JetLeg) (x : Fin (n + 1) → ℤ × ℤ)
    (h : 2 ≤ n + 1 ∧ Even (n + 1) ∧ InfraredBalancedLabels (fun i => (a i).1)) :
    jetRestoreRelative p (referencePlanar_markRelative p k μ) (n + 1) a x =
      if ∀ i, (a i).2 = JetMultiIndex.zero then
        ((n + 1).factorial : ℂ) * referencePlanar_sampledValue k
          (μ n fun i => (a i).1) x *
          ∏ i, renormalizedLatticeCharacter (referencePlanar_legMomentum p (a i).1) (x i)
      else 0 := by
  classical
  simp only [jetRestoreRelative, if_pos h, referencePlanar_markRelative]
  split_ifs with hd
  · have hs : referencePlanar_sampledValue k (μ n fun i => (a i).1)
        (fun i => x i - x 0) = referencePlanar_sampledValue k (μ n fun i => (a i).1) x := by
      simpa only [sub_eq_add_neg] using
        referencePlanar_sampledValue_translate k (μ n fun i => (a i).1) x (-x 0)
    rw [hs, ← referencePlanar_legMomentum_sum, renormalizedLatticeCharacter_sum]
    rw [mul_assoc, ← Finset.prod_mul_distrib]
    congr 1
    apply Finset.prod_congr rfl
    intro i hi
    rw [← jetLatticeCharacter_add]
    congr 1
    abel
  · simp

/-- The exterior-projected sampled kernel is the signed average of the
plain sampled expressions. No re-anchoring assumption is needed for this
identity. -/
theorem referencePlanar_sampledKernel_eq_projected_sampled
    (p : Fin 2 → ℝ × ℝ) (k : ℝ × ℝ → ℂ)
    (μ : (n : ℕ) → (Fin (n + 1) → Fin 4) →
      VectorMeasure (Fin (n + 1) → ℝ × ℝ) ℂ)
    (n : ℕ) (a : Fin (n + 1) → JetLeg) (x : Fin (n + 1) → ℤ × ℤ)
    (h : 2 ≤ n + 1 ∧ Even (n + 1) ∧ InfraredBalancedLabels (fun i => (a i).1)) :
    (referencePlanar_sampledKernel p k μ).value (n + 1) a x =
      ((n + 1).factorial : ℂ)⁻¹ * ∑ π : Equiv.Perm (Fin (n + 1)),
        (Equiv.Perm.sign π : ℂ) *
        (if ∀ i, (a (π i)).2 = JetMultiIndex.zero then
          ((n + 1).factorial : ℂ) * referencePlanar_sampledValue k
            (μ n fun i => (a (π i)).1) (x ∘ π) *
            ∏ i, renormalizedLatticeCharacter
              (referencePlanar_legMomentum p (a (π i)).1) (x (π i))
        else 0) := by
  classical
  change jetAntisymmetrize (jetRestoreRelative p (referencePlanar_markRelative p k μ))
    (n + 1) a x = _
  unfold jetAntisymmetrize
  congr 1
  apply Finset.sum_congr rfl
  intro π hπ
  congr 1
  apply referencePlanar_restoreRelative_eq_sampled
  exact ⟨h.1, h.2.1, (jetBalanced_comp a π).mpr h.2.2⟩

end TiltedIsing.Impl.RG
