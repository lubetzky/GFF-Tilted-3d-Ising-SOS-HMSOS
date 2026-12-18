-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferencePlanarPeriodizedMarks
import Mathlib.Tactic

/-! # Fermi-phase cancellation in the planar image sum -/

public section

open scoped BigOperators

namespace TiltedIsing.Impl.RG

/-- The signed Fermi phase in a sampled leg cancels the Fermi factor in
the colour twist, leaving the physical boundary character and its inverse
on the two colours. This identity holds before any sums or absolute values. -/
theorem referencePlanar_legPhase_mul_colourTwist
    (p : Fin 2 → ℝ × ℝ) (θ : AddChar (ℤ × ℤ) ℂ) (a : Fin 4) (x : ℤ × ℤ) :
    renormalizedLatticeCharacter (referencePlanar_legMomentum p a) x *
      finiteVolumeBBFColourTwist p θ a x =
        if a.val % 2 = 0 then (θ x)⁻¹ else θ x := by
  classical
  have hp (q : ℝ × ℝ) :
      renormalizedLatticeCharacter (-q) x = (renormalizedLatticeCharacter q x)⁻¹ := by
    rw [renormalizedLatticeCharacter, renormalizedLatticeCharacter, ← Complex.exp_neg]
    congr 1
    simp [sourceMomentumDot]
    ring
  have he (q : ℝ × ℝ) : renormalizedLatticeCharacter q x ≠ 0 := by
    exact Complex.exp_ne_zero _
  have hf (w : Fin 2) : finiteVolumeBBFFlavorTwist p θ w x =
      renormalizedLatticeCharacter (p w) x * θ x := by
    rw [finiteVolumeBBFFlavorTwist_apply]
    rfl
  fin_cases a <;>
    simp [referencePlanar_legMomentum, infraredSignedMomentum, infraredLabelFlavor,
      finiteVolumeBBFColourTwist, AddChar.inv_apply', hf, hp, he, mul_inv_rev, mul_assoc]
  all_goals rw [AddChar.map_neg_eq_inv, hf]; simp [mul_inv_rev, ← mul_assoc, mul_comm, mul_left_comm, he]

/-- The cancellation holds simultaneously on every leg of a sampled word. -/
theorem referencePlanar_wordPhase_mul_colourTwist
    {n : ℕ} (p : Fin 2 → ℝ × ℝ) (θ : AddChar (ℤ × ℤ) ℂ)
    (a : Fin n → Fin 4) (x : Fin n → ℤ × ℤ) :
    (∏ i, renormalizedLatticeCharacter (referencePlanar_legMomentum p (a i)) (x i)) *
      (∏ i, finiteVolumeBBFColourTwist p θ (a i) (x i)) =
        ∏ i, if (a i).val % 2 = 0 then (θ (x i))⁻¹ else θ (x i) := by
  rw [← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun i _ => referencePlanar_legPhase_mul_colourTwist p θ (a i) (x i)

end TiltedIsing.Impl.RG
