-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3UVFieldLongPrincipalSectionCut
import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorUVPlaneExitPhysicalLatticeDecay
import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorUVPlaneExitPhysicalFastAnchor
import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3OrdinaryUVCorrectionMatchedPhysicalSection
import Mathlib.Tactic

/-! # Summing the weighted pinned principal receiver -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Lozenge PhysicalT3Successor
open scoped Classical

local notation "X[" T "]" => HexCoord ⧸ rgPeriodLattice (RGTorusShape.basis T)

/-- At receiver zero the outgoing displacement is precisely the physical emitter
distance in the section cutoff. The sign of the outgoing orientation is immaterial. -/
theorem uvFieldPrincipalOutgoingLength_zero (T : RGTorusShape)
    (p : Fin (Fintype.card X[T]) × Fin 2) :
    uvFieldPrincipalOutgoingLength (uvSectionOwners T 0) p 0 =
      firstIntegrationLatticeLength (uvSectionOwners T 0 (rgBerezinCoordinateIndex T p.1)) := by
  unfold uvFieldPrincipalOutgoingLength
  dsimp only
  split
  · rw [zero_sub, firstIntegrationLatticeLength_neg]
    simp [firstIntegrationLatticeLength, momentumNorm, torusFirstStepModeCoordinates]
  · rw [sub_zero]
    simp [firstIntegrationLatticeLength, momentumNorm, torusFirstStepModeCoordinates]

/-- A stronger row weight gives a summable bound for the pinned receiving mass.
The comparison of the two rates leaves room for the emitter distance and the unit
margin. The bound is independent of the finite section and the period quotient. -/
theorem uvLongPrincipal_pinnedSum_le_of_rowRate
    (T : RGTorusShape) (pin : (Fin (Fintype.card X[T]) × Fin 2) → ℝ)
    {a b sc M : ℝ} (ha : 0 ≤ a) (hsc : 0 < sc) (hgap : 2 * a * Real.sqrt sc < b)
    (hM : 0 ≤ M) (hpin : ∀ p, pin p *
      Real.exp (b * Real.sqrt (uvFieldPrincipalOutgoingLength (uvSectionOwners T 0) p 0)) ≤ M) :
    (∑ p, pin p * Real.exp (a * Real.sqrt (sc *
          uvFieldPrincipalOutgoingLength (uvSectionOwners T 0) p 0)) *
        Real.exp (a * Real.sqrt (sc *
          (uvFieldPrincipalOutgoingLength (uvSectionOwners T 0) p 0 + 1)))) ≤
      2 * (M * Real.exp (a * Real.sqrt sc) *
        ∑' z : Pt, Real.exp (-(b - 2 * a * Real.sqrt sc) *
          Real.sqrt (firstIntegrationLatticeLength z))) := by
  let owner (i : Fin (Fintype.card X[T])) := uvSectionOwners T 0 (rgBerezinCoordinateIndex T i)
  let g (z : Pt) := Real.exp (-(b - 2 * a * Real.sqrt sc) *
    Real.sqrt (firstIntegrationLatticeLength z))
  let B := M * Real.exp (a * Real.sqrt sc)
  have howner : Function.Injective owner := by
    intro i j hij
    apply (rgBerezinCoordinateIndex T).injective
    simpa only [owner, uvSectionOwners, physicalT3_uvMatchedSiteLift_project] using
      congrArg (fun z : HexCoord => (z : X[T])) hij
  have hline (p : Fin (Fintype.card X[T]) × Fin 2) :
      pin p * Real.exp (a * Real.sqrt (sc *
          uvFieldPrincipalOutgoingLength (uvSectionOwners T 0) p 0)) *
        Real.exp (a * Real.sqrt (sc *
          (uvFieldPrincipalOutgoingLength (uvSectionOwners T 0) p 0 + 1))) ≤
      B * g (owner p.1) := by
    rw [uvFieldPrincipalOutgoingLength_zero]
    let L := firstIntegrationLatticeLength (owner p.1)
    have hL : 0 ≤ L := firstIntegrationLatticeLength_nonneg _
    change pin p * Real.exp (a * Real.sqrt (sc * L)) *
      Real.exp (a * Real.sqrt (sc * (L + 1))) ≤ _
    have hp := hpin p
    rw [uvFieldPrincipalOutgoingLength_zero] at hp
    change pin p * Real.exp (b * Real.sqrt L) ≤ M at hp
    have hp' := (le_div_iff₀ (Real.exp_pos (b * Real.sqrt L))).mpr hp
    calc
      _ ≤ (M / Real.exp (b * Real.sqrt L)) * Real.exp (a * Real.sqrt (sc * L)) *
          Real.exp (a * Real.sqrt (sc * (L + 1))) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hp' (Real.exp_nonneg _)) (Real.exp_nonneg _)
      _ ≤ _ := by
        rw [div_eq_mul_inv, ← Real.exp_neg, Real.sqrt_mul hsc.le, Real.sqrt_mul hsc.le]
        simp only [B, g, ← Real.exp_add, mul_assoc]
        apply mul_le_mul_of_nonneg_left _ hM
        apply Real.exp_le_exp.mpr
        have hsplit : Real.sqrt (L + 1) ≤ Real.sqrt L + 1 := by
          apply (Real.sqrt_le_iff).2
          constructor
          · positivity
          · nlinarith [Real.sq_sqrt hL, Real.sqrt_nonneg L]
        have hh := mul_le_mul_of_nonneg_left hsplit (mul_nonneg ha (Real.sqrt_nonneg sc))
        linarith only [hh]
  have hsum : (∑ i, g (owner i)) ≤ ∑' z, g z := by
    simpa only [tsum_fintype, Function.comp_apply] using
      (tsum_comp_le_tsum_of_inj
        (summable_exp_neg_mul_sqrt_latticeLength (sub_pos.mpr hgap))
        (fun _ => Real.exp_nonneg _) howner)
  calc
    _ ≤ ∑ p : Fin (Fintype.card X[T]) × Fin 2, B * g (owner p.1) :=
      Finset.sum_le_sum fun p _ => hline p
    _ = 2 * (B * ∑ i, g (owner i)) := by
      rw [Fintype.sum_prod_type]
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat]
      rw [← Finset.mul_sum, ← Finset.mul_sum]
    _ ≤ _ := by
      dsimp only [B, g] at *
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsum (by positivity)) (by norm_num)

end TiltedIsing.Impl.RG.Packet3
