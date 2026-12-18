-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3UVFieldLongPrincipalPinDecay
import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorUVPlaneExitPhysicalFastAnchor
import Mathlib.Tactic

/-! # Full and pinned receiving masses for the ordered principal section -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Lozenge
open scoped Classical

local notation "X[" T "]" => HexCoord ⧸ rgPeriodLattice (RGTorusShape.basis T)

private theorem uvPrincipal_spatialWeight_eq_length {T : RGTorusShape}
    (p : Fin (Fintype.card X[T]) × Fin 2) (z : Pt) (b : ℝ) :
    firstIntegrationSpatialWeight b
      (torusFirstStepModeCoordinates (uvSectionOwners T 0 (rgBerezinCoordinateIndex T p.1)) - z) =
    Real.exp (b * Real.sqrt (uvFieldPrincipalOutgoingLength (uvSectionOwners T 0) p z)) := by
  unfold uvFieldPrincipalOutgoingLength
  dsimp only
  split
  · rw [← neg_sub (torusFirstStepModeCoordinates (uvSectionOwners T 0 (rgBerezinCoordinateIndex T p.1))),
      firstIntegrationLatticeLength_neg]
    rfl
  · rfl

/-- A weighted normalized receiver row controls all outgoing jet/image slots
and, with a strict rate gap, the sum of the pinned receiver over emitters with
the physical unit-margin weight. -/
theorem uvLongPrincipal_receivingMass_le_of_weightedRows
    {T : RGTorusShape} (S : Finset Pt) (hRoot : 0 ∈ S)
    (receive : (Fin (Fintype.card X[T]) × Fin 2) → JetLeg × S → ℂ)
    {a b sc s M : ℝ} (ha : 0 ≤ a) (hsc : 0 < sc) (hs : sc ≤ s)
    (hgap : 2 * a * Real.sqrt sc < b) (hM : 0 ≤ M) :
    let ℓ p x := uvFieldPrincipalOutgoingLength (uvSectionOwners T 0) p x
    (∀ p, ∑ z : JetLeg × S,
      ‖receive p z‖ * s ^ z.1.2.order *
        firstIntegrationSpatialWeight b
          (torusFirstStepModeCoordinates (uvSectionOwners T 0 (rgBerezinCoordinateIndex T p.1)) -
            z.2.val) ≤ M) →
    let row p (z : JetLeg × S) := ‖receive p z‖ * sc ^ z.1.2.order *
      Real.exp (a * Real.sqrt (sc * ℓ p z.2.val))
    (∀ p, ∑ z, row p z ≤ M) ∧
    (∑ p, (∑ α : JetLeg, row p (α, ⟨0, hRoot⟩)) *
      Real.exp (a * Real.sqrt (sc * (ℓ p 0 + 1)))) ≤
      2 * (M * Real.exp (a * Real.sqrt sc) *
        ∑' z : Pt, Real.exp (-(b - 2 * a * Real.sqrt sc) * Real.sqrt (firstIntegrationLatticeLength z))) := by
  intro ℓ hRows row
  let big p (z : JetLeg × S) := ‖receive p z‖ * s ^ z.1.2.order *
    Real.exp (b * Real.sqrt (ℓ p z.2.val))
  have hbig p : ∑ z, big p z ≤ M := by
    simpa only [big, ℓ, uvPrincipal_spatialWeight_eq_length] using hRows p
  have hbig0 p z : 0 ≤ big p z := by
    dsimp only [big]
    positivity [hsc.le.trans hs]
  constructor
  · intro p
    refine (Finset.sum_le_sum fun z _ => ?_).trans (hbig p)
    have hℓ : 0 ≤ ℓ p z.2.val := firstIntegrationLatticeLength_nonneg _
    have hrate : a * Real.sqrt sc ≤ b :=
      le_of_lt (lt_of_le_of_lt (by nlinarith [mul_nonneg ha (Real.sqrt_nonneg sc)]) hgap)
    dsimp only [row, big]
    rw [Real.sqrt_mul hsc.le, ← mul_assoc a]
    exact mul_le_mul
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hsc.le hs _) (norm_nonneg _))
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hrate (Real.sqrt_nonneg _)))
      (Real.exp_nonneg _) (by positivity [hsc.le.trans hs])
  · let pin p := ∑ α : JetLeg, ‖receive p (α, ⟨0, hRoot⟩)‖ * sc ^ α.2.order
    have hpin p : pin p * Real.exp (b * Real.sqrt (ℓ p 0)) ≤ M := by
      dsimp only [pin]
      rw [Finset.sum_mul]
      refine le_trans (b := ∑ α : JetLeg, big p (α, ⟨0, hRoot⟩)) ?_ ?_
      · apply Finset.sum_le_sum
        intro α _
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hsc.le hs _) (norm_nonneg _))
          (Real.exp_nonneg _)
      · refine le_trans ?_ (hbig p)
        exact Finset.sum_le_sum_of_injOn (fun α : JetLeg => (α, ⟨0, hRoot⟩))
          (fun _ _ _ _ he => congrArg Prod.fst he) (fun _ _ => Finset.mem_univ _)
          (fun _ _ => le_rfl) (fun z _ _ => hbig0 p z)
    simpa only [pin, row, ℓ, Finset.sum_mul] using
      uvLongPrincipal_pinnedSum_le_of_rowRate T pin ha hsc hgap hM hpin

end TiltedIsing.Impl.RG.Packet3
