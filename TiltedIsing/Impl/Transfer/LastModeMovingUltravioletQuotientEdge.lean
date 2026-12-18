-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.LastModeMovingUltravioletRowEnvelope
import TiltedIsing.Impl.RG.InfraredTorusImageTranslation
import Mathlib.Tactic

/-! # Uniform row budget of the common ultraviolet edge on the quotient -/

public section

namespace TiltedIsing.Impl.Transfer

open RG Lozenge
open scoped ENNReal

/-- The periodized first-step family envelope defines a symmetric edge
with a uniform quotient row mass. Every lifted row budget from the
regular forest is bounded by this edge, including at the seam of the
fundamental cell (the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]). -/
theorem lastMode_movingUltravioletQuotientEdge_of_familyEnvelope
    {ι : Type*} {C : FirstStepFamilyConstants} (D : FirstStepFamilyData ι C)
    (Γ : AddSubgroup HexCoord) :
    ∃ edge : (HexCoord ⧸ Γ) → (HexCoord ⧸ Γ) → ℝ≥0∞,
      (∀ x y, edge x y = edge y x) ∧
      (∀ x, (∑' y, edge x y) ≤ ENNReal.ofReal (2 * C.rowMass)) ∧
      ∀ b w : HexCoord,
        ENNReal.ofReal (∑' γ : Γ,
          firstIntegrationTreeSpatialWeight C.rowExponent (b - w + γ.val) *
            D.envelope (b - w + γ.val)) ≤ edge (w : HexCoord ⧸ Γ) (b : HexCoord ⧸ Γ) := by
  let f (x : HexCoord) := firstIntegrationTreeSpatialWeight C.rowExponent x * D.envelope x
  have hf₀ (x : HexCoord) : 0 ≤ f x := mul_nonneg (Real.exp_nonneg _) (D.envelope_nonneg x)
  let e := infraredTorusImageEquiv Γ
  let g (q : HexCoord ⧸ Γ) := ∑' γ : Γ, ENNReal.ofReal (f (e (q, γ)))
  let edge (x y : HexCoord ⧸ Γ) := g (y - x) + g (x - y)
  have hg : (∑' q, g q) ≤ ENNReal.ofReal C.rowMass := by
    dsimp only [g]
    rw [← ENNReal.tsum_prod]
    change (∑' p : (HexCoord ⧸ Γ) × Γ, ENNReal.ofReal (f (e p))) ≤ _
    rw [e.tsum_eq (fun z => ENNReal.ofReal (f z))]
    rw [← ENNReal.ofReal_tsum_of_nonneg hf₀ D.envelope_summable]
    exact ENNReal.ofReal_le_ofReal D.envelope_mass
  refine ⟨edge, fun _ _ => add_comm _ _, ?_, ?_⟩
  · intro x
    have h₁ : (∑' y, g (y - x)) = ∑' y, g y :=
      (Equiv.subRight x).tsum_eq g
    have h₂ : (∑' y, g (x - y)) = ∑' y, g y :=
      (Equiv.subLeft x).tsum_eq g
    simp only [edge, ENNReal.tsum_add, h₁, h₂]
    rw [two_mul, ENNReal.ofReal_add C.rowMass_pos.le C.rowMass_pos.le]
    exact add_le_add hg hg
  · intro b w
    let d : HexCoord := b - w
    let q : HexCoord ⧸ Γ := d
    let r := e (q, 0)
    have hr : (r : HexCoord ⧸ Γ) = (d : HexCoord ⧸ Γ) :=
      infraredTorusImageEquiv_quotient Γ q 0
    let δ : Γ := ⟨r - d, QuotientAddGroup.eq_iff_sub_mem.mp hr⟩
    have hx (γ : Γ) : e (q, γ) = d + (δ + γ).val := by
      rw [infraredTorusImageEquiv_add Γ q γ]
      change r + γ.val = d + ((r - d) + γ.val)
      abel
    have hrow : Summable (fun γ : Γ => f (d + γ.val)) :=
      D.envelope_summable.comp_injective (fun a b h => Subtype.ext (add_left_cancel (a := d) h))
    change ENNReal.ofReal (∑' γ : Γ, f (d + γ.val)) ≤ _
    rw [ENNReal.ofReal_tsum_of_nonneg (fun _ => hf₀ _) hrow]
    have hsum : g q = ∑' γ : Γ, ENNReal.ofReal (f (d + γ.val)) := by
      simp only [g, hx]
      exact (Equiv.addLeft δ).tsum_eq (fun γ : Γ => ENNReal.ofReal (f (d + γ.val)))
    rw [← hsum]
    change g q ≤ g ((b : HexCoord ⧸ Γ) - (w : HexCoord ⧸ Γ)) + _
    rw [show (b : HexCoord ⧸ Γ) - (w : HexCoord ⧸ Γ) = q from
      ((QuotientAddGroup.mk' Γ).map_sub b w).symm]
    exact le_self_add

end TiltedIsing.Impl.Transfer
