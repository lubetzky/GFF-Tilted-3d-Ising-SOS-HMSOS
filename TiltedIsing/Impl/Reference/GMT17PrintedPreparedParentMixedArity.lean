-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentMixedBranchMass
public import TiltedIsing.Impl.RG.JetKernelTreeMarkedBranching
import Mathlib.Tactic

/-! # The branching mass over every ordered replacement -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open scoped ENNReal

/-- Keep the datum, distinguished occurrence and ordered child addresses
of the original branching vertex. -/
abbrev PreparedParentOrderedBranchIndex {p : Fin 2 → ℝ × ℝ}
    (G : JetKernelIntegration p) (h : ℕ) (I : Type) :=
  Σ r : ℕ, Σ i : Fin (r + 2), G.branchingDatum h (r + 2) × (Fin (r + 2) → I)

/-- Evaluate a mark with the earlier children on the printed side and
the later children on the canonical side. Each child retains its own
address. The contraction includes the original factorial. -/
@[expose] noncomputable def preparedParentOrderedBranchTerm {p : Fin 2 → ℝ × ℝ}
    (G : JetKernelIntegration p) (h : ℕ) {I : Type}
    (canonical printed mark : I → JetKernel p) (ζ : ℂ)
    (t : PreparedParentOrderedBranchIndex G h I) : JetKernel p :=
  ((G.branching h (t.1 + 2) t.2.2.1 (fun j =>
    if j = t.2.1 then mark (t.2.2.2 j)
    else preparedParentMixedChildren
      (fun k => canonical (t.2.2.2 k)) (fun k => printed (t.2.2.2 k)) t.2.1.val j)).smul
    ((Nat.factorial (t.1 + 2) : ℂ)⁻¹)).normalize ζ

private def orderedSlotInclusion {I : Type} {n : ℕ} (i j : Fin n) (a : I) :
    JetKernelTreeMarkedSlotIndex (I ⊕ I) I i j :=
  if h : j = i then cast (by simp [JetKernelTreeMarkedSlotIndex, h]) a
  else cast (by simp [JetKernelTreeMarkedSlotIndex, h])
    (if j < i then Sum.inr a else Sum.inl a)

private theorem orderedSlotInclusion_injective {I : Type} {n : ℕ} (i j : Fin n) :
    Function.Injective (orderedSlotInclusion (I := I) i j) := by
  unfold orderedSlotInclusion
  split
  · exact Equiv.cast _ |>.injective
  · split
    · exact (Equiv.cast _).injective.comp Sum.inr_injective
    · exact (Equiv.cast _).injective.comp Sum.inl_injective

private theorem orderedSlotInclusion_value {p : Fin 2 → ℝ × ℝ}
    {I : Type} {n : ℕ} (canonical printed mark : I → JetKernel p)
    (i j : Fin n) (a : Fin n → I) :
    jetKernelTreeMarkedSlot (Sum.elim canonical printed) mark i j (orderedSlotInclusion i j (a j)) =
      if j = i then mark (a j)
      else preparedParentMixedChildren (canonical ∘ a) (printed ∘ a) i.val j := by
  by_cases h : j = i
  · simp [jetKernelTreeMarkedSlot, orderedSlotInclusion, h]
  · by_cases hl : j < i
    · simp [jetKernelTreeMarkedSlot, orderedSlotInclusion, preparedParentMixedChildren, h, hl,
        Fin.lt_def] at *
    · simp [jetKernelTreeMarkedSlot, orderedSlotInclusion, preparedParentMixedChildren, h, hl,
        Fin.lt_def] at *

/-- One smallness threshold controls the ordered child marks over all
arities. The positive comparison uses the total mass of the two side
families. It preserves the signed contraction and changes only the
index by injecting each child choice into its prescribed side. -/
theorem preparedParentOrderedBranch_sum_pretrimNorm_le_of_childMass
    {p : Fin 2 → ℝ × ℝ} (G : JetKernelIntegration p) (h : ℕ)
    (κ ρ s c₁ cΓ Cs ε : ℝ) (ζ : ℂ)
    (hA : G.OneStepEstimate h κ ρ s c₁ cΓ Cs ε ζ)
    (hζ : ‖ζ - 1‖ ≤ ε)
    (hreserve : (2 * ‖ζ‖) ^ (-(1 / 2 : ℝ)) + 4 * (Real.sqrt cΓ / ρ) ≤ 1)
    {I : Type} (canonical printed mark : I → JetKernel p)
    (x m : ℝ) (hx : 0 ≤ x) (hm : 0 ≤ m)
    (hSides : (∑' i, (canonical i).normAt κ ρ s) + (∑' i, (printed i).normAt κ ρ s) ≤
      ENNReal.ofReal x)
    (hM : (∑' i, (mark i).normAt κ ρ s) ≤ ENNReal.ofReal m)
    (hlam : 0 ≤ c₁ / cΓ) (hsmall : (c₁ / cΓ) * x ≤ 1) :
    (∑' t, (preparedParentOrderedBranchTerm G h canonical printed mark ζ t).pretrimNorm κ ρ s) ≤
      ENNReal.ofReal (4 * (c₁ / cΓ) * x * m) := by
  let K := Sum.elim canonical printed
  have hK : (∑' i, (K i).normAt κ ρ s) ≤ ENNReal.ofReal x := by
    change (∑' i : I ⊕ I, (Sum.elim canonical printed i).normAt κ ρ s) ≤ _
    rw [ENNReal.summable.tsum_sum ENNReal.summable]
    exact hSides
  refine le_trans ?_ (jetKernelTreeMarkedBranchingTerm_sum_pretrimNorm_le G h
    κ ρ s c₁ cΓ Cs ε ζ hA hζ hreserve K mark x m hx hm hK hM hlam hsmall)
  rw [ENNReal.tsum_sigma', ENNReal.tsum_sigma']
  apply ENNReal.tsum_le_tsum
  intro r
  rw [ENNReal.tsum_sigma', ENNReal.tsum_sigma']
  apply ENNReal.tsum_le_tsum
  intro i
  let lift (a : G.branchingDatum h (r + 2) × (Fin (r + 2) → I)) :
      G.branchingDatum h (r + 2) ×
        ((j : Fin (r + 2)) → JetKernelTreeMarkedSlotIndex (I ⊕ I) I i j) :=
    (a.1, fun j => orderedSlotInclusion i j (a.2 j))
  have hlift : Function.Injective lift := by
    intro a b hab
    apply Prod.ext
    · change (lift a).1 = (lift b).1
      exact congrArg Prod.fst hab
    · funext j
      exact orderedSlotInclusion_injective i j (congrFun (congrArg Prod.snd hab) j)
  refine ENNReal.summable.tsum_le_tsum_of_inj lift hlift (fun _ _ => zero_le) ?_
    ENNReal.summable
  intro a
  unfold preparedParentOrderedBranchTerm jetKernelTreeMarkedBranchingTerm
  simp only [lift, K]
  have he : (fun j => jetKernelTreeMarkedSlot (Sum.elim canonical printed) mark i j
      (orderedSlotInclusion i j (a.2 j))) = fun j =>
        if j = i then mark (a.2 j)
        else preparedParentMixedChildren (fun k => canonical (a.2 k))
          (fun k => printed (a.2 k)) i.val j := by
    funext j
    exact orderedSlotInclusion_value canonical printed mark i j a.2
  rw [he]

end TiltedIsing.Impl.RG.Packet3
