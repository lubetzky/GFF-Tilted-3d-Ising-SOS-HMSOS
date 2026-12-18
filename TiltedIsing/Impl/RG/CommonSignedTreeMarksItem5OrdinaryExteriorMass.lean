-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5OrdinaryPositiveShell

import TiltedIsing.Impl.RG.CommonSignedTreeBoundsKernelJoinedExterior
import Mathlib.Tactic

/-! # Exterior averaging on the ordinary absolute address mass -/

public section

open Classical
open scoped BigOperators ENNReal

namespace TiltedIsing.Impl.RG.Packet3.Item5OrdinaryRow

/-- The exterior permutation at a fixed ordinary anchor recovers its
balanced weight with the single factorial of the exterior average. -/
theorem enorm_exteriorProbe_le (D : KernelChart) (r : Item5OrdinaryRow)
    (π : Equiv.Perm (Fin (r.1 + 1))) :
    ‖(r.slot.exteriorProbe D π).weight‖ₑ ≤ ((r.1 + 1).factorial : ENNReal)⁻¹ := by
  obtain ⟨n, a, x⟩ := r
  simp only [Item5OrdinaryRow.slot, Item5RemainderSlot.exteriorProbe]
  split_ifs
  · have hs : ‖(Equiv.Perm.sign π : ℂ)‖ₑ = 1 := by
      rcases Int.units_eq_one_or (Equiv.Perm.sign π) with h | h <;> simp [h]
    have hp : ‖renormalizedLatticeCharacter
        (jetWordMomentum D.p (a ∘ π)) ((x.val ∘ π) 0)‖ₑ = 1 := by
      simp [← ofReal_norm, renormalizedLatticeCharacter_norm]
    rw [enorm_mul, enorm_mul, hs, hp, mul_one, mul_one, enorm_inv (by exact_mod_cast Nat.factorial_ne_zero (n + 1))]
    simp [enorm]
  · rw [enorm_zero]; exact bot_le

/-- Absolute masses of the ordinary probes preserve the joined norm
after reindexing labels and anchored positions. This works for ENNReal
families, so the earlier recursive coefficients or tags need no signed
reconstruction or additional summability premise. -/
theorem mass_exteriorProbes_le (D : KernelChart) (A : Item5OrdinaryRow → ENNReal)
    (κ b s t : ℝ) :
    mass (fun r => ∑ π : Equiv.Perm (Fin (r.1 + 1)), ‖(r.slot.exteriorProbe D π).weight‖ₑ *
      A ⟨r.1, r.2.1 ∘ π, jetRelativePermute π r.2.2⟩) κ b s t ≤ mass A κ b s t := by
  apply (mass_mono (fun r => Finset.sum_le_sum (fun π _ =>
    mul_le_mul_left (enorm_exteriorProbe_le D r π) _)) κ b s t).trans_eq
  unfold mass
  rw [ENNReal.tsum_sigma', ENNReal.tsum_sigma']
  apply tsum_congr
  intro n
  by_cases hn : n = 0
  · simp [hn]
  · simp only [hn, ite_false]
    let W (u : (Fin (n + 1) → JetLeg) × RGAnchoredPositionTuple n) :=
      weight (⟨n, u⟩ : Item5OrdinaryRow) κ b s t
    let C := ((n + 1).factorial : ENNReal)⁻¹
    let E (π : Equiv.Perm (Fin (n + 1))) :=
      (jetOccurrencePermute (A := JetLeg) π).prodCongr (jetRelativePermute π)
    have hW (u : (Fin (n + 1) → JetLeg) × RGAnchoredPositionTuple n)
        (π : Equiv.Perm (Fin (n + 1))) : W (E π u) = W u := by
      change weight ⟨n, u.1 ∘ π, jetRelativePermute π u.2⟩ κ b s t =
        weight ⟨n, u⟩ κ b s t
      simp only [weight, jetWordOrder_comp, wickSpatialLength_sites_relativePermute]
    change (∑' u, W u * ∑ π, C * A ⟨n, E π u⟩) = ∑' u, W u * A ⟨n, u⟩
    simp_rw [Finset.mul_sum]
    have hswap :
        (∑' u, ∑ π, W u * (C * A ⟨n, E π u⟩)) =
          ∑ π, ∑' u, W u * (C * A ⟨n, E π u⟩) := by
      simpa only [tsum_fintype] using
        (ENNReal.tsum_comm (f := fun u π => W u * (C * A ⟨n, E π u⟩)))
    rw [hswap]
    have hsum (π : Equiv.Perm (Fin (n + 1))) :
        (∑' u, W u * (C * A ⟨n, E π u⟩)) = C * ∑' u, W u * A ⟨n, u⟩ := by
      calc
        _ = ∑' u, C * (W (E π u) * A ⟨n, E π u⟩) := by
          apply tsum_congr
          intro u
          rw [hW]
          ac_rfl
        _ = _ := by
          rw [ENNReal.tsum_mul_left]
          exact congrArg (C * ·) ((E π).tsum_eq (fun u => W u * A ⟨n, u⟩))
    simp_rw [hsum]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul]
    rw [← mul_assoc]
    change ((n + 1).factorial : ENNReal) * ((n + 1).factorial : ENNReal)⁻¹ * _ = _
    rw [ENNReal.mul_inv_cancel (by simp [Nat.factorial_ne_zero]) (by simp), one_mul]

end TiltedIsing.Impl.RG.Packet3.Item5OrdinaryRow
