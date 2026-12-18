-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBRecurrenceSuccessorAdmissible

import Mathlib.Tactic

/-! # The singleton successor at the common cap reserve -/

public section

open TiltedIsing.Impl.RG.Packet3 TiltedIsing.Impl.Reference.Packet7R1
open scoped ENNReal

namespace TiltedIsing.Impl.RG.Weak51

/-- The zeroth-order cap choices pay the full singleton successor in
either old channel. The fresh singleton channel is zero by definition. -/
theorem packet9RouteB_singletonFees_of_reserve
    {G : KernelChart} {κWide ρ Cend Cz Cs c₁ cΓ M κ τ b ε B₀ E ET S ST : ℝ}
    (hCommon : Item5PrescribedExpansion.Item5CommonPredecessorBounds
      G κWide ρ Cend Cz Cs c₁ cΓ M κ τ b ε B₀ 0 E ET S ST)
    (P Y : Item5PrescribedExpansion G) (J l : ℕ) (F : Item5Cutoff)
    {δ Q B K θ side cap : ℝ} (hδ : 0 ≤ δ) (hδε : δ ≤ ε) (hQ : 0 ≤ Q)
    (hP : P.Admissible κWide (2 * b) ρ Cend Cz Cs c₁ cΓ M δ 0 (J + l + 1))
    (hY : Y.Admissible κWide (2 * b) ρ Cend Cz Cs c₁ cΓ M δ 0 (J + l + 1))
    (hD : P.DifferenceBudget Y κWide (2 * b) ρ c₁ cΓ M 0 Q
      (fun t => Q * decay (1 / 32) ^ t) (J + l + 1))
    (A : Fin 1 → CoefficientRgEdge → ℂ) (hb : 0 ≤ b) (hB : 0 ≤ B) (hK : 0 ≤ K)
    (hS : 0 ≤ S) (hE : 0 ≤ E) (hside : 0 ≤ side) (hcap : 0 ≤ cap)
    (hMass : (∑' e, ‖A 0 e‖ₑ) ≤ ENNReal.ofReal (B * K))
    (hObs : K * infraredScale G.shell J ≤ 2)
    (hSide : B * S ≤ (decay (1 / 4) - decay (3 / 4)) / 8 * side)
    (hCap : B * E *
      (Q * (1 + (1 - decay (3 / 4) / decay (1 / 32))⁻¹) * 2 ^ (1 / 32 : ℝ)) ≤
        (decay (1 / 4) - decay (3 / 4)) / 8 * cap)
    (t : Option ℕ) :
    let fee := ENNReal.ofReal ((decay (1/4) - decay (3/4)) *
      (packet9RouteBSubwordWeight G.shell θ J 0 t * (if t.isNone then cap else side) *
        decay (1/4)^l) / 2)
    packet9RouteBSuccessorOldMass Y P A F κ b τ (J+l) t ≤ fee ∧
      packet9RouteBSuccessorFreshMass Y P A F κ b τ (J+l) t ≤ fee := by
  intro fee
  have hg : 0 ≤ decay (1/4) - decay (3/4) :=
    sub_nonneg.mpr (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num))
  have hfee (x : ℝ) (hx : 0 ≤ x) :
      (decay (1/4) - decay (3/4)) / 8 * x ≤ (decay (1/4) - decay (3/4)) * x / 2 := by
    rw [div_mul_eq_mul_div]
    linarith only [mul_nonneg hg hx]
  constructor
  · simpa only [packet9RouteBSuccessorOldMass, if_pos rfl, if_true, Nat.add_assoc, fee] using
      packet9RouteB_singleton_le_twoCapFee hCommon P Y J l F hδ hδε hQ hP hY hD
        A hb hB hK hS hE hMass hObs (hSide.trans (hfee side hside)) (hCap.trans (hfee cap hcap)) t
  · simp only [packet9RouteBSuccessorFreshMass, true_or, if_true, zero_le]

end TiltedIsing.Impl.RG.Weak51
end
