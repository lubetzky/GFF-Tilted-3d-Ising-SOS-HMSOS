-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5PositiveShellMass

import Mathlib.Tactic

/-! # Restrict the joined occurrence mass to the singleton bilinear -/

public section

open scoped ENNReal

namespace TiltedIsing.Impl.RG.Packet3

/-- The singleton zero-jet bilinear at an arbitrary physical source
edge is a slice of the actual source-pinned sum. Its degree weight is
exactly (b^2/2), and there is no scale factor at this engineering
dimension. The bound applies to either signed-family absolute mass
before observation, including an old row multiplied by a ratio mark. -/
theorem item5SourceAddressMassAtPin_bilinear_le (A : Item5RemainderSlot → ENNReal)
    (κ b s t : ℝ) (hκ : 0 ≤ κ) (hb : 0 ≤ b)
    (e : CoefficientRgEdge) (a : Fin 2 → Fin 4) :
    ENNReal.ofReal (b ^ 2 / 2) *
      (∑' x : Fin 2 → Pt, A ⟨[e], 2, fun i => (a i, JetMultiIndex.zero), fun i => x i + anchor e⟩) ≤
      item5SourceAddressMassAtPin A κ b s t 0 (anchor e) := by
  let p : Item5PinnedSources 0 (anchor e) := ⟨fun _ => e, rfl⟩
  let l : Fin 2 → JetLeg := fun i => (a i, JetMultiIndex.zero)
  let shift : (Fin 2 → Pt) ≃ (Fin 2 → Pt) := Equiv.piCongrRight fun _ => Equiv.addRight (anchor e)
  let mass (x : Fin 2 → Pt) := A ⟨[e], 2, l, x⟩
  have hword : List.ofFn p.val = [e] := by rw [List.ofFn_succ]; rfl
  have hjet : jetWordOrder l = 0 := by
    simp [l, jetWordOrder, JetMultiIndex.order, JetMultiIndex.zero]
  have hdim : -engineeringDimension 2 1 = 0 := by norm_num [engineeringDimension]
  change ENNReal.ofReal (b ^ 2 / 2) * (∑' x, mass (shift x)) ≤ _
  rw [shift.tsum_eq mass]
  unfold item5SourceAddressMassAtPin
  refine le_trans ?_ (ENNReal.le_tsum 0)
  refine le_trans ?_ (ENNReal.le_tsum p)
  refine le_trans ?_ (ENNReal.le_tsum l)
  rw [← ENNReal.tsum_mul_left]
  refine ENNReal.tsum_le_tsum fun x => ?_
  have hspace : 1 ≤ Real.exp (κ * wickSpatialLength (wickSpatialSites s (Fin.append x (anchor ∘ p.val)))) :=
    Real.one_le_exp (mul_nonneg hκ ((Real.sqrt_nonneg _).trans (sqrt_diam_le_wickSpatialLength _)))
  simp only [hword, hjet, hdim, Real.rpow_zero, pow_zero, mul_one,
    show (0 + 2 : ℕ).factorial = 2 by decide, Nat.cast_ofNat]
  change ENNReal.ofReal (b ^ 2 / 2) * mass x ≤
    ENNReal.ofReal (b ^ 2 / 2 * Real.exp (κ * wickSpatialLength
      (wickSpatialSites s (Fin.append x (anchor ∘ p.val))))) * mass x
  have hscale : 0 ≤ b ^ 2 / 2 := by positivity
  exact mul_le_mul_left (ENNReal.ofReal_le_ofReal (le_mul_of_one_le_right hscale hspace)) (mass x)

end TiltedIsing.Impl.RG.Packet3
