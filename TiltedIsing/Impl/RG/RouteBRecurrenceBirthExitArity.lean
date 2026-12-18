-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBRecurrencePastExitDecay

import Mathlib.Tactic

/-! # Arity summation for scalar covariance births -/

public section

open Classical TiltedIsing.Impl.RG.Packet3 TiltedIsing.Impl.Reference.Packet7R1
open scoped BigOperators ENNReal

namespace TiltedIsing.Impl.RG.Weak51

/-- After summing the line and cofactor positions within each colour,
the allocation sum pays for every unsourced child. The anchor owner
is sourced, so using it as the marked index in the arity bound leaves
the ordinary-child count intact. -/
theorem packet9_birthVacuumCovarianceAritySeries_le_observationDecay
    (D : InfraredShellData) (m : ℕ) {lam ratio θ δ K Cmark : ℝ}
    (hlam : 0 ≤ lam) (hr : 0 ≤ ratio) (hθ : 0 ≤ θ) (hθ' : θ ≤ 1)
    (hδ : 0 ≤ δ) (hδ' : δ ≤ 1) (hsmall : lam * δ ≤ 1)
    (hK : 0 ≤ K) (hθm : 2 * θ * (m : ℝ) ≤ 3 / 128) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (J l : ℕ)
      (F : ∀ r, (Fin (m + 1) → Fin (r + 1)) → ENNReal),
    let s := infraredScale D (J + l)
    let active r (owner : Fin (m + 1) → Fin (r + 1)) := Finset.univ.image owner
    let p r (owner : Fin (m + 1) → Fin (r + 1)) :=
      (Finset.univ.filter (fun i : {i : Fin (r + 1) // i ≠ owner 0} => i.val ∈ Set.range owner)).card
    let Cowner r (owner : Fin (m + 1) → Fin (r + 1)) :=
      ENNReal.ofReal (((m + 1).factorial : ℝ)⁻¹ *
        (∏ i, (((item5AllocationSlots owner i).length).factorial : ℝ)) *
        (ratio ^ ((1 - θ) * (p r owner : ℝ)) * s ^ (-(2 * θ * (p r owner : ℝ)))))
    let w := packet9RouteBSubwordWeight D θ J m none * decay (1 / 4) ^ l
    (∀ r owner, ENNReal.ofReal (s ^ (-(2 * θ * (p r owner : ℝ)))) * F r owner ≤
      ENNReal.ofReal (w * K ^ (m + 1) * max 1 Cmark) *
        ENNReal.ofReal (δ ^ (Finset.univ \ active r owner).card)) →
    (∑' r, ∑ owner, Cowner r owner *
      (ENNReal.ofReal (lam ^ r * (1 / 2 : ℝ) ^ r) * F r owner)) ≤
      ENNReal.ofReal (C * (2 : ℝ) ^ (-(1 / 128 : ℝ) * J) * decay (1 / 4) ^ l) := by
  obtain ⟨C, hC, hSeries⟩ :=
    packet9_pastVacuumAritySeries_le_observationDecay (Cmark := Cmark) D m
      hlam hr hθ hθ' hδ hδ' hsmall hK hθm
  refine ⟨C, hC, ?_⟩
  intro J l F s active p Cowner w hF
  let G r (owner : Fin (m + 1) → Fin (r + 1)) k :=
    if k = owner 0 then F r owner else 0
  have hG r (owner : Fin (m + 1) → Fin (r + 1)) k :
      ENNReal.ofReal (s ^ (-(2 * θ * (p r owner : ℝ)))) * G r owner k ≤
      ENNReal.ofReal (w * K ^ (m + 1) * max 1 Cmark) *
        ENNReal.ofReal (δ ^ ((Finset.univ.erase k) \ active r owner).card) := by
    by_cases hk : k = owner 0
    · subst k
      have he : Finset.univ.erase (owner 0) \ active r owner = Finset.univ \ active r owner := by
        ext i
        simp only [Finset.mem_sdiff, Finset.mem_erase, Finset.mem_univ, and_true, true_and]
        exact ⟨And.right, fun hi => ⟨fun h => hi (Finset.mem_image.mpr ⟨0, Finset.mem_univ _, h.symm⟩), hi⟩⟩
      rw [he]
      simpa only [G, ite_eq_left rfl] using hF r owner
    · simp only [G, ite_eq_right hk, mul_zero, zero_le]
  refine le_trans (le_of_eq ?_) (hSeries J l G hG)
  refine tsum_congr fun r => Finset.sum_congr rfl fun owner _ => ?_
  simp [G, Cowner, p, s, mul_ite]

end TiltedIsing.Impl.RG.Weak51
end
