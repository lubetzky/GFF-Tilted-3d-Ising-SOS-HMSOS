-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.SelectedTorusReceivingGroupedMass

/-! # Reusing the engineering price as the next cut's variation envelope -/

public section

open scoped ENNReal

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract

open TiltedIsing.Impl.Reference Packet7R1

/-- Dividing out the fixed engineering factor turns a common outgoing
word price into the next step's raw variation envelope. The source
weight and allocation factorial enter only when the cut budget is read.
The same conversion applies to every variation table covered by the price. -/
theorem finiteWindowVariationEnvelope_of_engineeringPrice
    (ρ : ℝ) (hρ : 0 < ρ) (j : ℕ) (e : PlaneInputIndex → ℝ≥0∞)
    (he : (∑' q, e q) < ⊤) :
    let R := ((2 : ℝ)^j)⁻¹
    let c (q : PlaneInputIndex) := ENNReal.ofReal
      (ρ^q.1 * (Real.sqrt R)^q.1 *
        R^(ordinaryJetOrder (selectedPlaneDirections ∘ q.2.2.1) + q.2.1) / R^2)
    ∃ M : PlaneInputIndex → ℝ≥0∞,
      (∀ q, M q < ⊤) ∧
      (∀ δ : ℝ, 0 ≤ δ → ∀ q, Even q.1 ∧ 0 < q.1 ∧ q.2.1 ≤ 2 →
        envelopeActivity ρ δ j M q =
          ENNReal.ofReal (δ^q.2.1 / q.2.1.factorial) * e q) ∧
      ∀ v : PlaneInputIndex → ℝ≥0∞, (∀ q, c q * v q ≤ e q) → ∀ q, v q ≤ M q := by
  intro R c
  have hR : 0 < R := inv_pos.mpr (pow_pos zero_lt_two _)
  have hc (q) : c q ≠ 0 := (ENNReal.ofReal_pos.mpr (by positivity)).ne'
  have hcTop (q) : c q ≠ ⊤ := ENNReal.ofReal_ne_top
  let M (q : PlaneInputIndex) := (c q)⁻¹ * e q
  have hCancel (q) : (c q)⁻¹ * c q = 1 := ENNReal.inv_mul_cancel (hc q) (hcTop q)
  refine ⟨M, fun q => ENNReal.mul_lt_top (ENNReal.inv_lt_top.mpr (pos_iff_ne_zero.mpr (hc q)))
    ((ENNReal.le_tsum q).trans_lt he), ?_, ?_⟩
  · rintro δ hδ ⟨f,m,β,χ⟩ hq
    let q : PlaneInputIndex := ⟨f,m,β,χ⟩
    let d := ENNReal.ofReal (δ^m / m.factorial)
    let K := ordinaryJetOrder (selectedPlaneDirections ∘ β)
    have hWeight : ENNReal.ofReal ((ρ * Real.sqrt R)^f * R^(K+m) / R^2 * δ^m / m.factorial) =
        d * c q := by
      rw [← ENNReal.ofReal_mul (by positivity)]
      congr 1
      dsimp only [c, q]
      rw [mul_pow]
      ring
    change (if Even f ∧ 0 < f ∧ m ≤ 2 then
      ENNReal.ofReal ((ρ * Real.sqrt R)^f * R^(K+m) / R^2 * δ^m / m.factorial) * M q
      else 0) = d * e q
    rw [if_pos hq, hWeight, mul_assoc]
    change d * (c q * ((c q)⁻¹ * e q)) = d * e q
    rw [← mul_assoc (c q), mul_comm (c q), hCancel, one_mul]
  · intro v hv q
    have h := mul_le_mul' (le_refl (c q)⁻¹) (hv q)
    rwa [← mul_assoc, hCancel, one_mul] at h

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract
