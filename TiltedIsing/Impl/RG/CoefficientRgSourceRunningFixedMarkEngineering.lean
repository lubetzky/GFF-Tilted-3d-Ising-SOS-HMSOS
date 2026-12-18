-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CoefficientRgSourceRunningOutgoingEngineering
import Mathlib.Tactic

/-! # Scale factors of fixed-source allocations -/

public section

namespace TiltedIsing.Impl.RG

/-- In a fixed-tuple field mass a marked child uses inverse length
`s⁻¹` and an ordinary child uses inverse area `(s²)⁻¹`. The change
to outgoing inverse length at the next half scale leaves one positive
power of `s` for each pinned child after the root. The other power
has already paid for the change of units in that marked child. -/
theorem sourceRGOutgoingFixedMark_halfScale_factor {r q k : ℕ}
    (f e : Fin (r + 1) → ℕ) (hf : (∑ i, f i) = 2 * q + 2 * k)
    (he : (∑ i, e i) = 2 * k) (hle : ∀ i, e i ≤ f i) (hq : r ≤ q)
    (marked : Finset (Fin (r + 1))) (hMarked : marked.Nonempty)
    {ρ s Cgram Cint Cpoint : ℝ} {ζ : ℂ} (hρ : 0 < ρ) (hs : 0 < s)
    (hgram : 0 < Cgram) (hline : 0 < Cint) (hζ : ζ ≠ 0) :
    (ρ ^ (2 * k) * (s / 2) ^ (((2 * k : ℕ) : ℝ) / 2 - 1) *
        ‖ζ⁻¹ ^ k‖ * ‖((r + 1).factorial : ℂ)⁻¹‖ * ((s ^ 2) ^ r)⁻¹) *
      ((Cgram * s) ^ (q - r) *
        ((Cpoint * s ^ 3) ^ (marked.card - 1) * (Cint * s) ^ (r + 1 - marked.card))) =
    (2 * (Cint / Cgram) ^ r / ((r + 1).factorial : ℝ)) *
      ((Cpoint / Cint) * s) ^ (marked.card - 1) *
      (∏ i, (1 / Real.sqrt (2 * ‖ζ‖)) ^ (e i) *
        (Real.sqrt Cgram / ρ) ^ (f i - e i)) *
      ∏ i, (if i ∈ marked then s⁻¹ else (s ^ 2)⁻¹) *
        ρ ^ (f i) * (Real.sqrt s) ^ (f i) := by
  let l := marked.card
  have hl : 0 < l := Finset.card_pos.mpr hMarked
  have hl' : l ≤ r + 1 := by simpa [l] using marked.card_le_univ
  have hsum : l - 1 + (r + 1 - l) = r := by omega
  have hpoint : Cpoint * s ^ 3 = (Cint * s) * ((Cpoint / Cint) * s ^ 2) := by
    field_simp [hline.ne']
  have hLines :
      (Cpoint * s ^ 3) ^ (l - 1) * (Cint * s) ^ (r + 1 - l) =
        (Cint * s) ^ r * (((Cpoint / Cint) * s ^ 2) ^ (l - 1)) := by
    rw [hpoint, mul_pow, mul_right_comm, ← pow_add, hsum]
  have hUnits :
      (∏ i, (if i ∈ marked then s⁻¹ else (s ^ 2)⁻¹) *
        ρ ^ (f i) * (Real.sqrt s) ^ (f i)) =
      s ^ l * ∏ i, (s ^ 2)⁻¹ * ρ ^ (f i) * (Real.sqrt s) ^ (f i) := by
    have hAt (i : Fin (r + 1)) :
        (if i ∈ marked then s⁻¹ else (s ^ 2)⁻¹) =
          (if i ∈ marked then s else 1) * (s ^ 2)⁻¹ := by
      split_ifs
      · field_simp [hs.ne']
      · exact (one_mul _).symm
    simp_rw [hAt, mul_assoc]
    rw [Finset.prod_mul_distrib, Finset.prod_ite, Finset.prod_const_one, mul_one,
      Finset.filter_mem_eq_inter, Finset.univ_inter, Finset.prod_const]
  let p : ℝ := ((2 * k : ℕ) : ℝ) / 2 - 2
  have hExp : (s / 2) ^ (((2 * k : ℕ) : ℝ) / 2 - 1) =
      (s / 2) ^ p * (s / 2) := by
    rw [show (((2 * k : ℕ) : ℝ) / 2 - 1) = p + 1 by dsimp only [p]; ring,
      Real.rpow_add (by positivity : 0 < s / 2), Real.rpow_one]
  have hPower : s * (((Cpoint / Cint) * s ^ 2) ^ (l - 1)) =
      ((Cpoint / Cint) * s) ^ (l - 1) * s ^ l := by
    rw [show Cpoint / Cint * s ^ 2 = (Cpoint / Cint * s) * s by ring, mul_pow, mul_left_comm,
      ← pow_succ', Nat.sub_add_cancel hl]
  rw [hUnits, hExp, show marked.card = l from rfl, hLines]
  calc
    _ = (s / 2) * (((Cpoint / Cint) * s ^ 2) ^ (l - 1)) *
      ((ρ ^ (2 * k) * (s / 2) ^ p * ‖ζ⁻¹ ^ k‖ * ‖((r + 1).factorial : ℂ)⁻¹‖ *
        ((s ^ 2) ^ r)⁻¹) * ((Cgram * s) ^ (q - r) * (Cint * s) ^ r)) := by ring
    _ = _ := by
      dsimp only [p]
      rw [sourceRGOutgoing_halfScale_factor f e hf he hle hq hρ hs hgram hζ,
        show s / 2 * ((Cpoint / Cint * s ^ 2) ^ (l - 1)) =
          (s * ((Cpoint / Cint * s ^ 2) ^ (l - 1))) / 2 by ring, hPower]
      ring

end TiltedIsing.Impl.RG

end
