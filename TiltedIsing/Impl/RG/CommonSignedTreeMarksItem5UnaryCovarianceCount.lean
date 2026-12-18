-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5PositiveUnaryForward

import Mathlib.Tactic

/-! # Complete color count with a distinguished unary cofactor -/

public section

open Classical
open scoped BigOperators ENNReal

namespace TiltedIsing.Impl.RG.Packet3

/-- A cofactor in an exterior unary column retains both selected residual
indices. For a single child all contracted pairs are residual. -/
abbrev Item5UnaryCofactorColumn (m : ℕ) (A : Item5RemainderSlot → Item5AddressFamily) :=
  Σ o : Item5PositiveUnaryColumnIndex m A, Fin o.1.datum.pairs × Fin o.1.datum.pairs

private theorem unaryCofactor_countedWeight_le (d : JetKernelOneStepCanonicalSelfIndex)
    (m : ℕ) (ζ : ℂ) {b cΓ : ℝ} (hb : 0 < b) :
    ((d.datum.pairs : ENNReal) ^ 2) * item5PositiveUnaryColumnWeight d m ζ b cΓ ≤
      item5PositiveUnaryColumnWeight d m ζ b (4 * cΓ) := by
  let q := d.datum.pairs
  let f := d.1
  let c := d.2.1.val
  have htot := d.datum.total_degree
  simp only [Fin.sum_univ_one] at htot
  change f + 2 = q + q + d.datum.external at htot
  have hr := d.datum.external_eq
  simp only [Fin.sum_univ_one] at hr
  change d.datum.external = f - c at hr
  have hc := Finset.mem_range.mp d.2.1.property
  change c < f + 1 at hc
  have hq : c + 2 = 2 * q := by omega
  have hcount : (q : ℝ) ^ 2 ≤ 2 ^ (2 * q) := by
    rw [Nat.mul_comm 2 q, pow_mul]
    exact pow_le_pow_left₀ (by positivity) (by exact_mod_cast q.lt_two_pow_self.le) _
  let R := (2 : ℝ)⁻¹ ^ m * 4 * (1 / Real.sqrt (2 * ‖ζ‖)) ^ (f - c)
  let L := Real.sqrt cΓ / b
  have hR : 0 ≤ R := by unfold R; positivity
  have hL : 0 ≤ L := by unfold L; positivity
  have hS : Real.sqrt (4 * cΓ) / b = 2 * L := by
    rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4), show Real.sqrt 4 = 2 by norm_num]
    unfold L
    ring
  change (q : ENNReal) ^ 2 * ENNReal.ofReal (R * L ^ (c + 2)) ≤
    ENNReal.ofReal (R * (Real.sqrt (4 * cΓ) / b) ^ (c + 2))
  rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_pow (by positivity), ← ENNReal.ofReal_mul (by positivity),
    hS, mul_pow, hq]
  apply ENNReal.ofReal_le_ofReal
  calc
    _ = R * ((q : ℝ) ^ 2 * L ^ (2 * q)) := by ac_rfl
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right hcount (pow_nonneg hL _)) hR

/-- Sum the entire cofactor-labelled family from an anchor-uniform
predecessor envelope. The two cofactor indices are paid by enlarging the
Gram price in the numerical count, before removing any cutoff. -/
theorem item5_unaryCofactorColumn_env_of_le {m : ℕ}
    {A : Item5RemainderSlot → Item5AddressFamily}
    {row : Pt → (Σ r : Item5RelativeSourceSlot m, (A (r.atAnchor 0)).Ix) → ENNReal}
    {out : Pt → Item5UnaryCofactorColumn m A → ENNReal}
    {cap price : ENNReal} (h : Env row cap)
    (ζ : ℂ) {b cΓ : ℝ} (hb : 0 < b) (hΓ : 0 ≤ cΓ)
    (hreserve : 1 / Real.sqrt (2 * ‖ζ‖) + Real.sqrt (4 * cΓ) / b ≤ 4 / 5)
    (hout : ∀ u (v : Item5UnaryCofactorColumn m A),
      out u v ≤ if v.1.1.datum.mask 0 (v.1.2.2.1 ∘ Fin.cast (v.1.1.datum.length 0)) then
        price * item5PositiveUnaryColumnWeight v.1.1 (m + 1) ζ b cΓ *
          row u v.1.predecessor else 0) :
    Env out (price * ENNReal.ofReal
      ((2 : ℝ)⁻¹ ^ (m + 1) * (4 * jetKernelOneStepSelfConstant * (4 * cΓ) / b ^ 2)) * cap) := by
  obtain ⟨B, hB, hsum⟩ := h
  let W (o : Item5PositiveUnaryColumnIndex m A) :=
    if o.1.datum.mask 0 (o.2.2.1 ∘ Fin.cast (o.1.datum.length 0)) then
      price * item5PositiveUnaryColumnWeight o.1 (m + 1) ζ b cΓ * B o.predecessor else 0
  refine ⟨fun v => W v.1, ?_, ?_⟩
  · intro u v
    refine (hout u v).trans ?_
    dsimp only [W]
    split
    · exact mul_le_mul_right (hB u _) _
    · exact le_rfl
  · rw [ENNReal.tsum_sigma']
    have hmarks (p : ℕ) (y : ENNReal) : (∑' _ : Fin p × Fin p, y) = (p : ENNReal) ^ 2 * y := by
      rw [tsum_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
        nsmul_eq_mul, Nat.cast_mul, ← pow_two]
    have hpoint (o : Item5PositiveUnaryColumnIndex m A) :
        (∑' _ : Fin o.1.datum.pairs × Fin o.1.datum.pairs, W o) ≤
          price * (if o.1.datum.mask 0 (o.2.2.1 ∘ Fin.cast (o.1.datum.length 0)) then
            item5PositiveUnaryColumnWeight o.1 (m + 1) ζ b (4 * cΓ) * B o.predecessor else 0) := by
      rw [hmarks]
      dsimp only [W]
      by_cases hm : o.1.datum.mask 0 (o.2.2.1 ∘ Fin.cast (o.1.datum.length 0))
      · simp only [ite_eq_left hm]
        calc
          _ = price * (((o.1.datum.pairs : ENNReal) ^ 2) *
              item5PositiveUnaryColumnWeight o.1 (m + 1) ζ b cΓ * B o.predecessor) := by ac_rfl
          _ ≤ _ := mul_le_mul_right
            (mul_le_mul_left (unaryCofactor_countedWeight_le o.1 (m + 1) ζ hb) (B o.predecessor))
            price
      · simp only [ite_eq_right hm, mul_zero, le_refl]
    refine (ENNReal.tsum_le_tsum hpoint).trans ?_
    rw [ENNReal.tsum_mul_left, mul_assoc]
    apply mul_le_mul_right
    exact (item5_positiveUnaryColumn_tsum_le B ζ hb (by positivity) hreserve).trans
      (mul_le_mul_right hsum _)

end TiltedIsing.Impl.RG.Packet3
