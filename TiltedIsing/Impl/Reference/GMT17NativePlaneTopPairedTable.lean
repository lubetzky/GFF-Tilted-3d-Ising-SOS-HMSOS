-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17NativePlaneTopTableCorrelation
import TiltedIsing.Impl.Reference.GMT17NativePlaneTopLineRotation
import Mathlib.Tactic

/-! # Reduction of the signed two-cross displacement table

The vertical line is the coordinate exchange of the horizontal line
times (-i). Each vertical product therefore carries a minus sign.
The exchanged vertical table gives the same total as the horizontal
table after this sign is included.
-/

public section

namespace TiltedIsing.Impl.Reference.GMT17Native

private theorem planeTopCorrelationTerm_vertical (d x : Position)
    (hd₁ : d.1 % 2 = 0) (hd₂ : d.2 % 2 = 0) :
    planeTopCorrelationTerm (0, 1) d.swap x.swap =
      -planeTopCorrelationTerm (1, 0) d x := by
  simp only [planeTopCorrelationTerm, Prod.fst_swap, Prod.snd_swap, Prod.mk.injEq]
  by_cases h : x.1 % 2 = 1 ∧ x.2 % 2 = 0
  · have h' : (x - d).1 % 2 = 1 ∧ (x - d).2 % 2 = 0 := by
      simp only [Prod.fst_sub, Prod.snd_sub]
      omega
    rw [ite_eq_left ⟨h.2, h.1⟩, ite_eq_left h, planeTopPhysicalLine_swap_of_horizontal _ h]
    rw [show x.swap - d.swap = (x - d).swap from rfl,
      planeTopPhysicalLine_swap_of_horizontal _ h']
    linear_combination (planeTopPhysicalLine x * planeTopPhysicalLine (x - d)) * Complex.I_sq
  · rw [ite_eq_right (fun h' => h ⟨h'.2, h'.1⟩), ite_eq_right h, neg_zero]

private theorem planeTopCorrelation_vertical (d : Position)
    (hd₁ : d.1 % 2 = 0) (hd₂ : d.2 % 2 = 0) :
    (∑' x, planeTopCorrelationTerm (0, 1) d.swap x) =
      -(∑' x, planeTopCorrelationTerm (1, 0) d x) := by
  rw [← (Equiv.prodComm ℤ ℤ).tsum_eq (planeTopCorrelationTerm (0, 1) d.swap),
    ← tsum_neg]
  exact tsum_congr fun x => planeTopCorrelationTerm_vertical d x hd₁ hd₂

/-- Changing which of the two cross lines supplies the correlation
coordinate translates the parity restriction and negates the offset. -/
theorem planeTopCorrelation_tsum_exchange (p d : Position)
    (hp₁ : 0 ≤ p.1 ∧ p.1 < 2) (hp₂ : 0 ≤ p.2 ∧ p.2 < 2) :
    (∑' x, planeTopCorrelationTerm p d x) =
      ∑' x, planeTopCorrelationTerm ((p.1 - d.1) % 2, (p.2 - d.2) % 2) (-d) x := by
  rw [← (Equiv.addRight d).tsum_eq (planeTopCorrelationTerm p d)]
  apply tsum_congr
  intro x
  change planeTopCorrelationTerm p d (x + d) = _
  have hparity : ((x + d).1 % 2, (x + d).2 % 2) = p ↔
      (x.1 % 2, x.2 % 2) = ((p.1 - d.1) % 2, (p.2 - d.2) % 2) := by
    rcases p with ⟨p₁, p₂⟩
    simp only [Prod.fst_add, Prod.snd_add, Prod.mk.injEq] at *
    omega
  rw [planeTopCorrelationTerm, planeTopCorrelationTerm, if_congr hparity rfl rfl,
    add_sub_cancel_right, sub_neg_eq_add, mul_comm (planeTopPhysicalLine (x + d))]

/-- The signed table with its insertion factor reduces to five
horizontal correlations. The diagonal offsets retain their half
weights. -/
theorem topPairedSignTable_eq_horizontal :
    let H (d : Position) := ∑' x, planeTopCorrelationTerm (1, 0) d x
    (1 / (2 * 16 ^ 2) : ℂ) *
      (topPairedSignTable.map (fun dc =>
        (dc.2 : ℂ) * ∑' x, planeTopCorrelationTerm dc.1.1 dc.1.2 x)).sum =
      (1 / 8 : ℂ) * (-H (0, 0) + H (-2, 0) - H (0, -2) +
        H (-2, 2) / 2 + H (-2, -2) / 2) := by
  have h₀ := planeTopCorrelation_vertical (0, 0) (by decide) (by decide)
  have h₁ := planeTopCorrelation_vertical (-2, 0) (by decide) (by decide)
  have h₂ := planeTopCorrelation_vertical (0, -2) (by decide) (by decide)
  have hp := planeTopCorrelation_vertical (-2, 2) (by decide) (by decide)
  have hm := planeTopCorrelation_vertical (-2, -2) (by decide) (by decide)
  dsimp only
  rw [topPairedSignTable_eq]
  norm_num only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    Int.cast_ofNat, Int.cast_neg, add_zero]
  change (∑' x, planeTopCorrelationTerm (0, 1) (0, 0) x) = _ at h₀
  change (∑' x, planeTopCorrelationTerm (0, 1) (0, -2) x) = _ at h₁
  change (∑' x, planeTopCorrelationTerm (0, 1) (-2, 0) x) = _ at h₂
  change (∑' x, planeTopCorrelationTerm (0, 1) (2, -2) x) = _ at hp
  change (∑' x, planeTopCorrelationTerm (0, 1) (-2, -2) x) = _ at hm
  have hp' := planeTopCorrelation_tsum_exchange (0, 1) (-2, 2)
    (by decide) (by decide)
  change (∑' x, planeTopCorrelationTerm (0, 1) (-2, 2) x) =
    (∑' x, planeTopCorrelationTerm (0, 1) (2, -2) x) at hp'
  rw [h₀, h₁, h₂, hp', hp, hm]
  ring

end TiltedIsing.Impl.Reference.GMT17Native
