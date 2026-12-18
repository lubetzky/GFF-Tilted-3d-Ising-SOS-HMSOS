-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.HmsosRgMarkedSupportShape

import Mathlib.Tactic

/-!
# The thin and fat allocations of the HMSOS insertion sum above the marked threshold

See the proof of Lemma 4.12 [`lem:marked-union-envelopes`]; Definition 4.4 [`def:rg-witness`]. Above the marked threshold, with the thin-mass threshold
`δ_β = 4 β^{-1/10}`, the absolute insertion sum is the sum of its thin and fat allocations, both are
nonnegative, the thin allocation is at most `exp(-c₀ β^{3/10} |U|)` (once `ε_rec ≤ c₀ β^{3/10}`), the
fat allocation is at most `exp(ε_rec |U|)`, and both vanish unless `x ∈ S(U)` and
`|U| ≥ max(s, B_β)`.
-/

@[expose] public section
namespace TiltedIsing.Impl.RG

open TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Sos Filter Topology
noncomputable section
open scoped Classical

/-- The thin-mass threshold `δ_β = 4 β^{-1/10}` (the proof of Lemma 4.12 [`lem:marked-union-envelopes`], with the factor 4 securing the
exponent `c₀ β^{3/10}` of the thin envelope for the fixed constant `c₀` of the coefficients). -/
def hmsosRgMarkedDelta (β : ℝ) : ℝ := 4 / Real.rpow β (1 / 10)

theorem hmsosRgMarkedDelta_pos {β : ℝ} (hβ : 0 < β) : 0 < hmsosRgMarkedDelta β := by
  unfold hmsosRgMarkedDelta
  have : 0 < Real.rpow β (1 / 10) := Real.rpow_pos_of_pos hβ _
  positivity

theorem hmsosRgMarkedDelta_le_one {β : ℝ} (hβ : 4 ^ 10 ≤ β) : hmsosRgMarkedDelta β ≤ 1 := by
  have hβ0 : 0 < β := lt_of_lt_of_le (by norm_num) hβ
  unfold hmsosRgMarkedDelta
  have h4 : (4 : ℝ) ≤ Real.rpow β (1 / 10) := by
    have h10 : ((4 : ℝ) ^ 10) ^ (1 / 10 : ℝ) = 4 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
      norm_num
    have := Real.rpow_le_rpow (by positivity : (0 : ℝ) ≤ (4 : ℝ) ^ 10) hβ
      (by norm_num : (0 : ℝ) ≤ 1 / 10)
    rw [h10] at this
    exact this
  have hpos : 0 < Real.rpow β (1 / 10) := Real.rpow_pos_of_pos hβ0 _
  rw [div_le_one hpos]
  exact h4

theorem hmsosRgMarked_thinExponent {β c : ℝ} (hβ : 0 < β) :
    (c * Real.rpow β (2 / 5)) * hmsosRgMarkedDelta β / 2 = 2 * c * Real.rpow β (3 / 10) := by
  unfold hmsosRgMarkedDelta
  have h1 : Real.rpow β (3 / 10) = Real.rpow β (2 / 5) / Real.rpow β (1 / 10) := by
    show β ^ (3 / 10 : ℝ) = β ^ (2 / 5 : ℝ) / β ^ (1 / 10 : ℝ)
    rw [← Real.rpow_sub hβ]; norm_num
  have h2 : 0 < Real.rpow β (1 / 10) := Real.rpow_pos_of_pos hβ _
  rw [h1]
  field_simp
  ring

/-- If no witness is admitted, both allocations vanish. -/
theorem rgMarkedParts_eq_zero_of_outer_empty {T : RGTorusShape} (ct cf : RGTorusPattern T → ℝ)
    (marked : Finset (RGTorusPattern T)) (x : QuotientHexVertex (rgPeriodLattice T.basis))
    (s : ℕ) (δ : ℝ) (U : Finset (RGTorusEdgeOrbit T))
    (h : rgOuterWitnesses marked x s U = ∅) :
    rgMarkedThinPart ct cf marked x s δ U = 0 ∧ rgMarkedFatPart ct cf marked x s δ U = 0 := by
  have hl : rgMarkedLabels marked x s U = ∅ := by
    unfold rgMarkedLabels
    rw [h]
    simp
  simp [rgMarkedThinPart, rgMarkedFatPart, hl]

theorem rgMarkedParts_nonneg {T : RGTorusShape} (ct cf : RGTorusPattern T → ℝ)
    (hct : ∀ P, 0 ≤ ct P) (hcf : ∀ P, 0 ≤ cf P)
    (marked : Finset (RGTorusPattern T)) (x : QuotientHexVertex (rgPeriodLattice T.basis))
    (s : ℕ) (δ : ℝ) (U : Finset (RGTorusEdgeOrbit T)) :
    0 ≤ rgMarkedThinPart ct cf marked x s δ U ∧ 0 ≤ rgMarkedFatPart ct cf marked x s δ U := by
  have hw : ∀ j : RGMarkedLabel T, 0 ≤ rgLabelWeight ct cf j := fun j =>
    mul_nonneg (Finset.prod_nonneg fun p _ => hct p) (Finset.prod_nonneg fun p _ => hcf p)
  exact ⟨Finset.sum_nonneg fun j _ => hw j, Finset.sum_nonneg fun j _ => hw j⟩

/-- Witnesses admitted at `(x, s, U)` force the gate `x ∈ S(U)`, `|U| ≥ max(s, B_β)`. -/
theorem hmsosRg_outer_gate
    (K : Set (ℝ × ℝ)) (hK : CompactPositiveSlopes K) (β : ℝ)
    (T : RGTorusShape) (hT : T ∈ (hmsosRgAdmissible K hK).tori)
    (x : QuotientHexVertex (rgPeriodLattice T.basis)) (s : ℕ)
    (U : Finset (RGTorusEdgeOrbit T)) (W : RGTorusPattern T)
    (hW : W ∈ rgOuterWitnesses (hmsosRgSixClassWitnessFamily K hK β T hT) x s U) :
    x ∈ rgTorusEdgeFamilySupport U ∧ max (s : ℝ) (historyBudget β) ≤ (U.card : ℝ) := by
  obtain ⟨hWm, hWp⟩ := Finset.mem_filter.mp hW
  obtain ⟨hx, hs, hWU⟩ := hWp
  have hsz := hmsosRgSixClassWitnessFamily_size K hK β T hT W hWm
  have hcard : rgTorusPatternSize W ≤ U.card := Finset.card_le_card hWU
  refine ⟨?_, max_le ?_ ?_⟩
  · unfold rgTorusPatternSupport rgTorusEdgeFamilySupport at hx
    unfold rgTorusEdgeFamilySupport
    obtain ⟨e, he, hxe⟩ := Finset.mem_biUnion.mp hx
    exact Finset.mem_biUnion.mpr ⟨e, hWU he, hxe⟩
  · exact_mod_cast hs.trans hcard
  · exact hsz.trans (by exact_mod_cast hcard)

end
end TiltedIsing.Impl.RG
end
