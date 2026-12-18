-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17NativePlaneTopSupportActivity
public import TiltedIsing.Impl.Reference.GMT17NativePlaneTopTreeMoment
public import TiltedIsing.Impl.RG.FirstTreesSupportSeries
import Mathlib.Tactic

/-! # Geometric top-shell bound for the positive support-tree series

The edge reserve is paid by the first moment of the line. The
occurrence-count reserve is paid by the bare contour activities.
The estimate is uniform in the root and in the insertion count.
-/

@[expose] public section

namespace TiltedIsing.Impl.Reference.GMT17Native

open Classical TiltedIsing.Impl TiltedIsing.Impl.RG
open scoped ENNReal

private theorem planeTopBareSupportActivity_exp_le (a R : ℝ) (hR : 0 ≤ R) (p : ℕ)
    (S : Finset Leg) :
    planeTopBareSupportActivity a R p S * rootedTreeExpWeight (ENNReal.ofReal 1) S ≤
      planeTopBareSupportActivity a (R * Real.exp 1) p S := by
  unfold planeTopBareSupportActivity firstTreeSupportActivity
  rw [← ENNReal.tsum_mul_right, firstTreeExpWeight_ofReal 1 zero_le_one, one_mul]
  apply ENNReal.tsum_le_tsum
  intro V
  have hcard : S.card ≤ 2 * (V.1.1 + 1) := by
    have hV : planeTopBareVertexSupport V.1 = S := V.2
    calc
      S.card = (planeTopBareVertexSupport V.1).card := congrArg Finset.card hV.symm
      _ ≤ 2 * (V.1.1 + 1) := by
        unfold planeTopBareVertexSupport
        exact (Finset.card_image_le).trans_eq (by simp)
  have hE : Real.exp (S.card : ℝ) ≤ Real.exp 1 ^ (2 * (V.1.1 + 1)) := by
    rw [← Real.exp_nat_mul]; simp only [mul_one]
    exact Real.exp_le_exp.mpr (by exact_mod_cast hcard)
  unfold planeTopBareVertexMass
  have hp : 0 ≤ R ^ (2 * (V.1.1 + 1)) * planeBareWordMoment V.1.2 ^ p *
      ‖planeBare a V.1.1 V.1.2‖ :=
    mul_nonneg (mul_nonneg (pow_nonneg hR _) (pow_nonneg (planeBareWordMoment_nonneg _) _))
      (norm_nonneg _)
  rw [← ENNReal.ofReal_mul hp, mul_pow]
  apply ENNReal.ofReal_le_ofReal
  exact (mul_le_mul_of_nonneg_left hE hp).trans_eq (by ring)

/-- Fixed-order positive tree mass on plane supports with a declared
root leg and the rooted factorial. -/
noncomputable def planeTopRootedSupportOrder (a R : ℝ) (p : ℕ)
    (M : Position → ℝ) (g : Leg) (s : ℕ) : ℝ≥0∞ :=
  (∑' T : {T : Finset (ForestPair (Fin (s + 1))) // T ∈ wickSpanningTrees},
    ∑' S, firstTreeParentSupportTerm (firstTreeLabelledParent T)
      (planeTopBareSupportActivity a R p)
      (fun x y => ENNReal.ofReal (M (x.1 - y.1) + M (y.1 - x.1))) g S) /
    (s.factorial : ℝ≥0∞)

/-- The positive plane support series has a geometric bound, on one
radius in the bare quartic coordinate. -/
theorem planeTopRootedSupportOrder_geometric (R : ℝ) (hR : 1 ≤ R) (p : ℕ)
    (M : Position → ℝ) (hM : Summable M) (hM₀ : ∀ r, 0 ≤ M r) :
    ∃ r B : ℝ, 0 < r ∧ 0 ≤ B ∧ ∀ a : ℝ, |bareCoordinate a| ≤ r → ∀ g s,
      planeTopRootedSupportOrder a R p M g s ≤
        ENNReal.ofReal (B * |bareCoordinate a| * (1 / 2 : ℝ) ^ s) := by
  have hRe : 1 ≤ R * Real.exp 1 :=
    (Real.one_le_exp zero_le_one).trans (le_mul_of_one_le_left (Real.exp_nonneg _) hR)
  obtain ⟨r₀, B, hr₀, hB, hb⟩ := planeTopBareSupportActivity_pinned (R * Real.exp 1) hRe p
  let G := 8 * (∑' r, M r)
  have hG : 0 ≤ G := mul_nonneg (by norm_num) (tsum_nonneg hM₀)
  let L := 8 * G * B + 1
  have hL : 0 < L := by dsimp only [L]; positivity
  refine ⟨min r₀ L⁻¹, B, lt_min hr₀ (inv_pos.mpr hL), hB, fun a ha g s => ?_⟩
  let δ := B * |bareCoordinate a|
  have hδ : 0 ≤ δ := mul_nonneg hB (abs_nonneg _)
  have hbound : ∀ x, (∑' S : {S : Finset Leg // x ∈ S},
      planeTopBareSupportActivity a R p S.1 * rootedTreeExpWeight (ENNReal.ofReal 1) S.1) ≤
        ENNReal.ofReal δ := fun x =>
    (ENNReal.tsum_le_tsum fun S : {S : Finset Leg // x ∈ S} => planeTopBareSupportActivity_exp_le a R
      (zero_le_one.trans hR) p S.1).trans (hb a (ha.trans (min_le_left ..)) x)
  have hrow : ∀ x : Leg, (∑' y : Leg,
      ENNReal.ofReal (M (x.1 - y.1) + M (y.1 - x.1))) ≤ ENNReal.ofReal G := by
    intro x
    rw [planeTopMomentLine_row_sum M hM hM₀ x]
  have hsmall : 4 * (G * δ) ≤ (1 / 2 : ℝ) := by
    have hv : |bareCoordinate a| * L ≤ 1 := by
      have he := ha.trans (min_le_right ..)
      exact (le_div_iff₀ hL).mp (by simpa only [one_div] using he)
    change |bareCoordinate a| * (8 * G * B + 1) ≤ 1 at hv
    dsimp only [δ]
    nlinarith [abs_nonneg (bareCoordinate a)]
  have h := firstTreeLabelledSupportOrder_bound s (planeTopBareSupportActivity a R p)
    (fun x y => ENNReal.ofReal (M (x.1 - y.1) + M (y.1 - x.1))) 1 zero_lt_one
    (ENNReal.ofReal G) (ENNReal.ofReal δ) hrow hbound g
  change planeTopRootedSupportOrder a R p M g s ≤ _ at h
  refine h.trans ?_
  rw [ENNReal.ofReal_one, div_one, ← ENNReal.ofReal_mul hG, ← ENNReal.ofReal_ofNat,
    ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 4), ← ENNReal.ofReal_pow (by positivity),
    ← ENNReal.ofReal_mul hδ]
  apply ENNReal.ofReal_le_ofReal
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hsmall _) hδ

end TiltedIsing.Impl.Reference.GMT17Native
