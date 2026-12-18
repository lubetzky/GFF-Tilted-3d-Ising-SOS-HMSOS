-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17NativePlaneTopBareMoment
import all TiltedIsing.Impl.Reference.GMT17NativePlaneTopBareMoment
public import TiltedIsing.Impl.RG.FirstTreesSupportActivity
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import Mathlib.Tactic

/-! # Positive bare support activity for the plane tree sum

The ordered vertex coefficient retains its exterior factorial. A field
at the root can appear at any slot of that vertex. Summing the possible
root slots costs one linear factor in its degree, covered by the bare
coupling reserve.
-/

@[expose] public section

namespace TiltedIsing.Impl.Reference.GMT17Native

open Classical TiltedIsing.Impl.RG
open scoped ENNReal

/-- One ordered bare vertex with its degree. -/
abbrev PlaneTopBareVertex := Σ k : ℕ, Fin (2 * (k + 1)) → Leg

/-- Forgetting the order of the legs produces the support used by the
labelled tree bound. -/
noncomputable def planeTopBareVertexSupport (V : PlaneTopBareVertex) : Finset Leg :=
  Finset.univ.image V.2

/-- Positive activity of a single ordered vertex after paying field and
spatial reserves. -/
noncomputable def planeTopBareVertexMass (a R : ℝ) (p : ℕ) (V : PlaneTopBareVertex) : ℝ≥0∞ :=
  ENNReal.ofReal (R ^ (2 * (V.1 + 1)) * planeBareWordMoment V.2 ^ p * ‖planeBare a V.1 V.2‖)

/-- Sum the positive activities of the words on the same support. -/
noncomputable def planeTopBareSupportActivity (a R : ℝ) (p : ℕ) (S : Finset Leg) : ℝ≥0∞ :=
  firstTreeSupportActivity planeTopBareVertexSupport (planeTopBareVertexMass a R p) S

private theorem planeTopBareVertexMass_degree_pinned_le (R : ℝ) (hR : 0 ≤ R)
    (p : ℕ) (a : ℝ) (hk : |bareCoordinate a| * R ^ 2 / 2 ≤ 1 / 2)
    (k : ℕ) (j : Fin (2 * (k + 1 + 1))) (g : Leg) :
    (∑' v : PlanePinnedWord (2 * (k + 1 + 1)) j g,
      planeTopBareVertexMass a R p ⟨k + 1, v.1⟩) ≤
      ENNReal.ofReal
        (((16 * R ^ 4) * ((k : ℝ) + 3) ^ p * (1 / 2 : ℝ) ^ k) * |bareCoordinate a|) := by
  let f (v : PlanePinnedWord (2 * (k + 1 + 1)) j g) :=
    R ^ (2 * (k + 1 + 1)) * planeBareWordMoment v.1 ^ p * ‖planeBare a (k + 1) v.1‖
  have hf₀ (v) : 0 ≤ f v := by
    dsimp only [f]
    exact mul_nonneg (mul_nonneg (pow_nonneg hR _) (pow_nonneg
      (planeBareWordMoment_nonneg _) _)) (norm_nonneg _)
  have hb := bareWeightedDegree_next_le R hR p a hk k j g
  have hf : Summable f := summable_of_sum_le hf₀ hb
  change (∑' v, ENNReal.ofReal (f v)) ≤ _
  rw [← ENNReal.ofReal_tsum_of_nonneg hf₀ hf]
  exact ENNReal.ofReal_le_ofReal (hf.tsum_le_of_sum_le hb)

private theorem planeTopBareVertexMass_degree_support_le (R : ℝ) (hR : 0 ≤ R)
    (p : ℕ) (a : ℝ) (hk : |bareCoordinate a| * R ^ 2 / 2 ≤ 1 / 2) (k : ℕ) (g : Leg) :
    (∑' v : Fin (2 * (k + 1 + 1)) → Leg,
      if g ∈ planeTopBareVertexSupport ⟨k + 1, v⟩ then
        planeTopBareVertexMass a R p ⟨k + 1, v⟩ else 0) ≤
      ENNReal.ofReal
        (((32 * R ^ 4) * ((k : ℝ) + 3) ^ (p + 1) * (1 / 2 : ℝ) ^ k) * |bareCoordinate a|) := by
  let F (v : Fin (2 * (k + 1 + 1)) → Leg) := planeTopBareVertexMass a R p ⟨k + 1, v⟩
  let H := (((16 * R ^ 4) * ((k : ℝ) + 3) ^ p * (1 / 2 : ℝ) ^ k) * |bareCoordinate a|)
  calc
    _ ≤ ∑' v, ∑ j : Fin (2 * (k + 1 + 1)), if v j = g then F v else 0 := by
      apply ENNReal.tsum_le_tsum
      intro v
      split_ifs with h
      · obtain ⟨j, _, hj⟩ := Finset.mem_image.mp h
        change v j = g at hj
        have hsingle := Finset.single_le_sum (f := fun j => if v j = g then F v else 0)
          (fun _ _ => zero_le) (Finset.mem_univ j)
        rw [ite_eq_left hj] at hsingle
        exact hsingle
      · exact zero_le
    _ = ∑ j : Fin (2 * (k + 1 + 1)), ∑' v : PlanePinnedWord (2 * (k + 1 + 1)) j g, F v.1 := by
      rw [Summable.tsum_finsetSum (fun _ _ => ENNReal.summable)]
      apply Finset.sum_congr rfl
      intro j _
      calc
        _ = ∑' v, ({b | b j = g} : Set (Fin (2 * (k + 1 + 1)) → Leg)).indicator F v := by
          apply tsum_congr
          intro v
          by_cases h : v j = g
          · rw [ite_eq_left h]
            exact (Set.indicator_of_mem (s := {b : Fin (2 * (k + 1 + 1)) → Leg | b j = g}) (a := v) h F).symm
          · rw [ite_eq_right h]
            exact (Set.indicator_of_notMem (s := {b : Fin (2 * (k + 1 + 1)) → Leg | b j = g}) (a := v) h F).symm
        _ = _ := (tsum_subtype {v | v j = g} F).symm
    _ ≤ ∑ _j : Fin (2 * (k + 1 + 1)), ENNReal.ofReal H :=
      Finset.sum_le_sum fun j _ => planeTopBareVertexMass_degree_pinned_le R hR p a hk k j g
    _ ≤ _ := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity)]
      apply ENNReal.ofReal_le_ofReal
      have hn : ((2 * (k + 1 + 1) : ℕ) : ℝ) ≤ 2 * ((k : ℝ) + 3) := by push_cast; linarith
      refine (mul_le_mul_of_nonneg_right hn (by dsimp only [H]; positivity)).trans_eq ?_
      dsimp only [H]
      rw [pow_succ ((k : ℝ) + 3) p]
      ring

private theorem planeTopBareVertexMass_pinned_reindex (a R : ℝ) (p : ℕ) (g : Leg) :
    (∑' S : {S : Finset Leg // g ∈ S}, planeTopBareSupportActivity a R p S.1) =
      ∑' k : ℕ, ∑' v : Fin (2 * (k + 1 + 1)) → Leg,
        if g ∈ planeTopBareVertexSupport ⟨k + 1, v⟩ then
          planeTopBareVertexMass a R p ⟨k + 1, v⟩ else 0 := by
  let F (V : PlaneTopBareVertex) :=
    if g ∈ planeTopBareVertexSupport V then planeTopBareVertexMass a R p V else 0
  let G (k : ℕ) := ∑' w : Fin (2 * (k + 1)) → Leg, F ⟨k, w⟩
  have hz : G 0 = 0 := by simp [G, F, planeTopBareVertexMass, planeBare]
  calc
    _ = ∑' V, F V := by
      simpa only [planeTopBareSupportActivity, mul_one, F] using
        firstTreeSupportActivity_rooted_sum planeTopBareVertexSupport
          (planeTopBareVertexMass a R p) (fun _ => 1) g
    _ = ∑' k, G k := ENNReal.tsum_sigma' F
    _ = G 0 + ∑' k, G (k + 1) := tsum_eq_zero_add' (f := G) ENNReal.summable
    _ = _ := by rw [hz, zero_add]

/-- The positive bare support activity is summable with a root
anywhere in the support. The radius and the constant are uniform in
the position and color of the root. -/
theorem planeTopBareSupportActivity_pinned (R : ℝ) (hR : 1 ≤ R) (p : ℕ) :
    ∃ r B : ℝ, 0 < r ∧ 0 ≤ B ∧ ∀ a : ℝ, |bareCoordinate a| ≤ r → ∀ g : Leg,
      (∑' S : {S : Finset Leg // g ∈ S}, planeTopBareSupportActivity a R p S.1) ≤
        ENNReal.ofReal (B * |bareCoordinate a|) := by
  let M (k : ℕ) := (32 * R ^ 4) * ((k : ℝ) + 3) ^ (p + 1) * (1 / 2 : ℝ) ^ k
  have hM₀ (k) : 0 ≤ M k := by dsimp only [M]; positivity
  have hM : Summable M := by
    have hgeom := summable_pow_mul_geometric_of_norm_lt_one (p + 1)
      (show ‖(1 / 2 : ℝ)‖ < 1 by norm_num)
    have hshift := (summable_nat_add_iff 3).2 hgeom
    refine (hshift.mul_left ((32 * R ^ 4) * 8)).congr fun k => ?_
    simp only [M, Nat.cast_add, Nat.cast_ofNat, pow_add]
    ring
  have hR₀ : 0 < R := zero_lt_one.trans_le hR
  let r := (R ^ 2)⁻¹
  refine ⟨r, ∑' k, M k, by dsimp only [r]; positivity, tsum_nonneg hM₀, fun a ha g => ?_⟩
  have hbase : |bareCoordinate a| * R ^ 2 / 2 ≤ 1 / 2 := by
    have h := mul_le_mul_of_nonneg_right ha (sq_nonneg R)
    rw [show r * R ^ 2 = 1 by dsimp only [r]; field_simp [hR₀.ne']] at h
    linarith
  rw [planeTopBareVertexMass_pinned_reindex]
  calc
    _ ≤ ∑' k, ENNReal.ofReal (M k * |bareCoordinate a|) :=
      ENNReal.tsum_le_tsum fun k => planeTopBareVertexMass_degree_support_le R hR₀.le p a hbase k g
    _ = _ := by
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun k => mul_nonneg (hM₀ k) (abs_nonneg _))
        (hM.mul_right _), hM.tsum_mul_right]

end TiltedIsing.Impl.Reference.GMT17Native
