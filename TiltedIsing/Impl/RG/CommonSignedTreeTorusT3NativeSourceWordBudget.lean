-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceRooted
import Mathlib.Tactic

/-! # From rooted wordwise bounds to the common terminal source disc -/

public section

namespace TiltedIsing.Impl.RG.Packet3

/-- A wordwise bound on each pinned fibre pays the joint source-series
budget when the support cardinality and word growth fit the chosen
radius. Each word is counted once, including those with repeated edges. -/
theorem physicalT3_rootedSourceBudget_of_wordwise
    {E : Finset CoefficientRgEdge} {I : (m : ℕ) → (Fin (m + 1) → E) → Type*}
    {A : Type*} [SeminormedAddCommGroup A] {R b C : ℝ}
    (hR : 0 ≤ R) (hb : 0 ≤ b) (hC : 0 ≤ C)
    (hRadius : (E.card : ℝ) * R * C ≤ 1 / 2)
    (row : PhysicalT3RootedSourceIndex E I → A)
    (hWord : ∀ m w (s : Finset (I m w)), ∑ i ∈ s, ‖row ⟨m, w, i⟩‖ ≤ b * C ^ (m + 1)) :
    PhysicalT3RootedSourceBudget R b row := by
  classical
  let q := (E.card : ℝ) * R * C
  let weight (i : PhysicalT3RootedSourceIndex E I) := R ^ (i.1 + 1) * ‖row i‖
  have hq : 0 ≤ q := by dsimp [q]; positivity
  have hw₀ i : 0 ≤ weight i := mul_nonneg (pow_nonneg hR _) (norm_nonneg _)
  have hWordSum m w : Summable (fun i => weight ⟨m, w, i⟩) ∧
      ∑' i, weight ⟨m, w, i⟩ ≤ R ^ (m + 1) * (b * C ^ (m + 1)) := by
    have h := summable_of_sum_le (fun i : I m w => norm_nonneg (row ⟨m, w, i⟩)) (hWord m w)
    dsimp only [weight]
    refine ⟨h.mul_left (R ^ (m + 1)), ?_⟩
    rw [tsum_mul_left]
    exact mul_le_mul_of_nonneg_left (h.tsum_le_of_sum_le (hWord m w)) (pow_nonneg hR _)
  have hFibre m : Summable (fun w : Σ w : Fin (m + 1) → E, I m w => weight ⟨m, w⟩) :=
    (summable_sigma_of_nonneg (fun i => hw₀ ⟨m, i⟩)).mpr
      ⟨fun w => (hWordSum m w).1, hasSum_fintype _ |>.summable⟩
  let total m := ∑' w : Σ w : Fin (m + 1) → E, I m w, weight ⟨m, w⟩
  have hTotal m : total m ≤ b * q ^ (m + 1) := by
    dsimp only [total]
    rw [(hFibre m).tsum_sigma' (fun w => (hWordSum m w).1), tsum_fintype]
    calc
      _ ≤ ∑ _ : Fin (m + 1) → E, R ^ (m + 1) * (b * C ^ (m + 1)) :=
        Finset.sum_le_sum fun w _ => (hWordSum m w).2
      _ = _ := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
          Fintype.card_coe, nsmul_eq_mul, Nat.cast_pow, q, mul_pow]
        ring
  have hQ : Summable (fun m : ℕ => q ^ (m + 1)) :=
    (summable_nat_add_iff 1).mpr (summable_geometric_of_lt_one hq (lt_of_le_of_lt hRadius (by norm_num)))
  have ht : Summable total := (hQ.mul_left b).of_nonneg_of_le
    (fun _ => tsum_nonneg fun _ => hw₀ _) hTotal
  have hSeries : Summable weight := (summable_sigma_of_nonneg hw₀).mpr ⟨hFibre, ht⟩
  intro s
  refine (hSeries.sum_le_tsum s fun i _ => hw₀ i).trans ?_
  rw [hSeries.tsum_sigma' hFibre]
  refine (ht.tsum_le_tsum hTotal (hQ.mul_left b)).trans ?_
  rw [tsum_mul_left]
  refine mul_le_of_le_one_right hb ((hQ.tsum_le_tsum (fun m =>
    pow_le_pow_left₀ hq hRadius _) ((summable_nat_add_iff 1).mpr
      (summable_geometric_of_lt_one (by norm_num) (by norm_num)))).trans_eq ?_)
  simp only [pow_succ, tsum_mul_right, tsum_geometric_of_lt_one (by norm_num : 0 ≤ (1 / 2 : ℝ))
    (by norm_num : (1 / 2 : ℝ) < 1)]
  norm_num

/-- The pin removes the free translation. A degree-`d` receiving row
pays `N⁻ᵈᐟ²` in the retained field units, leaving a terminal half-power
from the engineering scale. This applies to both positive even
degrees on the four-generator array. -/
theorem physicalT3_rootedTerminalDegree_cost {N s lo : ℝ}
    (hN : 0 < N) (hs : 0 < s) (hlo : 0 < lo) (hStop : lo ≤ N * s) (d : ℕ) :
    N ^ (-(d : ℝ) / 2) * s ^ (1 / 2 - (d : ℝ) / 2) ≤
      lo ^ (-(d : ℝ) / 2) * s ^ (1 / 2 : ℝ) := by
  have hd : -(d : ℝ) / 2 ≤ 0 := by exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (Nat.cast_nonneg _)) (by norm_num)
  have hScale := Real.rpow_le_rpow_of_nonpos hlo hStop hd
  calc
    _ = (N * s) ^ (-(d : ℝ) / 2) * s ^ (1 / 2 : ℝ) := by
      rw [Real.mul_rpow hN.le hs.le, mul_assoc, ← Real.rpow_add hs]
      congr 2
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hScale (by positivity)

end TiltedIsing.Impl.RG.Packet3
