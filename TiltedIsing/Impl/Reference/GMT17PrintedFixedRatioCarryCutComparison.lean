-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PrintedFixedRatioCarryCutFastTransport
import TiltedIsing.Impl.Reference.GMT17NativePreparedParentCarryMemory
import Mathlib.Tactic

/-! # Uniform summation of the signed inherited-carry cuts -/

public section

namespace TiltedIsing.Impl.Reference.GMT17Printed

open GMT17NativeShell TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Packet3

private theorem carryCutMemory_shiftedSum_le (d : ℕ) :
    (∑ b ∈ Finset.range d, radius (b + 2) * memory (3 / 4) (d + 1) (b + 2)) ≤
      (1 - (1 / 2 : ℝ) / ((2 : ℝ) ^ (-(3 / 4 : ℝ))))⁻¹ * memory (3 / 4) (d + 1) 0 := by
  let W (k : ℕ) := if k = 0 then 0 else memory (3 / 4) (d + 1) k * radius k
  have hW (k : ℕ) : 0 ≤ W k := by
    unfold W
    split_ifs
    · exact le_rfl
    · unfold memory radius
      positivity
  have hShift (b : ℕ) : radius (b + 2) * memory (3 / 4) (d + 1) (b + 2) = W (b + 2) := by
    simp [W, mul_comm]
  simp_rw [hShift]
  have hinj : Set.InjOn (fun b : ℕ => b + 2) ↑(Finset.range d) :=
    fun _ _ _ _ h => Nat.add_right_cancel h
  rw [← Finset.sum_image hinj]
  refine (Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun k _ _ => hW k)).trans
    (preparedParentCarryMemory_le (d + 1))
  intro k hk
  obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hk
  exact Finset.mem_range.mpr (by have := Finset.mem_range.mp hb; omega)

private theorem carryCut_telescope_le (d : ℕ) (f : ℕ → ℂ) (X : ℝ) (hX : 0 ≤ X)
    (h : ∀ b < d, ‖f (b + 2) - f (b + 3)‖ ≤
      X * (radius (b + 2) * memory (3 / 4) (d + 1) (b + 2))) :
    ‖f 2 - f (d + 2)‖ ≤
      X * ((1 - (1 / 2 : ℝ) / ((2 : ℝ) ^ (-(3 / 4 : ℝ))))⁻¹ * memory (3 / 4) (d + 1) 0) := by
  have he : (∑ b ∈ Finset.range d, (f (b + 2) - f (b + 3))) = f 2 - f (d + 2) := by
    simpa only [Nat.add_assoc, show (1 + 2 : ℕ) = 3 by rfl, Nat.zero_add] using
      (Finset.sum_range_sub' (fun b => f (b + 2)) d)
  rw [← he]
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum (fun b hb => h b (Finset.mem_range.mp hb))).trans ?_)
  rw [← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left (carryCutMemory_shiftedSum_le d) hX

/-- At a fixed auxiliary datum choose the activity radius and constants
before the member and depth. The summed signed change over all negative
inherited carry cuts has separate slope and raw-quartic bounds and
retains three-quarter memory. -/
theorem printedFixedRatioCarryCut_fastReadout_comparison_uniform (E : InfraredShellData) :
    ∃ ε A Q : ℝ, 0 < ε ∧ 0 < A ∧ 0 < Q ∧
      ∀ (D : InfraredShellData) (η : ℝ), 0 ≤ η → η ≤ ε →
      ∀ (a : ℝ) (w z : ℕ → ℝ), |a| ≤ η →
        (∀ k, |w k| ≤ η) → (∀ k, |z k| ≤ 1 / 96) →
      ∀ d : ℕ,
        let P := printedFixedRatioCarryCutFastReadout D a w z 2 d
        let C := printedFixedRatioCarryCutFastReadout D a w z (d + 2) d
        (∀ ω i, ‖P.slope ω i - C.slope ω i‖ ≤ A * η * memory (3 / 4) (d + 1) 0) ∧
          ‖P.quartic - C.quartic‖ ≤ Q * η ^ 2 * memory (3 / 4) (d + 1) 0 := by
  obtain ⟨ε, A, Q, hε, hA, hQ, H⟩ := printedFixedRatioCarryCut_fastReadout_sub_le E
  let c := (1 - (1 / 2 : ℝ) / ((2 : ℝ) ^ (-(3 / 4 : ℝ))))⁻¹
  have hc : 0 < c := by
    have h : (1 / 2 : ℝ) < (2 : ℝ) ^ (-(3 / 4 : ℝ)) := by
      have hx : (1 / 2 : ℝ) = (2 : ℝ)^(-(1 : ℝ)) := by
        rw [Real.rpow_neg (by norm_num), Real.rpow_one]
        norm_num
      rw [hx]
      exact Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (by norm_num)
    exact inv_pos.mpr (sub_pos.mpr ((div_lt_one (by positivity)).mpr h))
  refine ⟨ε, A * c, Q * c, hε, mul_pos hA hc, mul_pos hQ hc, ?_⟩
  intro D η hη hηε a w z ha hw hz d P C
  let R (k : ℕ) := printedFixedRatioCarryCutFastReadout E a w z k d
  have hAt (b : ℕ) (hb : b < d) :
      (∀ ω i, ‖(R (b + 2)).slope ω i - (R (b + 3)).slope ω i‖ ≤
        (A * η) * (radius (b + 2) * memory (3 / 4) (d + 1) (b + 2))) ∧
      ‖(R (b + 2)).quartic - (R (b + 3)).quartic‖ ≤
        (Q * η ^ 2) * (radius (b + 2) * memory (3 / 4) (d + 1) (b + 2)) := by
    let n := d - (b + 1)
    have hd : b + 1 + n = d := Nat.add_sub_of_le (by omega)
    have hl : b + 2 + n = d + 1 := by dsimp only [n]; omega
    have Hb := H η hη hηε a w z ha hw hz b n
    obtain ⟨hC, hP⟩ := printedFixedRatioCarryCutFastReadout_sides E a w z b n
    dsimp only at Hb
    rw [hC, hP, hd, hl] at Hb
    exact Hb
  have hP : P.slope = (R 2).slope ∧ P.quartic = (R 2).quartic :=
    printedFixedRatioCarryCutFastReadout_eq D E a w z 2 d
  have hC : C.slope = (R (d + 2)).slope ∧ C.quartic = (R (d + 2)).quartic :=
    printedFixedRatioCarryCutFastReadout_eq D E a w z (d + 2) d
  constructor
  · intro ω i
    rw [hP.1, hC.1]
    have Hs := carryCut_telescope_le d (fun k => (R k).slope ω i) (A * η) (by positivity)
      (fun b hb => (hAt b hb).1 ω i)
    exact Hs.trans_eq (by dsimp only [c]; ring)
  · rw [hP.2, hC.2]
    have Hq := carryCut_telescope_le d (fun k => (R k).quartic) (Q * η ^ 2) (by positivity)
      (fun b hb => (hAt b hb).2)
    exact Hq.trans_eq (by dsimp only [c]; ring)

end TiltedIsing.Impl.Reference.GMT17Printed
