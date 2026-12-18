-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.JetKernelOneStepCountedNorm
import Mathlib.Tactic

/-! # Scalar bound for the complete ordinary correction counts -/

public section

namespace TiltedIsing.Impl.RG.Packet3

/-- Bound all connected branching profiles by one geometric series
on the actual ordinary degree masses. The ordinary output budget
can then be chosen using the incoming ordinary norm alone. -/
theorem vacuumPlanar_ordinaryBranchingCount_total_le
    (A : ℕ → ℝ) (hA : ∀ n, 0 ≤ A n) (hAs : Summable A)
    {a τ ratio : ℝ} (ha : 0 ≤ a) (hτ : 0 ≤ τ) (hratio : 0 ≤ ratio)
    (hreserve : a + 4 * τ ≤ 1) :
    let S := ∑' n, A n
    let t := ratio * S / 2
    let row (u : Σ r : ℕ, Fin (r+2) → ℕ) :=
      jetKernelOneStepCountedBranching (fun i => u.2 i + 2) a τ ratio * ∏ i, A (u.2 i)
    t < 1 → Summable row ∧ (∑' u, row u) ≤ 2 * S * t / (1-t) := by
  intro S t row ht
  have hS : 0 ≤ S := tsum_nonneg hA
  have ht₀ : 0 ≤ t := by unfold t; positivity
  have hRow (u : Σ r : ℕ, Fin (r+2) → ℕ) : 0 ≤ row u := by
    unfold row
    exact mul_nonneg (by unfold jetKernelOneStepCountedBranching; positivity)
      (Finset.prod_nonneg fun i _ => hA (u.2 i))
  let A' (n : ℕ) := if n < 2 then 0 else A (n-2)
  have hShift (n : ℕ) : A' (n+2) = A n := by simp [A']
  have hA' : Summable A' := (summable_nat_add_iff 2).mp (hAs.congr (fun n => (hShift n).symm))
  have hTotal : (∑' n, A' n) = S := by
    rw [hA'.tsum_eq_zero_add]
    have hs : Summable (fun n => A' (n+1)) := (summable_nat_add_iff 1).mpr hA'
    rw [hs.tsum_eq_zero_add]
    change A' 0 + (A' 1 + ∑' n, A' (n+2)) = S
    rw [tsum_congr hShift]
    simp [A', S]
  have hFibre (r : ℕ) :
      Summable (fun d => row ⟨r,d⟩) ∧
        (∑' d, row ⟨r,d⟩) ≤ 4 / (((r+2 : ℕ) : ℝ) * (((r+2)-1 : ℕ) : ℝ)) *
          ratio^((r+2)-1) * (1/2 : ℝ)^(r+2) * S^(r+2) := by
    let f (d : Fin (r+2) → ℕ) := fun i => d i + 2
    have hf : Function.Injective f := fun d d' h => funext fun i => Nat.add_right_cancel (congrFun h i)
    have h := jetKernelOneStep_counted_branching_norm
      (s := r+2) (by omega) a τ ratio ha hτ hratio hreserve (fun _ => A')
      (fun _ n => by unfold A'; split_ifs <;> first | exact le_rfl | exact hA _)
      (fun _ => hA')
    let R (d : Fin (r+2) → ℕ) := jetKernelOneStepCountedBranching d a τ ratio * ∏ i, A' (d i)
    have hR : Summable R := h.1
    have hh : ∀ d, 0 ≤ R d := by
      intro d
      unfold R
      have ha' (n : ℕ) : 0 ≤ A' n := by unfold A'; split_ifs <;> first | exact le_rfl | exact hA _
      exact mul_nonneg (by unfold jetKernelOneStepCountedBranching; positivity)
        (Finset.prod_nonneg fun i _ => ha' (d i))
    have hEq (d : Fin (r+2) → ℕ) : R (f d) = row ⟨r,d⟩ := by
      unfold R f row
      simp only [hShift]
    refine ⟨(hR.comp_injective hf).congr hEq, ?_⟩
    have hi := tsum_comp_le_tsum_of_inj hR hh hf
    refine (le_of_eq (tsum_congr (fun d => (hEq d).symm))).trans (hi.trans ?_)
    simpa only [R, hTotal, Finset.prod_const, Finset.card_univ, Fintype.card_fin] using h.2
  have hbound (r : ℕ) : ∑' d, row ⟨r,d⟩ ≤ 2*S*t*t^r := by
    refine (hFibre r).2.trans ?_
    change (4 / (((r+2 : ℕ) : ℝ) * (((r+2)-1 : ℕ) : ℝ)) * ratio^((r+2)-1) *
        (1/2 : ℝ)^(r+2)) * S^(r+2) ≤ _
    have hpos : 1 ≤ (((r+2)-1 : ℕ) : ℝ) := by exact_mod_cast (show 1 ≤ (r+2)-1 by omega)
    have hpos' : 1 ≤ ((r+2 : ℕ) : ℝ) := by exact_mod_cast (show 1 ≤ r+2 by omega)
    have hden : 1 ≤ (((r+2 : ℕ) : ℝ) * (((r+2)-1 : ℕ) : ℝ)) :=
      one_le_mul_of_one_le_of_one_le hpos' hpos
    have h4 : 4 / (((r+2 : ℕ) : ℝ) * (((r+2)-1 : ℕ) : ℝ)) ≤ 4 :=
      div_le_self (by norm_num) hden
    apply (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h4 (pow_nonneg hratio _))
        (by positivity)) (pow_nonneg hS _)).trans_eq
    rw [show r+2-1 = r+1 by omega, pow_succ ratio, pow_add (1/2 : ℝ), pow_add S]
    unfold t
    rw [div_eq_mul_inv, mul_pow, mul_pow]
    ring
  let major (r : ℕ) := 2*S*t*t^r
  have hMajor : Summable major := (summable_geometric_of_lt_one ht₀ ht).mul_left _
  have hM := hMajor.of_nonneg_of_le (fun r => tsum_nonneg (fun d => hRow ⟨r,d⟩)) hbound
  have hR : Summable row := (summable_sigma_of_nonneg hRow).mpr ⟨fun r => (hFibre r).1,hM⟩
  refine ⟨hR, ?_⟩
  rw [hR.tsum_sigma]
  apply (hM.tsum_le_tsum hbound hMajor).trans_eq
  rw [tsum_mul_left, tsum_geometric_of_lt_one ht₀ ht, div_eq_mul_inv]

end TiltedIsing.Impl.RG.Packet3

