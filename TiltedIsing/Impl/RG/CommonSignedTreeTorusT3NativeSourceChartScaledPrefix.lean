-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceMarkedChart
import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceChartScaledWinding
import Mathlib.Tactic

/-! # Sourced chart induction with a decaying incoming source cost -/

public section

namespace TiltedIsing.Impl.RG

/-- The stopped induction permits growth in the absolute chart
error when the incoming source cost absorbs the same factor. The state
predicate can carry the actual polynomial readout and scalar guards. -/
theorem exists_sourcedChartPrefix_of_scaledStopStep
    (lo c c' : ℝ) (hlo : 0 < lo) (hc' : 0 < c') (hcc' : c' < c) :
    ∃ K ≥ 0, ∀ (Γ : AddSubgroup (ℤ × ℤ)) (D : InfraredShellData) (N B R : ℝ)
      (hB : 0 ≤ B) (hR : 0 ≤ R)
      (plane : ℕ → SourcedJetChart Γ) (seed : SourcedJetChart Γ) (J : ℕ)
      (bulkCost sourceCost : ℕ → ℝ) (Good : ℕ → SourcedJetChart Γ → Prop),
    let growth (j : ℕ) := (7 / 3 : ℝ) ^ j
    let decay (rate : ℝ) (j : ℕ) := Real.exp (-rate * Real.sqrt (N * infraredScale D j))
    (∀ j ≤ J, lo ≤ N * infraredScale D j) →
    (∀ j ≤ J, 0 ≤ sourceCost j ∧ sourceCost j * growth j ≤ R ∧
      bulkCost j + sourceCost j * ‖plane j‖ + R * (B * K) ≤ 1) →
    Good 0 seed → ‖seed - plane 0‖ ≤ B * decay c 0 →
    (∀ j < J, ∀ v, Good j v → bulkCost j + sourceCost j * max ‖v‖ ‖plane j‖ ≤ 1 →
      ∃ w, Good (j + 1) w ∧
        ‖w - plane (j + 1)‖ ≤ 8 * ‖v - plane j‖ + growth (j + 1) * (B * decay c (j + 1))) →
    ∃ u : ℕ → SourcedJetChart Γ, u 0 = seed ∧ ∀ j ≤ J,
      Good j (u j) ∧ bulkCost j + sourceCost j * max ‖u j‖ ‖plane j‖ ≤ 1 ∧
      ‖u j - plane j‖ ≤ growth j * (B * K * decay c' j) := by
  obtain ⟨K, hK, hWinding⟩ := sourcedChartHistory_scaledFiniteSize_le_of_step lo c c' hlo hc' hcc'
  refine ⟨K, hK, ?_⟩
  intro Γ D N B R hB hR plane seed J bulkCost sourceCost Good growth decay hscale hReserve hSeed hInit hStep
  let err (u : ℕ → SourcedJetChart Γ) (k : ℕ) := ‖u k - plane k‖
  let Step (u : ℕ → SourcedJetChart Γ) (k : ℕ) :=
    err u (k + 1) ≤ 8 * err u k + growth (k + 1) * (B * decay c (k + 1))
  have budget (u : ℕ → SourcedJetChart Γ) (j : ℕ) (hj : j ≤ J)
      (h₀ : u 0 = seed) (hSteps : ∀ k < j, Step u k) :
      bulkCost j + sourceCost j * max ‖u j‖ ‖plane j‖ ≤ 1 ∧
      err u j ≤ growth j * (B * K * decay c' j) := by
    have hZero : err u 0 ≤ B * decay c 0 := by simpa only [err, h₀] using hInit
    have hClose := hWinding D N B hB (err u) j (fun _ => norm_nonneg _) hZero hSteps j le_rfl (hscale j hj)
    have hExp : decay c' j ≤ 1 :=
      Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hc'.le) (Real.sqrt_nonneg _))
    have hg : 0 ≤ growth j := pow_nonneg (by norm_num : (0 : ℝ) ≤ 7 / 3) _
    have hNear : err u j ≤ growth j * (B * K) := hClose.trans
      (mul_le_mul_of_nonneg_left (mul_le_of_le_one_right (mul_nonneg hB hK) hExp) hg)
    have hNorm : max ‖u j‖ ‖plane j‖ ≤ ‖plane j‖ + growth j * (B * K) := by
      refine max_le ?_ (le_add_of_nonneg_right (mul_nonneg hg (mul_nonneg hB hK)))
      have h := norm_add_le (u j - plane j) (plane j)
      rw [sub_add_cancel, add_comm ‖u j - plane j‖] at h
      exact h.trans (add_le_add le_rfl hNear)
    obtain ⟨hCost, hCostR, hRes⟩ := hReserve j hj
    refine ⟨(add_le_add le_rfl (mul_le_mul_of_nonneg_left hNorm hCost)).trans ?_, hClose⟩
    rw [mul_add, ← add_assoc, ← mul_assoc]
    exact (add_le_add le_rfl (mul_le_mul_of_nonneg_right hCostR (mul_nonneg hB hK))).trans hRes
  have hPrefix (j : ℕ) (hj : j ≤ J) :
      ∃ u : ℕ → SourcedJetChart Γ, u 0 = seed ∧ (∀ k ≤ j, Good k (u k)) ∧ ∀ k < j, Step u k := by
    induction j with
    | zero =>
      exact ⟨fun _ => seed, rfl, (fun k hk => Nat.eq_zero_of_le_zero hk ▸ hSeed),
        fun k hk => (Nat.not_lt_zero k hk).elim⟩
    | succ j ih =>
      obtain ⟨u, h₀, hu, huStep⟩ := ih (Nat.le_of_succ_le hj)
      have hCap := (budget u j (Nat.le_of_succ_le hj) h₀ huStep).1
      obtain ⟨w, hw, hClose⟩ := hStep j (Nat.lt_of_succ_le hj) (u j) (hu j le_rfl) hCap
      let U k := if k = j + 1 then w else u k
      have hOld (k : ℕ) (hk : k ≤ j) : U k = u k := ite_eq_right (by omega)
      have hNew : U (j + 1) = w := ite_eq_left rfl
      refine ⟨U, (hOld 0 (Nat.zero_le j)).trans h₀, ?_, ?_⟩
      · intro k hk
        obtain hk | rfl := lt_or_eq_of_le hk
        · rw [hOld k (Nat.le_of_lt_succ hk)]
          exact hu k (Nat.le_of_lt_succ hk)
        · rwa [hNew]
      · intro k hk
        have hkle : k ≤ j := Nat.le_of_lt_succ hk
        unfold Step err
        rw [hOld k hkle]
        obtain hlt | rfl := lt_or_eq_of_le hkle
        · rw [hOld (k + 1) (Nat.succ_le_of_lt hlt)]
          exact huStep k hlt
        · rwa [hNew]
  obtain ⟨u, h₀, hu, huStep⟩ := hPrefix J le_rfl
  exact ⟨u, h₀, fun j hj => ⟨hu j hj, budget u j hj h₀ (fun k hk => huStep k (hk.trans_le hj))⟩⟩

end TiltedIsing.Impl.RG
