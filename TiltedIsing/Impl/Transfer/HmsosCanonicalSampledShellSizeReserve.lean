-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.HmsosCanonicalSampledShellStopRecurrence
import TiltedIsing.Impl.Transfer.HmsosCanonicalSampledShellReserve
import Mathlib.Tactic

/-! # Close the marked bootstrap at an already fixed sampled stop -/

public section

namespace TiltedIsing.Impl.Transfer

open RG

/-- The half-power winding bound is small uniformly in the shell index
as the torus-size product grows. The weight pays the inverse square root
of the shell scale in the estimate of the exponential (Lemma 5.36 [`lem:finite-size-source-kernels`]). -/
theorem hmsosSampledShell_halfPower_le_size {c R : ℝ}
    (hc : 0 < c) (hR : 0 < R) (j : ℕ) :
    dyadicSourceTerm (1 / 2) c R j ≤ (c * Real.sqrt R)⁻¹ := by
  have hScale : 0 < dyadicScale j := Real.exp_pos _
  have hWeight : dyadicWeight (1 / 2) j = Real.sqrt (dyadicScale j) := by
    rw [Real.sqrt_eq_rpow, dyadicWeight_eq_rpow, dyadicScale_eq_rpow, ← Real.rpow_mul zero_le_two]
    congr 1
    ring
  have hSqrt := Real.sqrt_pos.2 hScale
  let u := c * Real.sqrt (dyadicScale j) * Real.sqrt R
  have hu : 0 < u := mul_pos (mul_pos hc hSqrt) (Real.sqrt_pos.2 hR)
  have hexp : Real.exp (-u) ≤ u⁻¹ := by
    rw [Real.exp_neg]
    exact inv_anti₀ hu ((le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp u))
  have hCancel : Real.sqrt (dyadicScale j) * u⁻¹ = (c * Real.sqrt R)⁻¹ := by
    dsimp only [u]
    rw [show c * Real.sqrt (dyadicScale j) * Real.sqrt R =
      Real.sqrt (dyadicScale j) * (c * Real.sqrt R) by ring]
    rw [mul_inv, ← mul_assoc, mul_inv_cancel₀ hSqrt.ne', one_mul]
  unfold dyadicSourceTerm
  rw [hWeight, Real.sqrt_mul hScale.le, ← mul_assoc, ← hCancel]
  exact mul_le_mul_of_nonneg_left (by simpa only [u, neg_mul] using hexp) hSqrt.le

/-- The stopped marked recurrence at any fixed positive geometric floor.
The half-power factor can be used to close the smallness induction by
increasing the torus-size cutoff, keeping the normalization stop fixed.
The size bound may depend on the receiving mass constants
(Lemma 5.36 [`lem:finite-size-source-kernels`]; the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]). -/
theorem hmsosSampledShell_stoppedReserve_of_sizeAndSmallStep
    (lo b c c' B η : ℝ) (hlo : 0 < lo) (hc' : 0 < c') (hcc' : c' < c)
    (hB : 0 ≤ B) (hη : 0 < η) (p : ℕ) :
    ∃ R₀ C : ℝ, 0 < R₀ ∧ 0 < C ∧
      ∀ (D : InfraredShellData) (N : ℝ) (hN : 0 ≤ N) (J : ℕ) (e : ℕ → ℝ),
      let R := N * D.dStar.val
      R₀ ≤ R → lo ≤ N * infraredScale D (J + 1) →
      (∀ j ≤ J, 0 ≤ e j) →
      e 0 ≤ B * dyadicSourceTerm (3 / 4) c R 0 →
      (∀ k < J, e k ≤ η →
        e (k + 1) ≤ Real.exp (b * Real.log 2) * e k +
          B * dyadicSourceTerm (3 / 4) c R (k + 1)) →
      ∀ j ≤ J, e j ≤ η ∧
        ((j : ℝ) + 1) ^ p * e j ≤ B * C * dyadicSourceTerm (1 / 2) c' R j := by
  obtain ⟨C, hC, hrec⟩ :=
    hmsosSampledShell_halfPower_of_markedRecurrence lo b c c' hlo hc' hcc' p
  let q := (B * C + 1) / (c' * η)
  have hq : 0 < q := by dsimp only [q]; positivity
  refine ⟨q ^ 2, C, by positivity, hC, ?_⟩
  intro D N hN J e R hSize hStop hnn hseed hstep j
  have hR : 0 < R := (sq_pos_of_pos hq).trans_le hSize
  have hqR : q ≤ Real.sqrt R := by
    simpa only [Real.sqrt_sq hq.le] using Real.sqrt_le_sqrt hSize
  have hReserve : B * C ≤ η * (c' * Real.sqrt R) := by
    calc
      B * C ≤ B * C + 1 := le_add_of_nonneg_right zero_le_one
      _ = (c' * η) * q := by
        rw [mul_comm (c' * η) q, div_mul_cancel₀ _ (mul_pos hc' hη).ne']
      _ ≤ (c' * η) * Real.sqrt R := mul_le_mul_of_nonneg_left hqR (by positivity)
      _ = _ := by ring
  have hsmall (k : ℕ) : B * C * dyadicSourceTerm (1 / 2) c' R k ≤ η := by
    refine (mul_le_mul_of_nonneg_left (hmsosSampledShell_halfPower_le_size hc' hR k)
      (mul_nonneg hB hC.le)).trans ?_
    rw [← div_eq_mul_inv]
    exact (div_le_iff₀ (mul_pos hc' (Real.sqrt_pos.2 hR))).2 hReserve
  induction j using Nat.strong_induction_on with
  | h j ih =>
    intro hj
    have hf := hmsosSampledShell_floor_of_stop D hN hStop (hj.trans (Nat.le_succ _))
    have hbound := hrec R B e hB hseed j (hnn j hj)
      (fun k hk => hstep k (hk.trans_le hj) (ih k hk (hk.le.trans hj)).1) hf
    have hp : 1 ≤ ((j : ℝ) + 1) ^ p := one_le_pow₀
      (le_add_of_nonneg_left (Nat.cast_nonneg j))
    exact ⟨((le_mul_of_one_le_left (hnn j hj) hp).trans hbound).trans (hsmall j), hbound⟩

/-- Include the vacuum-shell contribution in the marked recurrence at a
fixed geometric stop. Both injections are evaluated at the successor
shell. A support-dependent size cutoff can pay for the loss
(the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]). -/
theorem hmsosSampledShell_stoppedReserve_of_sizeAndVacuumAndMarkedStep
    (lo b c c' B₀ B₁ L η : ℝ) (hlo : 0 < lo) (hc' : 0 < c') (hcc' : c' < c)
    (hB₀ : 0 ≤ B₀) (hB₁ : 0 ≤ B₁) (hL : 0 ≤ L) (hη : 0 < η) (p : ℕ) :
    ∃ R₀ C : ℝ, 0 < R₀ ∧ 0 < C ∧
      ∀ (D : InfraredShellData) (N : ℝ) (hN : 0 ≤ N) (J : ℕ) (vacuum marked : ℕ → ℝ),
        let R := N * D.dStar.val
        R₀ ≤ R → lo ≤ N * infraredScale D (J + 1) →
        (∀ j ≤ J, 0 ≤ marked j) →
        (∀ j < J, vacuum j ≤ B₀ * Real.exp (-c * Real.sqrt (dyadicScale j * R))) →
        marked 0 ≤ B₁ * dyadicSourceTerm (3 / 4) c R 0 →
        (∀ k < J, marked k ≤ η →
          marked (k + 1) ≤ Real.exp (b * Real.log 2) * marked k +
            L * dyadicWeight (3 / 4) (k + 1) * vacuum k +
            B₁ * dyadicSourceTerm (3 / 4) c R (k + 1)) →
        ∀ j ≤ J, marked j ≤ η ∧
          ((j : ℝ) + 1) ^ p * marked j ≤ C * dyadicSourceTerm (1 / 2) c' R j := by
  let B := L * B₀ + B₁ + 1
  have hB : 0 < B := add_pos_of_nonneg_of_pos (add_nonneg (mul_nonneg hL hB₀) hB₁) zero_lt_one
  obtain ⟨R₀, C, hR₀, hC, hreserve⟩ :=
    hmsosSampledShell_stoppedReserve_of_sizeAndSmallStep lo b c c' B η hlo hc' hcc' hB.le hη p
  refine ⟨R₀, B * C, hR₀, mul_pos hB hC, ?_⟩
  intro D N hN J vacuum marked R hSize hStop hnn hvac hseed hstep
  have hTerm (k : ℕ) : 0 ≤ dyadicSourceTerm (3 / 4) c R k := by
    unfold dyadicSourceTerm dyadicWeight
    positivity
  refine hreserve D N hN J marked hSize hStop hnn
    (hseed.trans (mul_le_mul_of_nonneg_right ?_ (hTerm 0))) ?_
  · dsimp only [B]
    linarith only [mul_nonneg hL hB₀]
  intro k hk hsmall
  have hscale : dyadicScale (k + 1) * R ≤ dyadicScale k * R := by
    apply mul_le_mul_of_nonneg_right _ (mul_nonneg hN D.dStar.property.le)
    unfold dyadicScale
    apply Real.exp_le_exp.mpr
    push_cast
    nlinarith only [Real.log_nonneg (show (1 : ℝ) ≤ 2 by norm_num)]
  have hExp : Real.exp (-c * Real.sqrt (dyadicScale k * R)) ≤
      Real.exp (-c * Real.sqrt (dyadicScale (k + 1) * R)) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left (Real.sqrt_le_sqrt hscale)
      (neg_nonpos.mpr (hc'.le.trans hcc'.le)))
  have hCarry : L * dyadicWeight (3 / 4) (k + 1) * vacuum k ≤
      L * B₀ * dyadicSourceTerm (3 / 4) c R (k + 1) := by
    calc
      _ ≤ L * dyadicWeight (3 / 4) (k + 1) *
          (B₀ * Real.exp (-c * Real.sqrt (dyadicScale (k + 1) * R))) :=
        mul_le_mul_of_nonneg_left ((hvac k hk).trans (mul_le_mul_of_nonneg_left hExp hB₀))
          (mul_nonneg hL (Real.exp_pos _).le)
      _ = _ := by unfold dyadicSourceTerm; ring
  refine (hstep k hk hsmall).trans ?_
  rw [add_assoc]
  exact add_le_add le_rfl ((add_le_add hCarry le_rfl).trans (by
    rw [← add_mul]
    exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (hTerm _)))

end TiltedIsing.Impl.Transfer

end
