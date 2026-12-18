-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksSineStep

import TiltedIsing.Impl.RG.JetKernelChosenFlowConstants
import Mathlib.Tactic

/-! # Short memory above a single inserted mark on the sine chart -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open scoped ENNReal BigOperators

/-- Propagate the individual kernel occurrences produced at shell `k`.
Each later level uses the actual ordinary addresses at its own scale,
and applies the fixed trim to each marked term before reinsertion. -/
@[expose] noncomputable def KernelChart.sineMarkedSuffix (D : KernelChart)
    (V : JetKernel D.p) (h : ℕ → JetFlowLocalVector × ℂ) (k : ℕ)
    {I : Type} (K : I → JetKernel D.p) :
    ℕ → (J : Type) × (J → JetKernel D.p)
  | 0 => ⟨I, K⟩
  | n + 1 =>
    let B := D.sineMarkedSuffix V h k K n
    let R := (D.rootOut V h (k + n)).map (D.rem (k + n + 1))
    let H : Hist (k + n + 1) := fun i => h i.val
    ⟨SingleMarkStepIx R.Ix B.1, fun a => D.rem (k + n + 2) (D.sineMarkedStep H R B.2 a)⟩

/-- After its fixed-trim seed has been constructed, a single insertion
has `3/4` memory along the actual sine addresses above its scale.
The proof obtains `7/8` at every propagation step. The threshold is
on the ordinary split input, and the seed may have any finite mass. -/
theorem KernelChart.sineMarkedSuffix_joinedMass_of_seed_and_splitBudget
    (D : KernelChart) (hD : D.loc = .sine) (c₁ cΓ : ℝ) (hc₁ : 0 < c₁) (hcΓ : 0 < cΓ) :
    ∃ cap : ℝ, 0 < cap ∧ ∀ κ : ℝ, 0 < κ → κ ≤ cap →
      ∃ b₀ x₀ : ℝ, 1 ≤ b₀ ∧ 0 < x₀ ∧
        ∀ (b M : ℝ), b₀ ≤ b →
          ∀ (V : JetKernel D.p) (h : ℕ → JetFlowLocalVector × ℂ) (k N : ℕ)
            {I : Type} (K : I → JetKernel D.p) (m : ℝ), 0 ≤ m →
            (∀ i, (K i).IsIrrelevant) →
            (∑' i, wickJoinedNormAt (K i) κ b (infraredScale D.shell (k + 1))) ≤
              ENNReal.ofReal m →
            (∀ n < N,
              let j := k + n
              let s := infraredScale D.shell (j + 1)
              let H : Hist (j + 1) := fun i => h i.val
              let R := (D.rootOut V h j).map (D.rem (j + 1))
              @JetSamplingKernel.Valid D.sampler D.shell (j + 2) ∧
              ‖KernelChart.z H‖ ≤ 1 / 96 ∧
              (∀ i, wickJoinedNormAt (R.term i) κ b s < ⊤) ∧
              ∃ S : SineBranchShellControl (D.oldUnitPair H) κ s c₁ cΓ M,
                (∑' a : Unit ⊕ Unit ⊕ Unit ⊕ R.Ix, ∑ u : sineAddressComponents a,
                  D.sineInputActivity H R a u κ b s S.radius) ≤ ENNReal.ofReal x₀) →
            ∀ n ≤ N, let B := D.sineMarkedSuffix V h k K n
              (∑' i, wickJoinedNormAt (B.2 i) κ b (infraredScale D.shell (k + n + 1))) ≤
                ENNReal.ofReal (m * memory (3 / 4) (k + n) k) := by
  obtain ⟨cap, hcap, hstep⟩ := D.sineMarkedStep_joinedMass_of_splitBudget hD
  refine ⟨cap, hcap, ?_⟩
  intro κ hκ hκcap
  obtain ⟨C, Cₛ, hC, _, hstep⟩ := hstep κ hκ hκcap
  have hJs : 0 < jetKernelOneStepSelfConstant := by
    have h := jetKernelOneStep_le_self_constant 0
    norm_num at h
    linarith
  obtain ⟨b₀, hb₀, hGram, hSelf⟩ :=
    jetFlow_choose_degree (Cₛ / (4 * jetKernelOneStepSelfConstant)) cΓ
  let a : ℝ := (2 : ℝ) ^ (-(15 / 16 : ℝ))
  have hGap : 0 < jetFlowDecay - a := sub_pos.mpr jetSharp_rate_gap
  have hSelf' : Cₛ * (Real.sqrt cΓ / b₀) ^ 2 ≤ (jetFlowDecay - a) / 2 := by
    convert hSelf using 1
    field_simp
  let ratio := c₁ / cΓ
  let T := C * ratio
  have hRatio : 0 < ratio := div_pos hc₁ hcΓ
  have hT : 0 < T := mul_pos hC hRatio
  let x₀ := min (1 / ratio) (((jetFlowDecay - a) / 2) / T)
  have hx₀ : 0 < x₀ := lt_min (by positivity) (div_pos (by positivity) hT)
  refine ⟨b₀, x₀, hb₀, hx₀, ?_⟩
  intro b M hb V h k N I K m hm hI hK hShell n hn
  have hb' : 1 ≤ b := hb₀.trans hb
  have hDegree : Real.sqrt cΓ / b ≤ Real.sqrt cΓ / b₀ :=
    div_le_div_of_nonneg_left (Real.sqrt_nonneg _) (zero_lt_one.trans_le hb₀) hb
  have hSelf'' : Cₛ * (Real.sqrt cΓ / b) ^ 2 ≤ (jetFlowDecay - a) / 2 :=
    le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hDegree _) (by positivity)) hSelf'
  have hX : ratio * x₀ ≤ 1 := by
    rw [mul_comm]
    exact (le_div_iff₀ hRatio).mp (min_le_left _ _)
  have hTX : T * x₀ ≤ (jetFlowDecay - a) / 2 := by
    rw [mul_comm]
    exact (le_div_iff₀ hT).mp (min_le_right _ _)
  have hDecay : 0 ≤ jetFlowDecay := Real.rpow_nonneg (by norm_num) _
  have hMass (l : ℕ) (hl : l ≤ N) :
      let B := D.sineMarkedSuffix V h k K l
      (∑' i, wickJoinedNormAt (B.2 i) κ b (infraredScale D.shell (k + l + 1))) ≤
        ENNReal.ofReal (jetFlowDecay ^ l * m) := by
    induction l with
    | zero => simpa only [KernelChart.sineMarkedSuffix, Nat.add_zero, pow_zero, one_mul] using hK
    | succ l ih =>
      obtain ⟨hvalid, hz, hR, S, hF⟩ := hShell l (by omega)
      let B := D.sineMarkedSuffix V h k K l
      let R := (D.rootOut V h (k + l)).map (D.rem (k + l + 1))
      let H : Hist (k + l + 1) := fun i => h i.val
      let ζ := 1 + KernelChart.z H
      have hz' : ‖ζ - 1‖ ≤ 1 / 96 := by simpa only [ζ, add_sub_cancel_left] using hz
      have hRes : 1 / Real.sqrt (2 * ‖ζ‖) + 4 * (Real.sqrt cΓ / b) ≤ 1 := by
        have h := jetSharp_normalization_reserve ζ hz'
        rw [Real.rpow_neg (by positivity)] at h
        rw [one_div, Real.sqrt_eq_rpow]
        linarith
      have hBI (i : B.1) : (B.2 i).IsIrrelevant := by
        cases l with
        | zero => exact hI i
        | succ l => exact D.rem_isIrrelevant _ _
      have hB := ih (by omega)
      have hM := hstep H R B.2 hvalid S hb' hz' hRes hBI hR x₀ _ hx₀.le
        (mul_nonneg (pow_nonneg hDecay _) hm) hX hF hB
      change (∑' i, wickJoinedNormAt (D.rem (k + l + 2) (D.sineMarkedStep H R B.2 i))
        κ b (infraredScale D.shell (k + l + 2))) ≤ _
      refine hM.trans (ENNReal.ofReal_le_ofReal ?_)
      have hcoef : a + Cₛ * (Real.sqrt cΓ / b) ^ 2 + T * x₀ ≤ jetFlowDecay := by linarith
      calc
        _ ≤ jetFlowDecay * (jetFlowDecay ^ l * m) :=
          mul_le_mul_of_nonneg_right hcoef (mul_nonneg (pow_nonneg hDecay _) hm)
        _ = _ := by rw [pow_succ']; ring
  refine (hMass n hn).trans (ENNReal.ofReal_le_ofReal ?_)
  have he : jetFlowDecay ^ n ≤ memory (3 / 4) (k + n) k := by
    unfold jetFlowDecay memory
    rw [Nat.add_sub_cancel_left, ← Real.rpow_mul_natCast (by norm_num : (0 : ℝ) ≤ 2)]
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    have hn' : 0 ≤ (n : ℝ) := Nat.cast_nonneg _
    linarith
  simpa only [mul_comm m] using mul_le_mul_of_nonneg_right he hm

end TiltedIsing.Impl.RG.Packet3
