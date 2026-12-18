-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksPencilRootSum
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksPencilCarry

import Mathlib.Tactic

/-! # Sum the signed pencil prefix on the boundary reserve -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open scoped ENNReal

/-- The bounds on the actual output addresses and the joined fixed
remainders supply all convergence needed for the signed pencil prefix.
Only the first prepared endpoint is specified separately. The positive
inputs are paid by the preceding joined mass and their literal local
insertions. -/
theorem KernelChart.primitivePencilRootOut_sum_of_prefixMass
    (D : KernelChart) (V K : JetKernel D.p) (h : ℕ → JetFlowLocalVector × ℂ)
    (dg : ℕ → JetKernelOneStepPairingData D.p) (u : ℂ) (θ : ℕ → ℂ)
    (J : ℕ) {κ b : ℝ} (hκ : 0 < κ) (hb : 1 ≤ b)
    (hRatio : ∀ j ≤ J, ‖(h j).2‖ ≤ 1 / 96)
    (hValid : ∀ j ≤ J, @JetSamplingKernel.Valid D.sampler D.shell (j + 1)) :
    let V' := V.add (K.smul u)
    let g := D.primitivePencilPair h dg θ
    let O (j : ℕ) := D.pairedRootOut V' h g j
    let s (j : ℕ) := infraredScale D.shell j
    let U₀ := D.rootInput (j := 0) (fun i => h i.val) (D.initialRoots V')
    (∑' i, wickJoinedNormAt (U₀.term i) κ b (s 0)) < ⊤ →
    (∀ j ≤ J, ∃ c₁ cΓ : ℝ, Nonempty (JetKernelTreeShellControl (g j) κ (s j) c₁ cΓ)) →
    (∀ j ≤ J, (∑' a, ((O j).term a).normAt κ b (s (j + 1))) < ⊤) →
    (∀ j ≤ J,
      (∑' a, wickJoinedNormAt (D.rem (j + 1) ((O j).term a)) κ b (s (j + 1))) < ⊤) →
    ∀ j ≤ J,
      let B := D.primitivePencilAction V K h dg u θ j
      JetKernel.tsum (O j).term = B ∧
        (∀ n a x, HasSum (fun i => ((O j).term i).value n a x) (B.value n a x)) ∧
        (∀ n a x, HasSum (fun i => (D.rem (j + 1) ((O j).term i)).value n a x)
          ((D.rem (j + 1) B).value n a x)) := by
  intro V' g O s U₀ hInit hControl hRaw hJoined
  have hs (j : ℕ) : 0 < s j := div_pos D.shell.dStar.property (by positivity)
  have hb₀ : 0 < b := zero_lt_one.trans_le hb
  have hsmall (B : JetKernel D.p) (j : ℕ) :
      B.normAt κ (b / 2) (s j) ≤ B.normAt κ b (s j) := by
    unfold JetKernel.normAt
    apply ENNReal.tsum_le_tsum
    intro n
    apply mul_le_mul_left
    apply ENNReal.ofReal_le_ofReal
    apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg (hs j).le _)
    exact pow_le_pow_left₀ (by positivity) (by linarith) _
  refine D.primitivePencilRootOut_sum_of_finiteMass V K h dg u θ J hκ hb
    (ρ := b / 2) (by positivity) ?_
  intro j hj H sNow t V₁ G U O₁
  refine ⟨hControl j hj, hValid j hj, ?_, ?_, hRaw j hj, ?_⟩
  · cases j with
    | zero =>
      change (∑' a, (U₀.term a).normAt κ (b / 2) (s 0)) < ⊤
      exact (ENNReal.tsum_le_tsum (fun i => (hsmall (U₀.term i) 0).trans
        (wickNormAt_le_joinedNormAt _ _ _ _ hκ.le (hs 0).le))).trans_lt hInit
    | succ j =>
      let R := (O j).map (D.rem (j + 1))
      let H' : Hist (j + 1) := fun i => h i.val
      have hR : (∑' a, wickJoinedNormAt (R.term a) κ b (s (j + 1))) < ⊤ :=
        hJoined j ((Nat.le_succ j).trans hj)
      have hI := D.positivePencil_inputNormMass_le_of_joined H' R hκ.le hb₀.le (hRatio (j + 1) hj)
      have hL := D.preparedLocalMass_lt_top H' (κ := κ) (hs (j + 1)) (show 0 ≤ b / 2 by positivity)
      exact hI.trans_lt (ENNReal.add_lt_top.mpr ⟨hL, hR⟩)
  · exact (ENNReal.tsum_le_tsum (fun i => hsmall ((O j).term i) (j + 1))).trans_lt (hRaw j hj)
  · exact (ENNReal.tsum_le_tsum (fun i =>
      wickNormAt_le_joinedNormAt _ _ _ _ hκ.le (hs (j + 1)).le)).trans_lt (hJoined j hj)

end TiltedIsing.Impl.RG.Packet3
