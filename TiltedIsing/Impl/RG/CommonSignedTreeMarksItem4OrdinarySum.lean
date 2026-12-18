-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem4Transport
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksPencilPrefixSum

import Mathlib.Tactic

/-! # Reassembly of the ordinary addressed action on the joint pencil -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open scoped ENNReal

/-- Ordinary signed reconstruction on the independently varied history and
covariance. The internal prefix-mass obligations concern the actual addressed
families. Their quantitative producers use the two chart estimates. -/
theorem KernelChart.item4RootSum_of_prefixMass
    (D : KernelChart) (V K : JetKernel D.p) (h : ℕ → JetFlowLocalVector × ℂ)
    (dg : ℕ → JetKernelOneStepPairingData D.p) (J : ℕ) (x : Item4Coordinates J)
    {κ b : ℝ} (hκ : 0 < κ) (hb : 1 ≤ b)
    (hValid : ∀ k ≤ J, @JetSamplingKernel.Valid D.sampler D.shell (k + 1)) :
    let u := h + x.history
    let D' := D.item4Rebase h
    let V' := V.add (K.smul x.1.1)
    let g := D'.primitivePencilPair u dg x.1.covariance
    let O (k : ℕ) := D'.pairedRootOut V' u g k
    let s := infraredScale D.shell
    let U₀ := D.rootInput (j := 0) (fun i => u i.val) (D.initialRoots V')
    (∀ k ≤ J, ‖(u k).2‖ ≤ 1 / 96) →
    (∑' i, wickJoinedNormAt (U₀.term i) κ b (s 0)) < ⊤ →
    (∀ k ≤ J, ∃ a c : ℝ, Nonempty (JetKernelTreeShellControl (g k) κ (s k) a c)) →
    (∀ k ≤ J, (∑' i, ((O k).term i).normAt κ b (s (k + 1))) < ⊤) →
    (∀ k ≤ J, (∑' i, wickJoinedNormAt (D.rem (k + 1) ((O k).term i)) κ b (s (k + 1))) < ⊤) →
    let A := D.item4Action V K h dg J x
    let F := D.item4Roots V K h dg J x
    JetKernel.tsum F.term = A ∧
      (∀ n a y, HasSum (fun i => (F.term i).value n a y) (A.value n a y)) ∧
      ∀ n a y, HasSum (fun i => (D.rem (J + 1) (F.term i)).value n a y)
        ((D.rem (J + 1) A).value n a y) := by
  intro u D' V' g O s U₀ hz hInit hShell hMass hR
  have hne (k : ℕ) (hk : k ≤ J) : 1 + (u k).2 ≠ 0 := by
    intro he
    have hz' := hz k hk
    rw [eq_neg_of_add_eq_zero_right he, norm_neg, norm_one] at hz'
    norm_num at hz'
  have hE := D'.primitivePencilRootOut_sum_of_prefixMass V K u dg x.1.1 x.1.covariance J
    hκ hb hz hValid hInit hShell hMass hR J le_rfl
  rw [D.item4Action_eq_rebased V K h dg J x hne,
    D.item4Roots_eq_rebased V K h dg J x hne]
  exact hE

end TiltedIsing.Impl.RG.Packet3
