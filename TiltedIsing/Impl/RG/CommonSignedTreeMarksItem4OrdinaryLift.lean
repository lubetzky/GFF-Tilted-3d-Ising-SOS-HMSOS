-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem4OrdinarySum

import TiltedIsing.Impl.RG.CommonSignedTreeBoundsKernelSineJoinedTrim

/-! # Canonical ordinary lifts on the prescribed pencil

The two signed sums on the recursive addresses take place in the outgoing
Banach space. This is the ordinary reconstruction part of the reserve in
Theorem 5.17 [`thm:conditional-renormalized-trees`]; the proof of Theorem 5.17 [`thm:conditional-renormalized-trees`].
-/

public section

namespace TiltedIsing.Impl.RG.Packet3

open scoped ENNReal

private theorem item4_lift_of_finite_mass {p : Fin 2 → ℝ × ℝ} {I : Type}
    (Q : JetKernelTreeNormParameters) (K : I → JetKernel p)
    (hMass : (∑' i, (K i).normAt Q.κ Q.ρ Q.s) < ⊤) :
    ∃ F : I → JetKernelTreeFullSpace p Q,
      (∀ i, (F i).val = K i) ∧ Summable (fun i => ‖F i‖) ∧
      HasSum F (∑' i, F i) ∧ (∑' i, F i).val = JetKernel.tsum K := by
  let F (i : I) : JetKernelTreeFullSpace p Q := ⟨K i, (ENNReal.le_tsum i).trans_lt hMass⟩
  have hF : Summable (fun i => ‖F i‖) := ENNReal.summable_toReal hMass.ne
  exact ⟨F, fun _ => rfl, hF, hF.of_norm.hasSum,
    jetKernelTreeFullSpace_tsum_val Q F hF⟩

private theorem item4_lift_family_of_coefficientSum {p : Fin 2 → ℝ × ℝ} {I A : Type}
    (Q : JetKernelTreeNormParameters) (e : A ≃ I) (K : I → JetKernel p)
    (B : JetKernel p)
    (hMass : (∑' i, (K i).normAt Q.κ Q.ρ Q.s) < ⊤)
    (hSum : ∀ n a y, HasSum (fun i => (K i).value n a y) (B.value n a y)) :
    ∃ F : A → JetKernelTreeFullSpace p Q,
      (∀ i, (F i).val = K (e i)) ∧ Summable (fun i => ‖F i‖) ∧
      HasSum F (∑' i, F i) ∧ (∑' i, F i).val = B := by
  have hf := (e.tsum_eq (fun i => (K i).normAt Q.κ Q.ρ Q.s)).trans_lt hMass
  obtain ⟨F, hF, hNorm, hFsum, hVal⟩ := item4_lift_of_finite_mass Q (K ∘ e) hf
  refine ⟨F, hF, hNorm, hFsum, hVal.trans ?_⟩
  apply JetKernel.ext_value
  funext n α y
  exact (e.tsum_eq (fun i => (K i).value n α y)).trans (hSum n α y).tsum_eq

/-- Lift the signed pencil series to the outgoing Banach space. The ordinary and
fixed-trim series use the single recursive identification of their ordered
addresses, and sum to the untruncated production action and its fixed trim. -/
theorem KernelChart.item4OrdinaryLift_of_prefixMass (D : KernelChart)
    (V K : JetKernel D.p) (h : ℕ → JetFlowLocalVector × ℂ)
    (dg : ℕ → JetKernelOneStepPairingData D.p) (J : ℕ) (x : Item4Coordinates J)
    (Q : JetKernelTreeNormParameters) (hκ : 0 < Q.κ) (hb : 1 ≤ Q.ρ)
    (hs : Q.s = infraredScale D.shell (J + 1))
    (hValid : ∀ k ≤ J, @JetSamplingKernel.Valid D.sampler D.shell (k + 1)) :
    let u := h + x.history
    let D' := D.item4Rebase h
    let V' := V.add (K.smul x.1.1)
    let g := D'.primitivePencilPair u dg x.1.covariance
    let O (k : ℕ) := D'.pairedRootOut V' u g k
    let s := infraredScale D.shell
    let U₀ := D.rootInput (j := 0) (fun i => u i.val) (D.initialRoots V')
    (∀ k ≤ J, ‖(u k).2‖ ≤ 1 / 96) →
    (∑' i, wickJoinedNormAt (U₀.term i) Q.κ Q.ρ (s 0)) < ⊤ →
    (∀ k ≤ J, ∃ a c : ℝ, Nonempty (JetKernelTreeShellControl (g k) Q.κ (s k) a c)) →
    (∀ k ≤ J, (∑' i, ((O k).term i).normAt Q.κ Q.ρ (s (k + 1))) < ⊤) →
    (∀ k ≤ J, (∑' i, wickJoinedNormAt (D.rem (k + 1) ((O k).term i))
      Q.κ Q.ρ (s (k + 1))) < ⊤) →
    let B := D.item4Action V K h dg J x
    let R := D.item4AddressedOut V' u (D.item4Pair h u dg x.1.covariance) J
    ∃ F T : Item4RootIx J → JetKernelTreeFullSpace D.p Q,
      (∀ i, (F i).val = R.term i ∧ (T i).val = D.rem (J + 1) (R.term i)) ∧
      Summable (fun i => ‖F i‖ + ‖T i‖) ∧
      HasSum F (∑' i, F i) ∧ HasSum T (∑' i, T i) ∧
      (∑' i, F i).val = B ∧ (∑' i, T i).val = D.rem (J + 1) B := by
  intro u D' V' g O s U₀ hz hInit hShell hMass hTrim B R
  let A := D.item4Roots V K h dg J x
  let e := (Equiv.cast (D.item4Roots_ix V K h dg J x)).symm
  have hterm (i : Item4RootIx J) : R.term i = A.term (e i) := rfl
  have hu (k : ℕ) (hk : k ≤ J) : 1 + (u k).2 ≠ 0 := by
    intro he
    have hh := hz k hk
    rw [eq_neg_of_add_eq_zero_right he, norm_neg, norm_one] at hh
    norm_num at hh
  have heq : A = O J := D.item4Roots_eq_rebased V K h dg J x hu
  have hN : (∑' i, (A.term i).normAt Q.κ Q.ρ Q.s) < ⊤ := by
    rw [heq, hs]
    exact hMass J le_rfl
  have hT : (∑' i, (D.rem (J + 1) (A.term i)).normAt Q.κ Q.ρ Q.s) < ⊤ := by
    refine (ENNReal.tsum_le_tsum (fun i => wickNormAt_le_joinedNormAt
      (D.rem (J + 1) (A.term i)) Q.κ Q.ρ Q.s hκ.le Q.scale_pos.le)).trans_lt ?_
    rw [heq, hs]
    exact hTrim J le_rfl
  obtain ⟨_, hB, hR⟩ := D.item4RootSum_of_prefixMass V K h dg J x hκ hb hValid
    hz hInit hShell hMass hTrim
  obtain ⟨F, hF, hFs, hFsum, hFval⟩ := item4_lift_family_of_coefficientSum Q e A.term B hN hB
  obtain ⟨T, hT, hTs, hTsum, hTval⟩ := item4_lift_family_of_coefficientSum Q
    e (D.rem (J + 1) ∘ A.term) (D.rem (J + 1) B) hT hR
  exact ⟨F, T, fun i => ⟨(hF i).trans (hterm i).symm,
    (hT i).trans (congrArg (D.rem (J + 1)) (hterm i).symm)⟩,
    hFs.add hTs, hFsum, hTsum, hFval, hTval⟩

end TiltedIsing.Impl.RG.Packet3
