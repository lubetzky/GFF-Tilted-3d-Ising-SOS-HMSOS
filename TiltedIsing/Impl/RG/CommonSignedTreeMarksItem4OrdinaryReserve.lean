-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem4ScaledReserve
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksSinePencilPrefix
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksTaylorPencilPrefix

import TiltedIsing.Impl.RG.JetKernelOneStepF54Sampling
import Mathlib.Tactic

/-! # Pointwise prefix mass at the same weights across the scaled polydisc -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Metric
open scoped ENNReal

/-- The prepared zero-shell covariance and the old-unit positive-shell
covariances of the prescribed centre. -/
@[expose] noncomputable def Item4Pencil.basePair {D : KernelChart} (P : Item4Pencil D) :
    ℕ → JetKernelOneStepPairingData D.p
  | 0 => D.pair (j := 0) (fun i => P.history i.val)
  | k + 1 => D.oldUnitPair (j := k + 1) (fun i => P.history i.val)

private theorem item4_prefix_at_point
    (D : KernelChart) (κ₀ c₁ cΓ M : ℝ)
    (hκ₀ : 0 < κ₀) (hc₁ : 0 < c₁) (hcΓ : 0 < cΓ) (hM : 1 ≤ M) :
    ∃ κ b ε₀ A B : ℝ, 0 < κ ∧ κ ≤ κ₀ ∧ 1 ≤ b ∧ 0 < ε₀ ∧
      ε₀ ≤ 1 / 96 ∧ 0 < A ∧ 0 < B ∧
      ∀ (V : JetKernel D.p) (u : ℕ → JetFlowLocalVector × ℂ)
        (G dG g : ℕ → JetKernelOneStepPairingData D.p) (η : ℕ → ℝ)
        (a : ℕ → ℂ) (J : ℕ) (ε : ℝ), 0 ≤ ε → ε ≤ ε₀ →
        (∀ k ≤ J, 0 < η k ∧ ‖a k‖ ≤ (η k)⁻¹) →
        (∀ k ≤ J, @JetSamplingKernel.Valid D.sampler D.shell (k + 1)) →
        g 0 = (G 0).perturb (dG 0) (a 0) →
        (∀ k < J, g (k + 1) =
          rescalePairing ((G (k + 1)).perturb (dG (k + 1)) (a (k + 1))) (1 + (u (k + 1)).2)) →
        JetKernelTreeShellControl (G 0) (κ * Real.sqrt (Real.sqrt 2)) (infraredScale D.shell 0) c₁ cΓ →
        JetKernelTreeShellControl (dG 0) (κ * Real.sqrt (Real.sqrt 2)) (infraredScale D.shell 0)
          (η 0 * c₁) (η 0 * cΓ) →
        let U := D.rootInput (j := 0) (fun i => u i.val) (D.initialRoots V)
        (∑' i, wickJoinedNormAt (U.term i) κ b (infraredScale D.shell 0)) ≤ ENNReal.ofReal ε →
        (∀ k < J,
          let s := infraredScale D.shell (k + 1)
          ‖(u (k + 1)).1‖ ≤ ε ∧ ‖(u (k + 1)).2‖ ≤ ε ∧
          match D.loc with
          | .taylor =>
            Nonempty (JetKernelTreeShellControl (G (k + 1)) (κ * Real.sqrt (Real.sqrt 2)) s c₁ cΓ) ∧
            Nonempty (JetKernelTreeShellControl (dG (k + 1)) (κ * Real.sqrt (Real.sqrt 2)) s
              (η (k + 1) * c₁) (η (k + 1) * cΓ))
          | .sine =>
            Nonempty (SineBranchShellControl (G (k + 1)) κ s c₁ cΓ M) ∧
            Nonempty (SineBranchShellControl (dG (k + 1)) κ s (η (k + 1) * c₁) (η (k + 1) * cΓ) M)) →
        ∀ j ≤ J,
          let O := D.pairedRootOut V u g j
          let t := infraredScale D.shell (j + 1)
          let loc : ENNReal := if j = 0 then 0 else D.preparedLocalMass (j := j) (fun i => u i.val) κ b t
          (∑' i, wickJoinedNormAt (D.rem (j + 1) (O.term i)) κ b t) ≤ ENNReal.ofReal (A * ε) ∧
          (∑' i, (O.term i).normAt κ b t) ≤ loc + ENNReal.ofReal (B * ε) := by
  cases hl : D.loc with
  | taylor =>
    obtain ⟨κ, b, ε₀, A, B, hκ, hk, hb, hε₀, hcap, hA, hB, hmass⟩ :=
      D.taylorPairedRemainder_uniform_of_preparedEndpoint hl κ₀ c₁ cΓ 1 hκ₀ hc₁ hcΓ zero_lt_one
    refine ⟨κ, b, ε₀, A, B, hκ, hk, hb, hε₀, hcap, hA, hB, ?_⟩
    intro V u G dG g η a J ε hε he hdisc hv h0 hs S T U hU hstep
    apply hmass V u G dG g η a J ε hε he hdisc hv h0 hs S T (by simpa only [one_mul] using hU)
    intro k hk'
    obtain ⟨hL, hR, hS, hT⟩ := hstep k hk'
    exact ⟨hS, hT,
      fun w => (norm_le_pi_norm _ w).trans ((norm_fst_le _).trans hL),
      fun w e => (norm_le_pi_norm _ e).trans ((norm_le_pi_norm _ w).trans
        ((norm_fst_le _).trans ((norm_snd_le _).trans hL))),
      (norm_snd_le _).trans ((norm_snd_le _).trans hL), hR⟩
  | sine =>
    obtain ⟨κ, b, ε₀, A, B, hκ, hk, hb, hε₀, hcap, hA, hB, hmass⟩ :=
      D.sinePairedRemainder_uniform_of_preparedEndpoint hl κ₀ c₁ cΓ M 1 hκ₀ hc₁ hcΓ hM zero_lt_one
    refine ⟨κ, b, ε₀, A, B, hκ, hk, hb, hε₀, hcap, hA, hB, ?_⟩
    intro V u G dG g η a J ε hε he hdisc hv h0 hs S T U hU hstep
    apply hmass V u G dG g η a J ε hε he hdisc hv h0 hs S T (by simpa only [one_mul] using hU)
    intro k hk'
    obtain ⟨hL, hR, hS, hT⟩ := hstep k hk'
    exact ⟨hS, hT,
      fun w => (norm_le_pi_norm _ w).trans ((norm_fst_le _).trans hL),
      fun w e => (norm_le_pi_norm _ e).trans ((norm_le_pi_norm _ w).trans
        ((norm_fst_le _).trans ((norm_snd_le _).trans hL))),
      (norm_snd_le _).trans ((norm_snd_le _).trans hL), hR⟩

/-- The actual ordinary prefixes on the full endpoint ball have finite
outgoing mass and a uniform joined remainder bound. The raw local carry
is retained as a separate term. The constants and weights precede depth
and all the activities. This is the pointwise mass input for normal
convergence, before constructing a single per-address envelope. -/
theorem KernelChart.item4PointwiseReserve
    (D : KernelChart) (S : AdaptedInfraredCutoffData)
    (hS : D.sampler = jetF54SamplingKernel S) (hSh : D.shell = S.shell)
    (κ₀ c₁ cΓ M r : ℝ) (hκ₀ : 0 < κ₀) (hc₁ : 0 < c₁) (hcΓ : 0 < cΓ)
    (hM : 1 ≤ M) (_hr : 0 < r) (hr₁ : r ≤ 1) :
    ∃ κ b ε₀ A B : ℝ, 0 < κ ∧ κ ≤ κ₀ ∧ 1 ≤ b ∧ 0 < ε₀ ∧ 0 < A ∧ 0 < B ∧
      ∀ (P : Item4Pencil D) (δ : ℝ) (J : ℕ) (Q : JetKernelTreeNormParameters),
        0 ≤ δ → δ ≤ P.activity → P.activity ≤ ε₀ →
        κ ≤ Q.κ → b ≤ Q.ρ → Q.s = infraredScale D.shell 0 →
        wickJoinedNormAt P.V κ b (infraredScale D.shell 0) ≤ ENNReal.ofReal δ →
        (P.history 0).2 = 0 → 1 + P.ratio ≠ 0 → (∀ k ≤ J, 0 < P.relativeActivity k) →
        JetKernelTreeShellControl (P.basePair 0) (κ * Real.sqrt (Real.sqrt 2)) (infraredScale D.shell 0) c₁ cΓ →
        JetKernelTreeShellControl (P.covarianceDirection 0) (κ * Real.sqrt (Real.sqrt 2)) (infraredScale D.shell 0)
          (P.relativeActivity 0 * c₁) (P.relativeActivity 0 * cΓ) →
        (∀ k < J,
          let s := infraredScale D.shell (k + 1)
          let η := P.relativeActivity (k + 1)
          let G := P.basePair (k + 1)
          let dG := P.covarianceDirection (k + 1)
          ‖(P.history (k + 1)).1‖ ≤ P.activity ∧ ‖(P.history (k + 1)).2‖ ≤ P.activity ∧
          match D.loc with
          | .taylor =>
            Nonempty (JetKernelTreeShellControl G (κ * Real.sqrt (Real.sqrt 2)) s c₁ cΓ) ∧
            Nonempty (JetKernelTreeShellControl dG (κ * Real.sqrt (Real.sqrt 2)) s (η * c₁) (η * cΓ))
          | .sine =>
            Nonempty (SineBranchShellControl G κ s c₁ cΓ M) ∧
            Nonempty (SineBranchShellControl dG κ s (η * c₁) (η * cΓ) M)) →
        ∀ x ∈ ball (0 : Item4EndpointCoordinates D.p Q J) r, ∀ j ≤ J,
          let a := x.pencil P.activity P.relativeActivity P.ratio
          let u := P.history + a.history
          let g := D.item4Pair P.history u P.covarianceDirection a.1.covariance
          let O := D.pairedRootOut (P.V.add (x.endpoint.smul (P.activity : ℂ))) u g j
          let t := infraredScale D.shell (j + 1)
          let loc : ENNReal := if j = 0 then 0 else D.preparedLocalMass (j := j) (fun i => u i.val) κ b t
          (∑' i, wickJoinedNormAt (D.rem (j + 1) (O.term i)) κ b t) ≤ ENNReal.ofReal (A * P.activity) ∧
          (∑' i, (O.term i).normAt κ b t) ≤ loc + ENNReal.ofReal (B * P.activity) := by
  obtain ⟨κ, b, ε₁, A, B, hκ, hk, hb, hε₁, hcap, hA, hB, hmass⟩ :=
    item4_prefix_at_point D κ₀ c₁ cΓ M hκ₀ hc₁ hcΓ hM
  obtain ⟨C, hC, hInput⟩ := Item4Pencil.firstInputMass_of_endpointBudget (D := D) ⟨κ, hκ⟩ b hb
  let K := 2 * max 1 C
  have hK : 0 < K := mul_pos (by norm_num) (zero_lt_one.trans_le (le_max_left _ _))
  refine ⟨κ, b, ε₁ / K, A * K, B * K, hκ, hk, hb, div_pos hε₁ hK, mul_pos hA hK, mul_pos hB hK, ?_⟩
  intro P δ J Q hδ hδε hε hκQ hbQ hs hV h₀ hRef hη S₀ T₀ hstep x hx j hj a u g O t loc
  let v := P.V.add (x.endpoint.smul (P.activity : ℂ))
  let e := K * P.activity
  have ha : 0 ≤ P.activity := hδ.trans hδε
  have he : 0 ≤ e := mul_nonneg hK.le ha
  have hε' : e ≤ ε₁ :=
    (mul_comm K P.activity).trans_le ((le_div_iff₀ hK).mp hε)
  have hK₂ : 2 ≤ K := by
    exact (mul_one (2 : ℝ)).symm.trans_le (mul_le_mul_of_nonneg_left (le_max_left _ _) (by norm_num))
  have hcap' : (1 + r) * P.activity ≤ e :=
    mul_le_mul_of_nonneg_right ((by linarith : 1 + r ≤ 2).trans hK₂) ha
  have hh : ∀ k < J, ‖(P.history (k + 1)).1‖ ≤ P.activity ∧ ‖(P.history (k + 1)).2‖ ≤ P.activity :=
    fun k hk' => ⟨(hstep k hk').1, (hstep k hk').2.1⟩
  have hBall := P.scaledBall_of_admissible r hr₁ ha (hcap'.trans (hε'.trans hcap)) hη h₀ hRef hh x hx
  have hv (k : ℕ) (_ : k ≤ J) : @JetSamplingKernel.Valid D.sampler D.shell (k + 1) := by
    rw [hS, hSh]
    exact jetF54SamplingKernel_valid S (k + 1)
  have hInput' := hInput P δ hδ ha hκQ hbQ hs hV h₀ x
  have hxnorm : ‖x‖ < r := by simpa only [mem_ball, dist_zero_right] using hx
  have hd : x.endpointNorm ≤ 1 := (norm_fst_le x).trans (hxnorm.le.trans hr₁)
  have hInit : (∑' i, wickJoinedNormAt ((D.rootInput (j := 0) (fun i => u i.val)
        (D.initialRoots v)).term i) κ b (infraredScale D.shell 0)) ≤ ENNReal.ofReal e := by
    refine hInput'.trans (ENNReal.ofReal_le_ofReal ?_)
    calc
      _ ≤ C * (P.activity + P.activity * 1) :=
        mul_le_mul_of_nonneg_left (add_le_add hδε (mul_le_mul_of_nonneg_left hd ha)) hC.le
      _ = (2 * C) * P.activity := by ring
      _ ≤ e := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (le_max_right _ _) (by norm_num)) ha
  have hresult := hmass v u P.basePair P.covarianceDirection g P.relativeActivity a.1.covariance J e
    he hε' (fun k hk' => ⟨hη k hk', (hBall.2.2.1 k hk').1⟩) hv rfl
    (fun _ _ => rfl) S₀ T₀ hInit (fun k hk' =>
      ⟨((hBall.2.2.2 k hk').1.trans hcap'), ((hBall.2.2.2 k hk').2.trans hcap'),
        (hstep k hk').2.2⟩) j hj
  simpa only [e, mul_assoc] using hresult

end TiltedIsing.Impl.RG.Packet3
