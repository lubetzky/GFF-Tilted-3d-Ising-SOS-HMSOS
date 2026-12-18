-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksSinePencilStep
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksFirstPencilMass
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksPencilCarry

import TiltedIsing.Impl.RG.JetKernelChosenFlowConstants
import Mathlib.Tactic

/-! # Uniform sine remainder mass on the primitive covariance polydisc -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open scoped ENNReal BigOperators

/-- Uniform ordinary prefix masses for independent primitive pairings and
prescribed locals. The shell-zero pairing is already prepared. Positive-shell
pairings combine the old-unit pencil and the current incoming field units.
The degree and spatial weights are fixed before the varied prefix. -/
theorem KernelChart.sinePairedRemainder_uniform_of_preparedEndpoint
    (D : KernelChart) (hD : D.loc = .sine) (κ₀ c₁ cΓ M P₀ : ℝ)
    (hκ₀ : 0 < κ₀) (hc₁ : 0 < c₁) (hcΓ : 0 < cΓ) (hM : 1 ≤ M) (hP₀ : 0 < P₀) :
    ∃ κ b ε₀ A B : ℝ, 0 < κ ∧ κ ≤ κ₀ ∧ 1 ≤ b ∧ 0 < ε₀ ∧ ε₀ ≤ 1 / 96 ∧ 0 < A ∧ 0 < B ∧
      ∀ (V : JetKernel D.p) (h : ℕ → JetFlowLocalVector × ℂ)
        (gOld dg g : ℕ → JetKernelOneStepPairingData D.p) (d : ℕ → ℝ)
        (θ : ℕ → ℂ) (J : ℕ) (ε : ℝ), 0 ≤ ε → ε ≤ ε₀ →
        (∀ k ≤ J, 0 < d k ∧ ‖θ k‖ ≤ (d k)⁻¹) →
        (∀ k ≤ J, @JetSamplingKernel.Valid D.sampler D.shell (k + 1)) →
        g 0 = (gOld 0).perturb (dg 0) (θ 0) →
        (∀ k < J, g (k + 1) =
          rescalePairing ((gOld (k + 1)).perturb (dg (k + 1)) (θ (k + 1))) (1 + (h (k + 1)).2)) →
        let H₀ : Hist 0 := fun i => h i.val
        let s₀ := infraredScale D.shell 0
        JetKernelTreeShellControl (gOld 0) (κ * Real.sqrt (Real.sqrt 2)) s₀ c₁ cΓ →
        JetKernelTreeShellControl (dg 0) (κ * Real.sqrt (Real.sqrt 2)) s₀ (d 0 * c₁) (d 0 * cΓ) →
        let U₀ := D.rootInput H₀ (D.initialRoots V)
        (∑' i, wickJoinedNormAt (U₀.term i) κ b s₀) ≤ ENNReal.ofReal (P₀ * ε) →
        (∀ j < J,
          let s := infraredScale D.shell (j + 1)
          Nonempty (SineBranchShellControl (gOld (j + 1)) κ s c₁ cΓ M) ∧
          Nonempty (SineBranchShellControl (dg (j + 1)) κ s (d (j + 1) * c₁) (d (j + 1) * cΓ) M) ∧
          (∀ w, ‖(h (j + 1)).1.1 w‖ ≤ ε) ∧
          (∀ w a, ‖(h (j + 1)).1.2.1 w a‖ ≤ ε) ∧
          ‖(h (j + 1)).1.2.2‖ ≤ ε ∧ ‖(h (j + 1)).2‖ ≤ ε) →
        ∀ j ≤ J,
          let O := D.pairedRootOut V h g j
          let t := infraredScale D.shell (j + 1)
          let loc : ENNReal := if j = 0 then 0 else D.preparedLocalMass (j := j) (fun i => h i.val) κ b t
          (∑' i, wickJoinedNormAt (D.rem (j + 1) (O.term i)) κ b t) ≤ ENNReal.ofReal (A * ε) ∧
          (∑' i, (O.term i).normAt κ b t) ≤ loc + ENNReal.ofReal (B * ε) := by
  obtain ⟨cap₀, hc₀, hseed⟩ := D.firstPencil_mass_of_joined
  obtain ⟨cap₁, hc₁', hstep⟩ := D.sinePencilStep_mass_of_splitBudget hD
  let κ := min κ₀ (min cap₀ cap₁)
  have hk : 0 < κ := lt_min hκ₀ (lt_min hc₀ hc₁')
  obtain ⟨C₀, hC₀, hseed⟩ := hseed κ hk ((min_le_right _ _).trans (min_le_left _ _))
  obtain ⟨C, hC, hstep⟩ := hstep κ hk ((min_le_right _ _).trans (min_le_right _ _))
  obtain ⟨b, hb, hgram, hself⟩ := jetFlow_choose_degree (2 * C) (2 * cΓ)
  let c := (2 : ℝ) ^ (-(15 / 16 : ℝ))
  let gap := jetFlowDecay - c
  have hgap : 0 < gap := sub_pos.mpr jetSharp_rate_gap
  let L := 4 * jetKernelOneStepSelfConstant * (Real.sqrt (2 * cΓ) / b) ^ 2
  have hL : 0 ≤ L := by
    have hJ := jetKernelOneStep_le_self_constant 0
    norm_num at hJ
    exact mul_nonneg (by linarith) (sq_nonneg _)
  have hself' : C * L ≤ gap / 4 := by dsimp only [L, gap, c]; linarith only [hself]
  have hdecay : jetFlowDecay ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (by norm_num)
  let P := M * (b ^ 4 * (10 + 2 * ∑ wa : Fin 2 × Fin 2, ‖D.unitJet wa.1 wa.2‖))
  have hP : 0 < P := by dsimp only [P]; positivity
  let A := max (C₀ * P₀) P
  have hA : 0 < A := hP.trans_le (le_max_right _ _)
  let ratio := c₁ / cΓ
  have hratio : 0 < ratio := div_pos hc₁ hcΓ
  let ε₀ := min (1 / 96 : ℝ) (min (1 / (ratio * max P₀ (2 * A))) (gap / (16 * C * ratio * A)))
  have hε₀ : 0 < ε₀ := lt_min (by norm_num) (lt_min (by positivity) (by positivity))
  have hreserve (ζ : ℂ) (hz : ‖ζ - 1‖ ≤ 1 / 96) :
      1 / Real.sqrt (2 * ‖ζ‖) + 4 * (Real.sqrt (2 * cΓ) / b) ≤ 1 := by
    have h := jetSharp_normalization_reserve ζ hz
    rw [Real.rpow_neg (by positivity)] at h
    rw [one_div, Real.sqrt_eq_rpow]
    linarith
  let B := A + (1 + 2 * L) * A + 8 * ratio * A ^ 2
  have hB : 0 < B := by dsimp only [B]; positivity
  refine ⟨κ, b, ε₀, A, B, hk, min_le_left _ _, hb, hε₀, min_le_left _ _, hA, hB, ?_⟩
  intro V h gOld dg g d θ J ε hε hεle hdisc hValid hg₀ hg H₀ s₀ S₀ T₀ U₀ hU₀ hstepData
  have hε₉₆ : ε ≤ 1 / 96 := hεle.trans (min_le_left _ _)
  have hsmall (x : ℝ) (hx : x ≤ max P₀ (2 * A)) : ratio * (x * ε) ≤ 1 := by
    have hpos : 0 < ratio * max P₀ (2 * A) := by positivity
    have h := (le_div_iff₀ hpos).mp ((hεle.trans (min_le_right _ _)).trans (min_le_left _ _))
    calc
      _ = ε * (ratio * x) := by ring
      _ ≤ ε * (ratio * max P₀ (2 * A)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hx hratio.le) hε
      _ ≤ _ := h
  have hforcing : ε * (16 * C * ratio * A) ≤ gap :=
    (le_div_iff₀ (by positivity : 0 < 16 * C * ratio * A)).mp
      ((hεle.trans (min_le_right _ _)).trans (min_le_right _ _))
  let R (j : ℕ) := (D.pairedRootOut V h g j).map (D.rem (j + 1))
  let Y (j : ℕ) := ∑' i, wickJoinedNormAt ((R j).term i) κ b (infraredScale D.shell (j + 1))
  let Z (j : ℕ) :=
    ∑' i, ((D.pairedRootOut V h g j).term i).normAt κ b (infraredScale D.shell (j + 1))
  let localCost (j : ℕ) :=
    if j = 0 then 0 else D.preparedLocalMass (j := j) (fun i => h i.val) κ b
      (infraredScale D.shell (j + 1))
  have hY (j : ℕ) (hj : j ≤ J) :
      Y j ≤ ENNReal.ofReal (A * ε) ∧ Z j ≤ localCost j + ENNReal.ofReal (B * ε) := by
    induction j with
    | zero =>
      obtain ⟨hd, hθ⟩ := hdisc 0 (Nat.zero_le J)
      have hb₀ := hseed U₀ (hValid 0 (Nat.zero_le J)) hb hd S₀ T₀
        (by simpa only [norm_one, mul_one] using hreserve 1 (by norm_num))
        (P₀ * ε) (by positivity) (hsmall P₀ (le_max_left _ _)) hU₀ (θ 0) hθ
      have hc : C₀ * (P₀ * ε) ≤ A * ε := by
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_right (le_max_left _ _) hε
      have hAB : A ≤ B := by
        dsimp only [B]
        linarith [show 0 ≤ (1 + 2 * L) * A by positivity, show 0 ≤ 8 * ratio * A ^ 2 by positivity]
      have hzero : D.pairedRootOut V h g 0 = U₀.contract ((gOld 0).perturb (dg 0) (θ 0)) := by
        change U₀.contract (g 0) = _
        rw [hg₀]
      let out := U₀.contract ((gOld 0).perturb (dg 0) (θ 0))
      let wm (Q : KernelRoots D.p) :=
        ∑' i, wickJoinedNormAt (D.rem 1 (Q.term i)) κ b (infraredScale D.shell 1)
      let nm (Q : KernelRoots D.p) := ∑' i, (Q.term i).normAt κ b (infraredScale D.shell 1)
      have hY₀ : Y 0 = wm out := congrArg wm hzero
      have hZ₀ : Z 0 = nm out := congrArg nm hzero
      rw [hY₀, hZ₀]
      refine ⟨hb₀.2.trans (ENNReal.ofReal_le_ofReal hc), ?_⟩
      have hbase : nm out ≤ ENNReal.ofReal (C₀ * (P₀ * ε)) := hb₀.1
      exact hbase.trans (by
        simp only [localCost, ite_true, zero_add]
        exact ENNReal.ofReal_le_ofReal (hc.trans (mul_le_mul_of_nonneg_right hAB hε)))
    | succ j ih =>
      have hj' : j < J := by omega
      have hYj := (ih hj'.le).1
      let H : Hist (j + 1) := fun i => h i.val
      let s := infraredScale D.shell (j + 1)
      let ζ := 1 + KernelChart.z H
      obtain ⟨⟨S⟩, ⟨T⟩, hν, hv, hlam, hRatio⟩ := hstepData j hj'
      obtain ⟨S', T', hRad, _⟩ := S.exists_sharedRadius T hM
      have hz : ‖KernelChart.z H‖ ≤ 1 / 96 := hRatio.trans hε₉₆
      have hz' : ‖ζ - 1‖ ≤ 1 / 96 := by simpa only [ζ, add_sub_cancel_left] using hz
      have hne : ζ ≠ 0 := by
        intro he
        rw [he] at hz'
        norm_num at hz'
      have hRf i : wickJoinedNormAt ((R j).term i) κ b s < ⊤ :=
        (ENNReal.le_tsum i).trans_lt (hYj.trans_lt ENNReal.ofReal_lt_top)
      have hcost := sineLocalCost_le D b hb (h (j + 1)).1 (h (j + 1)).2 ε
        (hε₉₆.trans (by norm_num)) hν hv hlam hRatio
      have hcostM : M * D.oldUnitWeightedLocalCost b (h (j + 1)).1 (h (j + 1)).2 ≤ P * ε :=
        (mul_le_mul_of_nonneg_left hcost (zero_le_one.trans hM)).trans_eq (mul_assoc _ _ _).symm
      have hq : b ^ 4 * ‖ζ ^ 2 * (H (Fin.last (j + 1))).1.2.2‖ ≤ A * ε := by
        have hq₁ : b ^ 4 * ‖ζ ^ 2 * (H (Fin.last (j + 1))).1.2.2‖ ≤
            D.oldUnitWeightedLocalCost b (h (j + 1)).1 (h (j + 1)).2 := by
          unfold KernelChart.oldUnitWeightedLocalCost
          exact le_add_of_nonneg_left (by positivity)
        exact (hq₁.trans (le_mul_of_one_le_left (le_trans (by positivity) hq₁) hM)).trans
          (hcostM.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hε))
      have hF := D.sineInputActivity_sum_le_of_joined H (R j) κ b S'.radius M
        (zero_lt_one.trans_le hb) S'.radius_nonneg hM S'.radius_le hRf
      have hF' : (∑' a : Unit ⊕ Unit ⊕ Unit ⊕ (R j).Ix, ∑ u : sineAddressComponents a,
          D.sineInputActivity H (R j) a u κ b s S'.radius) ≤ ENNReal.ofReal ((2 * A) * ε) := by
        apply hF.trans
        have hlocal : M * D.oldUnitWeightedLocalCost b (h (j + 1)).1 (h (j + 1)).2 ≤ A * ε :=
          hcostM.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hε)
        change Y j + ENNReal.ofReal _ ≤ _
        refine (add_le_add hYj (ENNReal.ofReal_le_ofReal hlocal)).trans_eq ?_
        rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
        congr 1
        ring
      obtain ⟨hd, hθ⟩ := hdisc (j + 1) hj
      have hnext := hstep H (R j) (hValid (j + 1) hj) hb hd S' T' hRad hz (hreserve ζ hz')
        (fun i => D.rem_isIrrelevant _ _) ((2 * A) * ε) (A * ε) (A * ε)
        (by positivity) (by positivity) (by positivity) (hsmall (2 * A) (le_max_right _ _))
        hYj hq hF' (θ (j + 1)) hθ
      have he : g (j + 1) = rescalePairing ((gOld (j + 1)).perturb (dg (j + 1)) (θ (j + 1))) ζ :=
        hg j hj'
      have hYnext : Y (j + 1) ≤
          ENNReal.ofReal (c * (A * ε) + C * (L * (A * ε + A * ε) + 2 * ratio * ((2 * A) * ε) ^ 2)) := by
        dsimp only [Y, R, KernelRoots.map]
        rw [D.pairedRootOut_succ, he]
        exact hnext.2
      constructor
      · refine hYnext.trans (ENNReal.ofReal_le_ofReal ?_)
        have h1 := mul_le_mul_of_nonneg_right hself' (show 0 ≤ A * ε by positivity)
        have h2 := mul_le_mul_of_nonneg_right hforcing (show 0 ≤ A * ε by positivity)
        have h3 := mul_le_mul_of_nonneg_right hdecay (show 0 ≤ A * ε by positivity)
        dsimp only [gap] at h1 h2
        nlinarith only [h1, h2, h3]
      · let m := L * (A * ε + A * ε) + 2 * ratio * ((2 * A) * ε) ^ 2
        have hm : 0 ≤ m := by dsimp only [m]; positivity
        let U := D.rootInput H ((R j).insert (D.oldLocal H))
        let O := U.contract (g (j + 1))
        let I := JetKernelOneStepCanonicalSelfIndex × U.Ix
        let F := (r : ℕ) × JetKernelOneStepColorDatum (r + 2) × (Fin (r + 2) → U.Ix)
        have hm' : ((∑' i : I, (O.term (.inr (.inl i))).normAt κ b (infraredScale D.shell (j + 2))) +
            ∑' i : F, (O.term (.inr (.inr i))).normAt κ b (infraredScale D.shell (j + 2))) ≤
            ENNReal.ofReal m := by
          dsimp only [I, F, O, U]
          rw [he]
          exact hnext.1
        have hpos := D.positivePencil_normMass_le_of_contractedMass H (R j)
          (g (j + 1)) hk.le (zero_le_one.trans hb) hz (fun i => D.rem_isIrrelevant _ _)
          (A * ε) m (by positivity) hm hYj hm'
        dsimp only [Z]
        rw [D.pairedRootOut_succ]
        simp only [localCost, Nat.succ_ne_zero, ite_false]
        refine hpos.trans (add_le_add_right (ENNReal.ofReal_le_ofReal ?_) _)
        have hex : ε ^ 2 ≤ ε := by
          simpa only [pow_two, one_mul] using mul_le_mul_of_nonneg_right
            (hε₉₆.trans (by norm_num : (1 / 96 : ℝ) ≤ 1)) hε
        have hcle : jetFlowCarryDecay ≤ 1 :=
          Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (by norm_num)
        dsimp only [m, B]
        nlinarith only [mul_le_mul_of_nonneg_right hcle (show 0 ≤ A * ε by positivity),
          mul_le_mul_of_nonneg_left hex (show 0 ≤ 8 * ratio * A ^ 2 by positivity),
          mul_nonneg hA.le hε]
  exact hY

/-- The entire sine prefix stays on one joined reserve throughout the closed
covariance polydisc. The endpoint may vary on the same set as long as its
prepared joined activity stays within the indicated first-shell budget.
The constants precede depth and the relative covariance activities.
See Theorem 5.17 [`thm:conditional-renormalized-trees`]; the proof of Theorem 5.17 [`thm:conditional-renormalized-trees`]. -/
theorem KernelChart.sinePencilRemainder_uniform_of_preparedEndpoint
    (D : KernelChart) (hD : D.loc = .sine) (κ₀ c₁ cΓ M P₀ : ℝ)
    (hκ₀ : 0 < κ₀) (hc₁ : 0 < c₁) (hcΓ : 0 < cΓ) (hM : 1 ≤ M) (hP₀ : 0 < P₀) :
    ∃ κ b ε₀ A B : ℝ, 0 < κ ∧ κ ≤ κ₀ ∧ 1 ≤ b ∧ 0 < ε₀ ∧ 0 < A ∧ 0 < B ∧
      ∀ (V : JetKernel D.p) (h : ℕ → JetFlowLocalVector × ℂ)
        (dg : ℕ → JetKernelOneStepPairingData D.p) (d : ℕ → ℝ)
        (θ : ℕ → ℂ) (J : ℕ) (ε : ℝ), 0 ≤ ε → ε ≤ ε₀ →
        (∀ k ≤ J, 0 < d k ∧ ‖θ k‖ ≤ (d k)⁻¹) →
        (∀ k ≤ J, @JetSamplingKernel.Valid D.sampler D.shell (k + 1)) →
        let H₀ : Hist 0 := fun i => h i.val
        let s₀ := infraredScale D.shell 0
        JetKernelTreeShellControl (D.pair H₀) (κ * Real.sqrt (Real.sqrt 2)) s₀ c₁ cΓ →
        JetKernelTreeShellControl (dg 0) (κ * Real.sqrt (Real.sqrt 2)) s₀ (d 0 * c₁) (d 0 * cΓ) →
        let U₀ := D.rootInput H₀ (D.initialRoots V)
        (∑' i, wickJoinedNormAt (U₀.term i) κ b s₀) ≤ ENNReal.ofReal (P₀ * ε) →
        (∀ j < J,
          let H : Hist (j + 1) := fun i => h i.val
          let s := infraredScale D.shell (j + 1)
          Nonempty (SineBranchShellControl (D.oldUnitPair H) κ s c₁ cΓ M) ∧
          Nonempty (SineBranchShellControl (dg (j + 1)) κ s (d (j + 1) * c₁) (d (j + 1) * cΓ) M) ∧
          (∀ w, ‖(h (j + 1)).1.1 w‖ ≤ ε) ∧
          (∀ w a, ‖(h (j + 1)).1.2.1 w a‖ ≤ ε) ∧
          ‖(h (j + 1)).1.2.2‖ ≤ ε ∧ ‖(h (j + 1)).2‖ ≤ ε) →
        ∀ j ≤ J,
          let O := D.pairedRootOut V h (D.primitivePencilPair h dg θ) j
          let t := infraredScale D.shell (j + 1)
          let loc : ENNReal := if j = 0 then 0 else D.preparedLocalMass (j := j) (fun i => h i.val) κ b t
          (∑' i, wickJoinedNormAt (D.rem (j + 1) (O.term i)) κ b t) ≤ ENNReal.ofReal (A * ε) ∧
          (∑' i, (O.term i).normAt κ b t) ≤ loc + ENNReal.ofReal (B * ε) := by
  obtain ⟨κ, b, ε₀, A, B, hκ, hk, hb, hε₀, hcap, hA, hB, hmass⟩ :=
    D.sinePairedRemainder_uniform_of_preparedEndpoint hD κ₀ c₁ cΓ M P₀
      hκ₀ hc₁ hcΓ hM hP₀
  refine ⟨κ, b, ε₀, A, B, hκ, hk, hb, hε₀, hA, hB, ?_⟩
  intro V h dg d θ J ε hε hεle hdisc hv H₀ s₀ S₀ T₀ U₀ hU₀ hbnd
  let gOld (k : ℕ) :=
    if k = 0 then D.pair (j := k) (fun i => h i.val)
    else D.oldUnitPair (j := k) (fun i => h i.val)
  have hzero : D.primitivePencilPair h dg θ 0 = (gOld 0).perturb (dg 0) (θ 0) := by rfl
  have hsucc (k : ℕ) (hk : k < J) :
      D.primitivePencilPair h dg θ (k + 1) =
        rescalePairing ((gOld (k + 1)).perturb (dg (k + 1)) (θ (k + 1))) (1 + (h (k + 1)).2) := by
    have hn : 1 + (h (k + 1)).2 ≠ 0 := by
      intro hbad
      have hr := (hbnd k hk).2.2.2.2.2
      rw [eq_neg_of_add_eq_zero_right hbad, norm_neg, norm_one] at hr
      have : (1 : ℝ) ≤ 1 / 96 := hr.trans (hεle.trans hcap)
      norm_num at this
    exact D.primitivePencilPair_succ h dg θ k hn
  exact hmass V h gOld dg (D.primitivePencilPair h dg θ) d θ J ε
    hε hεle hdisc hv hzero hsucc S₀ T₀ hU₀
    (fun k hk => by simpa only [gOld, Nat.succ_ne_zero, ite_false] using hbnd k hk)

end TiltedIsing.Impl.RG.Packet3
