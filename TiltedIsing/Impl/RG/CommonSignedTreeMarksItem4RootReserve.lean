-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem4RootPrimitiveEnvelope

import TiltedIsing.Impl.RG.JetKernelChosenFlowConstants

/-! # Choosing the outer value reserve before the endpoint and depth -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Metric
open scoped ENNReal

private theorem item4_halfDegree_sum : (∑' n : ℕ, (1 / 2 : ℝ) ^ (n + 2)) = 1 / 2 := by
  simp only [pow_add, tsum_mul_right]
  rw [tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
  norm_num

/-- One summable majorant of the canonical ordinary values and their
fixed trims on the activity-scaled outer ball. The spatial and degree
reserves and the activity threshold precede the endpoint and depth.
The stronger endpoint degree weight is twice the weight used for the
root recursion. The output chart may use smaller weights. -/
theorem KernelChart.item4_rootValueReserve_of_endpointBudget (D : KernelChart)
    (κ₀ c₁ cΓ M rWide : ℝ) (hκ₀ : 0 < κ₀) (hc₁ : 0 < c₁) (hcΓ : 0 < cΓ) (hM : 1 ≤ M)
    (hr : 0 < rWide) (hr₁ : rWide ≤ 1) :
    ∃ (κ : {x : ℝ // 0 < x}) (b ε₀ : ℝ),
      κ.val ≤ κ₀ ∧ 2 ≤ b ∧ 0 < ε₀ ∧ (1 + rWide) * ε₀ ≤ 1 / 96 ∧
      ∀ {J : ℕ} {Qin Qout : JetKernelTreeNormParameters} (P : Item4Pencil D) (δ : ℝ),
        0 ≤ δ → δ ≤ P.activity → P.activity ≤ ε₀ →
        κ.val ≤ Qin.κ → 2 * b ≤ Qin.ρ → Qin.s = infraredScale D.shell 0 →
        wickJoinedNormAt P.V κ.val (2 * b) (infraredScale D.shell 0) ≤ ENNReal.ofReal δ →
        Qout.s = infraredScale D.shell (J + 1) → Qout.κ ≤ κ.val → Qout.ρ ≤ b →
        (P.history 0).2 = 0 → 1 + P.ratio ≠ 0 →
        (∀ k ≤ J, 0 < P.relativeActivity k) →
        (∀ j ≤ J, @JetSamplingKernel.Valid D.sampler D.shell (j + 1)) →
        JetKernelTreeShellControl (P.basePair 0) (κ.val * Real.sqrt (Real.sqrt 2))
          (infraredScale D.shell 0) c₁ cΓ →
        JetKernelTreeShellControl (P.covarianceDirection 0) (κ.val * Real.sqrt (Real.sqrt 2))
          (infraredScale D.shell 0) (P.relativeActivity 0 * c₁) (P.relativeActivity 0 * cΓ) →
        (∀ k < J,
          let s := infraredScale D.shell (k + 1)
          let η := P.relativeActivity (k + 1)
          let G := P.basePair (k + 1)
          let dG := P.covarianceDirection (k + 1)
          ‖(P.history (k + 1)).1‖ ≤ P.activity ∧ ‖(P.history (k + 1)).2‖ ≤ P.activity ∧
          match D.loc with
          | .taylor =>
            Nonempty (JetKernelTreeShellControl G (κ.val * Real.sqrt (Real.sqrt 2)) s c₁ cΓ) ∧
            Nonempty (JetKernelTreeShellControl dG (κ.val * Real.sqrt (Real.sqrt 2)) s (η * c₁) (η * cΓ))
          | .sine =>
            Nonempty (SineBranchShellControl G κ.val s c₁ cΓ M) ∧
            Nonempty (SineBranchShellControl dG κ.val s (η * c₁) (η * cΓ) M)) →
        let E := Item4EndpointCoordinates D.p Qin J
        ∀ F T : Item4RootIx J → E → JetKernelTreeFullSpace D.p Qout,
          (∀ y ∈ ball (0 : E) rWide, ∀ i,
            (F i y).val = (P.roots y).term i ∧
            (T i y).val = D.rem (J + 1) ((P.roots y).term i)) →
          ∃ w : Item4RootIx J → ℝ, Summable w ∧
            ∀ y ∈ ball (0 : E) rWide, ∀ i, ‖F i y‖ + ‖T i y‖ ≤ w i := by
  obtain ⟨cap, hcap, hroot⟩ := D.item4RootPrefixEnvelope_of_controlledBall
  let κ : {x : ℝ // 0 < x} := ⟨min κ₀ cap, lt_min hκ₀ hcap⟩
  obtain ⟨Cseed, C, hCseed, hC, hroot⟩ := hroot κ (min_le_right κ₀ cap)
  let q : ℝ := 24 / 25
  let G := ∑' n : ℕ, q ^ (n + 2)
  have hG : 0 < G := by
    dsimp only [G]
    simp only [pow_add, tsum_mul_right]
    rw [tsum_geometric_of_lt_one (by norm_num [q]) (by norm_num [q])]
    norm_num [q]
  let d := (2 : ℝ) ^ (-(15 / 16 : ℝ))
  have hd : 0 ≤ d := Real.rpow_nonneg (by norm_num) _
  have hd₁ : d < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by norm_num)
  obtain ⟨b₀, hb₀, hgram, hdegree⟩ := jetFlow_choose_degree (C * G / q ^ 2) (2 * cΓ)
  let b := 2 * b₀
  have hb₂ : 2 ≤ b := by dsimp [b]; linarith
  have hb : 1 ≤ b := (by norm_num : (1 : ℝ) ≤ 2).trans hb₂
  have hτ : Real.sqrt (2 * cΓ) / b ≤ 6 / 125 := by
    dsimp only [b]
    rw [mul_comm 2 b₀, ← div_div]
    linarith
  let τ := Real.sqrt (2 * cΓ) / b / q
  let B₁ := 4 * jetKernelOneStepSelfConstant * τ ^ 2
  let B₀ := 4 * jetKernelOneStepSelfConstant * (Real.sqrt (2 * cΓ) / b) ^ 2
  have hCs : 0 ≤ jetKernelOneStepSelfConstant := by
    have h := jetKernelOneStep_le_self_constant 0
    norm_num at h
    linarith
  have hLin : C * B₁ * G ≤ (1 - d) / 4 := by
    have he : C * B₁ * G =
        (4 * (C * G / q ^ 2) * jetKernelOneStepSelfConstant * (Real.sqrt (2 * cΓ) / b₀) ^ 2) / 4 := by
      dsimp only [B₁, τ, b]
      field_simp
      ring
    rw [he]
    have hd' : jetFlowDecay ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (by norm_num)
    dsimp only [d]
    linarith
  obtain ⟨C₀, L, hC₀, hL, hroot⟩ := hroot b (2 * b) M (2 * c₁) (2 * cΓ) hb
    (by linarith) (by linarith) hM (by positivity) (by positivity) hτ
  let lam := 2 * c₁ / (2 * cΓ)
  have hlam : 0 < lam := by dsimp [lam]; positivity
  obtain ⟨A, ε₁, hA, hε₁, hbudget⟩ := item4_rootEnvelope_scalarReserve d Cseed C L G B₀ B₁ lam
    (3 * C₀) hd hd₁ hCseed hC hL.le hG (by positivity) (by positivity) hlam (by positivity) hLin
  let ε₀ := min ε₁ (1 / 96) / (1 + rWide)
  have hden : 0 < 1 + rWide := by linarith
  have hε₀ : 0 < ε₀ := div_pos (lt_min hε₁ (by norm_num)) hden
  have hεcap : (1 + rWide) * ε₀ ≤ min ε₁ (1 / 96) := by
    dsimp only [ε₀]
    rw [mul_comm, div_mul_cancel₀ _ hden.ne']
  refine ⟨κ, b, ε₀, min_le_left _ _, hb₂, hε₀, hεcap.trans (min_le_right _ _), ?_⟩
  intro J Qin Qout P δ hδ hδε hε hκQ hbQ hQ hV hs hκout hbout hz₀ hRef hη hv S₀ T₀ hShell E F T hF
  let ε := (1 + rWide) * P.activity
  have hact : 0 ≤ P.activity := hδ.trans hδε
  have hε₀' : 0 ≤ ε := mul_nonneg hden.le hact
  have hε' : ε ≤ min ε₁ (1 / 96) := (mul_le_mul_of_nonneg_left hε hden.le).trans hεcap
  have hHistory (k : ℕ) (hk : k < J) :
      ‖(P.history (k + 1)).1‖ ≤ P.activity ∧ ‖(P.history (k + 1)).2‖ ≤ P.activity :=
    ⟨(hShell k hk).1, (hShell k hk).2.1⟩
  obtain ⟨hG₀, hH, hGs⟩ := P.rootControls_of_scaledBall (Q := Qin) κ.val c₁ cΓ M rWide hM hr₁
    hact (hε'.trans (min_le_right _ _)) hη hz₀ hRef hHistory S₀ T₀ (fun k hk => (hShell k hk).2.2)
  let e (n : ℕ) := C₀ * (δ + P.activity * rWide) * (b / (2 * b)) ^ (n + 2)
  let m₀ := 3 * ∑' n : ℕ, e n
  have hm₀ : 0 ≤ m₀ := mul_nonneg (by norm_num) (tsum_nonneg (fun n => by dsimp [e]; positivity))
  have he : b / (2 * b) = 1 / 2 := by field_simp [(zero_lt_one.trans_le hb).ne']
  have hδ' : δ + P.activity * rWide ≤ ε := by dsimp [ε]; nlinarith only [hδε]
  have hM₀ : m₀ ≤ (3 * C₀) * ε := by
    dsimp only [m₀, e]
    rw [he, tsum_mul_left, item4_halfDegree_sum]
    nlinarith only [mul_le_mul_of_nonneg_left hδ' hC₀.le, mul_nonneg hC₀.le hε₀']
  obtain ⟨hs₀, hSeed, hSmall, hBudget⟩ :=
    hbudget ε m₀ hε₀' (hε'.trans (min_le_left _ _)) hm₀ hM₀
  obtain ⟨v, w, hn, hvS, hwS, _, hVal⟩ := hroot P δ rWide ε (A * ε) hδ hr.le hact hε₀'
    ((hε'.trans (min_le_right _ _)).trans (by norm_num)) (mul_nonneg hA.le hε₀') hκQ hbQ hQ hV hz₀ hv
    hs₀ hSeed hSmall hBudget hG₀ hH hGs J le_rfl
  exact P.ordinaryValueEnvelope_of_rootBudget rWide κ.property.le hs hκout hbout
    F T hF v w hvS hwS hn hVal

end TiltedIsing.Impl.RG.Packet3
