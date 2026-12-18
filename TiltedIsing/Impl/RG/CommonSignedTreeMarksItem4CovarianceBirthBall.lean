-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem4CommonReserve
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem4CovarianceBirthMass

import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem4RootPrimitiveEnvelope
import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem4SineBirthReserve
import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem4CovarianceLinear
import TiltedIsing.Impl.RG.CommonSignedTreeBoundsKernelShellUnits
import all TiltedIsing.Impl.RG.CommonSignedTreeMarksSinePrimitiveReserve
import Mathlib.Tactic

/-! # The covariance births on the activity-scaled ball -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Metric
open scoped ENNReal

/-- At the wide degree weight the initial tag retains its own endpoint
activity and its short-memory factor in every ordinary fixed trim. -/
@[expose] def Item4Pencil.TaggedTrimMass {D : KernelChart} {J : ℕ} {Q : JetKernelTreeNormParameters}
    (P : Item4Pencil D) (δ κ B C r : ℝ) : Prop :=
  ∀ x ∈ ball (0 : Item4EndpointCoordinates D.p Q J) r,
    let a := x.pencil P.activity P.relativeActivity P.ratio
    let u := P.history + a.history
    let g := D.item4Pair P.history u P.covarianceDirection a.1.covariance
    let V := P.V.add (x.endpoint.smul (P.activity : ℂ))
    ∀ j ≤ J,
      let O := D.item4AddressedOut V u g j
      (∑' i : {i : O.Ix // O.initialR i = true},
        wickJoinedNormAt (D.rem (j + 1) (O.term i.val)) κ B (infraredScale D.shell (j + 1))) ≤
        ENNReal.ofReal (C * (δ + P.activity * x.endpointNorm) * memory (3 / 4) (j + 1) 0)

/-- Separate unary and branching covariance masses at each positive
birth, retaining the tagged child activity when it is selected. -/
@[expose] def Item4Pencil.CovarianceBirthMassAt
    {D : KernelChart} {J : ℕ} {Q : JetKernelTreeNormParameters}
    (P : Item4Pencil D) (x v : Item4EndpointCoordinates D.p Q J) (δ κ b C : ℝ) (k : ℕ) : Prop :=
    let d := v.pencil P.activity P.relativeActivity P.ratio
    let a := ‖d.1.covariance k‖ * P.relativeActivity k
    let ε := (1 + ‖x‖) * P.activity
    let m := (δ + P.activity * x.endpointNorm) * memory (3 / 4) k 0
    let U := P.seed x v k .unary
    let B := P.seed x v k .branch
    (∑' i, D.item4OutputActivity k κ b (U.term i)) ≤ ENNReal.ofReal (C * a * ε) ∧
    (∑' i : {i // U.initialR i = true}, D.item4OutputActivity k κ b (U.term i.val)) ≤
      ENNReal.ofReal (C * a * m) ∧
    (∑' i, D.item4OutputActivity k κ b (B.term i)) ≤ ENNReal.ofReal (C * a * ε ^ 2) ∧
    (∑' i : {i // B.initialR i = true}, D.item4OutputActivity k κ b (B.term i.val)) ≤
      ENNReal.ofReal (C * a * ε * m)

/-- The literal covariance seed estimates on the inner ball at every positive shell. -/
@[expose] def Item4Pencil.PositiveCovarianceBirthMass
    {D : KernelChart} {J : ℕ} {Q : JetKernelTreeNormParameters}
    (P : Item4Pencil D) (δ κ b C : ℝ) : Prop :=
  ∀ x ∈ ball (0 : Item4EndpointCoordinates D.p Q J) item4InnerRadius, ∀ v, ∀ j < J,
    P.CovarianceBirthMassAt x v δ κ b C (j + 1)

/-- The two covariance channels on the scaled pencil retain one and two
ordinary activities, respectively. Their tagged restrictions use the
ordinary tagged trim from the preceding shell. -/
theorem Item4Pencil.item4_covarianceBirthMass_of_trimBall
    {D : KernelChart} {J : ℕ} {Q : JetKernelTreeNormParameters}
    (P : Item4Pencil D) (δ : ℝ) (S : Item4ReserveConstants)
    (L Ctag Ccov ecov c₁ cΓ M : ℝ) (hc₁ : 0 < c₁) (hcΓ : 0 < cΓ) (hM : 1 ≤ M)
    (hδ : 0 ≤ δ) (hP : 0 ≤ P.activity) (hCtag : 0 < Ctag) (hCcov : 0 < Ccov)
    (hη : ∀ k ≤ J, 0 < P.relativeActivity k)
    (hz : (P.history 0).2 = 0) (hRef : 1 + P.ratio ≠ 0)
    (hBranch : 1 / Real.sqrt (2 * (95 / 96 : ℝ)) + 4 * (Real.sqrt ((5 / 4) * (2 * cΓ)) / S.b) ≤ 1)
    (hAct : (1 + item4OuterRadius) * P.activity ≤ 1 / 96)
    (hεWcov : (1 + item4OuterRadius) * P.activity ≤ ecov)
    (hv : ∀ j ≤ J, @JetSamplingKernel.Valid D.sampler D.shell (j + 1))
    (hHist : ∀ j < J, ‖(P.history (j + 1)).1‖ ≤ P.activity ∧ ‖(P.history (j + 1)).2‖ ≤ P.activity)
    (S₀' : JetKernelTreeShellControl (P.basePair 0) (S.κ * Real.sqrt (Real.sqrt 2))
      (infraredScale D.shell 0) c₁ cΓ)
    (T₀' : JetKernelTreeShellControl (P.covarianceDirection 0) (S.κ * Real.sqrt (Real.sqrt 2))
      (infraredScale D.shell 0) (P.relativeActivity 0 * c₁) (P.relativeActivity 0 * cΓ))
    (hShell' : ∀ j < J,
      let s := infraredScale D.shell (j + 1)
      let η := P.relativeActivity (j + 1)
      let G := P.basePair (j + 1)
      let dG := P.covarianceDirection (j + 1)
      match D.loc with
      | .taylor =>
        Nonempty (JetKernelTreeShellControl G (S.κ * Real.sqrt (Real.sqrt 2)) s c₁ cΓ) ∧
        Nonempty (JetKernelTreeShellControl dG (S.κ * Real.sqrt (Real.sqrt 2)) s (η * c₁) (η * cΓ))
      | .sine =>
        Nonempty (SineBranchShellControl G S.κ s c₁ cΓ M) ∧
        Nonempty (SineBranchShellControl dG S.κ s (η * c₁) (η * cΓ) M))
    (hWide : P.WideTrimMass (Qin := Q) (J := J) S L)
    (hTagged : P.TaggedTrimMass (Q := Q) (J := J) δ S.κ S.bWide Ctag item4InnerRadius)
    (hCov : D.CovarianceBirthEstimate S.κ S.b (2 * c₁) (2 * cΓ) M L Ccov ecov) :
    P.PositiveCovarianceBirthMass (Q := Q) (J := J) δ S.κ S.b (4 * Ccov * max 1 Ctag) := by
  let κ : {x : ℝ // 0 < x} := ⟨S.κ, S.κ_pos⟩
  let C := 4 * Ccov * max 1 Ctag
  have hrr : item4InnerRadius ≤ item4OuterRadius := by norm_num [item4InnerRadius, item4OuterRadius]
  have hr₁ : item4OuterRadius < 1 := by norm_num [item4OuterRadius]
  have hden : 0 ≤ 1 + item4OuterRadius := by norm_num [item4OuterRadius]
  have hbB : S.b ≤ S.bWide := by dsimp only [Item4ReserveConstants.bWide]; linarith [S.b_ge_one]
  obtain ⟨_, hMovingHist, hMoving⟩ :=
    P.rootControls_of_scaledBall (Q := Q) κ.val c₁ cΓ M item4OuterRadius hM hr₁.le
      hP hAct hη hz hRef hHist S₀' T₀' hShell'
  intro x hx v j hj
  let k := j + 1
  change P.CovarianceBirthMassAt x v δ S.κ S.b C k
  unfold Item4Pencil.CovarianceBirthMassAt
  intro dv a εx m U B
  have hxW := ball_subset_ball hrr hx
  let t := x.pencil P.activity P.relativeActivity P.ratio
  let u := P.history + t.history
  let Vx := P.V.add (x.endpoint.smul (P.activity : ℂ))
  let g := D.item4Pair P.history u P.covarianceDirection t.1.covariance
  let H : Hist k := fun i => u i.val
  let s := infraredScale D.shell k
  let ζ := 1 + KernelChart.z H
  let G := (P.basePair k).perturb (P.covarianceDirection k) (t.1.covariance k)
  let ηk := P.relativeActivity k
  let εW := (1 + item4OuterRadius) * P.activity
  have hηk : 0 < ηk := hη _ (Nat.succ_le_of_lt hj)
  have hεW : 0 ≤ εW := mul_nonneg hden hP
  obtain ⟨hLocal, hRatio, hRatio₀⟩ := hMovingHist j hj x hxW
  have hζnear : ‖ζ - 1‖ ≤ 1 / 96 := by
    change ‖(1 : ℂ) + (u k).2 - 1‖ ≤ _
    rw [add_sub_cancel_left]
    exact hRatio₀
  have hζlow : (95 / 96 : ℝ) ≤ ‖ζ‖ := by
    have hh := norm_sub_norm_le (1 : ℂ) ζ
    rw [norm_one, norm_sub_rev] at hh
    linarith only [hζnear, hh]
  have hζ : ζ ≠ 0 := norm_pos_iff.mp ((by norm_num : (0 : ℝ) < 95 / 96).trans_le hζlow)
  have hRecip : 1 / Real.sqrt (2 * ‖ζ‖) ≤ 1 / Real.sqrt (2 * (95 / 96 : ℝ)) :=
    one_div_le_one_div_of_le (by positivity)
      (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hζlow (by norm_num)))
  have hGramζ : 1 / Real.sqrt (2 * ‖ζ‖) + 4 * (Real.sqrt ((5 / 4) * (2 * cΓ)) / S.b) ≤ 1 :=
    (add_le_add hRecip le_rfl).trans hBranch
  have hPair : rescalePairing (g k) ζ⁻¹ = G := item4_rescalePairing_cancel G ζ hζ
  obtain ⟨_, _, hPlain, _⟩ := hMoving j hj
  obtain ⟨Splain, _⟩ := hPlain x hxW
  have hDir : Nonempty (JetKernelTreeShellControl (P.covarianceDirection k) (κ.val * Real.sqrt (Real.sqrt 2)) s
      (ηk * c₁) (ηk * cΓ)) := by
    have hh := hShell' j hj
    cases hD : D.loc
    · rw [hD] at hh
      exact hh.2
    · rw [hD] at hh
      obtain ⟨T⟩ := hh.2
      exact ⟨T.shell⟩
  obtain ⟨Tplain⟩ := hDir
  have h₁ : ηk * c₁ ≤ ηk * (2 * c₁) := mul_le_mul_of_nonneg_left (by linarith only [hc₁]) hηk.le
  have hΓ : ηk * cΓ ≤ ηk * (2 * cΓ) := mul_le_mul_of_nonneg_left (by linarith only [hcΓ]) hηk.le
  have hSine (hD : D.loc = .sine) :
      ∃ (Sm : SineBranchShellControl (rescalePairing (g k) ζ⁻¹) κ.val s (2 * c₁) (2 * cΓ) M)
        (Tm : SineBranchShellControl (P.covarianceDirection k) κ.val s (ηk * (2 * c₁)) (ηk * (2 * cΓ)) M),
        Sm.radius = Tm.radius ∧ 0 < Sm.radius := by
    rw [hPair]
    have hh := hShell' j hj
    rw [hD] at hh
    obtain ⟨⟨S⟩, ⟨T⟩⟩ := hh
    obtain ⟨rad, hrad, ⟨T', hT'⟩, hS'⟩ :=
      P.item4_sineBirthControls_of_scaledBall (Q := Q) j hj κ.val c₁ cΓ M item4OuterRadius hM hr₁.le hηk S T
    obtain ⟨S', he⟩ := hS' x hxW
    exact ⟨S', T'.enlargeBudgets h₁ hΓ, he.trans hT'.symm, he.symm ▸ hrad⟩
  let Rj := (D.item4AddressedOut Vx u g j).map (D.rem k)
  have hmass (i : Rj.Ix) :
      wickJoinedNormAt (Rj.term i) κ.val S.b s ≤ wickJoinedNormAt (Rj.term i) κ.val S.bWide s :=
    item4_joined_mono_reserve _ le_rfl (zero_le_one.trans S.b_ge_one) hbB
      (div_pos D.shell.dStar.property (by positivity)).le
  have hFull := (ENNReal.tsum_le_tsum hmass).trans (hWide x hxW j hj.le)
  have hm : 0 ≤ m := mul_nonneg (add_nonneg hδ (mul_nonneg hP (norm_nonneg _)))
    (Real.rpow_nonneg (by norm_num) _)
  have hTag : (∑' i : {i : Rj.Ix // Rj.initialR i = true}, wickJoinedNormAt (Rj.term i.val) κ.val S.b s) ≤
      ENNReal.ofReal (Ctag * m) := by
    refine (ENNReal.tsum_le_tsum (fun i : {i : Rj.Ix // Rj.initialR i = true} => hmass i.val)).trans ?_
    exact (hTagged x hx j hj.le).trans_eq (congrArg ENNReal.ofReal (by dsimp only [m, k]; ring))
  let z := dv.1.covariance k
  have hPlain' : JetKernelTreeShellControl (rescalePairing (g k) ζ⁻¹) (κ.val * Real.sqrt (Real.sqrt 2)) s
      (2 * c₁) (2 * cΓ) := hPair.symm ▸ Splain
  have ⟨hU, hUt, hB, hBt⟩ := hCov Vx (v.endpoint.smul (P.activity : ℂ)) u dv.history g P.covarianceDirection z ηk εW (Ctag * m)
    hηk hεW hεWcov (mul_nonneg hCtag.le hm) (hv (j + 1) (Nat.succ_le_of_lt hj)) hLocal hRatio hGramζ hFull hTag hPlain'
    (enlargePlainShellBudgets Tplain h₁ hΓ) hSine
  have hεx : 0 ≤ εx := mul_nonneg (add_nonneg zero_le_one (norm_nonneg x)) hP
  have hεxW : εW ≤ 2 * εx := by
    calc
      _ ≤ 2 * P.activity := mul_le_mul_of_nonneg_right (by norm_num [item4OuterRadius]) hP
      _ ≤ _ := by dsimp only [εx]; nlinarith only [mul_nonneg hP (norm_nonneg x)]
  have ha : 0 ≤ a := mul_nonneg (norm_nonneg _) hηk.le
  have h3 : Ccov * 4 ≤ C := by
    have h := mul_le_mul_of_nonneg_left (le_max_left 1 Ctag) (show 0 ≤ 4 * Ccov by positivity)
    dsimp only [C]
    linarith only [h]
  have h1 : Ccov * 2 ≤ C := (by linarith only [hCcov] : Ccov * 2 ≤ Ccov * 4).trans h3
  have h4 : Ccov * 2 * Ctag ≤ C := by
    have h := mul_le_mul_of_nonneg_left (le_max_right 1 Ctag) (show 0 ≤ 4 * Ccov by positivity)
    dsimp only [C]
    nlinarith only [h, mul_nonneg hCcov.le hCtag.le]
  have h2 : Ccov * Ctag ≤ C :=
    (by nlinarith only [mul_nonneg hCcov.le hCtag.le] : Ccov * Ctag ≤ Ccov * 2 * Ctag).trans h4
  refine ⟨hU.trans (ENNReal.ofReal_le_ofReal ?_), hUt.trans (ENNReal.ofReal_le_ofReal ?_),
    hB.trans (ENNReal.ofReal_le_ofReal ?_), hBt.trans (ENNReal.ofReal_le_ofReal ?_)⟩
  · calc
      _ ≤ Ccov * a * (2 * εx) := mul_le_mul_of_nonneg_left hεxW (by positivity)
      _ = (Ccov * 2) * a * εx := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h1 ha) hεx
  · calc
      _ = (Ccov * Ctag) * a * m := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h2 ha) hm
  · calc
      _ ≤ Ccov * a * (2 * εx) ^ 2 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hεW hεxW _) (by positivity)
      _ = (Ccov * 4) * a * εx ^ 2 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h3 ha) (sq_nonneg _)
  · calc
      _ ≤ Ccov * a * (2 * εx) * (Ctag * m) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hεxW (by positivity)) (by positivity)
      _ = (Ccov * 2 * Ctag) * a * εx * m := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h4 ha) hεx) hm

end TiltedIsing.Impl.RG.Packet3
