-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem4RestrictionMonotone

import Mathlib.Tactic

/-! # The positive endpoint and covariance restrictions on one pencil -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Metric
open scoped ENNReal

/-- The pointwise chart controls needed by the positive-shell bounds.
They are produced by perturbing the ordinary and marked primitive
pairings on the activity-scaled ball. -/
@[expose] def Item4Pencil.PositiveShellControlsOnBall
    {D : KernelChart} {J : ℕ} {Q : JetKernelTreeNormParameters} (P : Item4Pencil D)
    (κ c₁ cΓ M : ℝ) : Prop :=
  ∀ x ∈ ball (0 : Item4EndpointCoordinates D.p Q J) item4InnerRadius, ∀ j < J,
    let prep := x.pencil P.activity P.relativeActivity P.ratio
    let u := P.history + prep.history
    let G := (P.basePair (j + 1)).perturb (P.covarianceDirection (j + 1))
      (prep.1.covariance (j + 1))
    let s := infraredScale D.shell (j + 1)
    let ε := (1 + item4OuterRadius) * P.activity
    @JetSamplingKernel.Valid D.sampler D.shell (j + 2) ∧
    ‖(u (j + 1)).1‖ ≤ ε ∧ ‖(u (j + 1)).2‖ ≤ ε ∧
    match D.loc with
    | .taylor => Nonempty (JetKernelTreeShellControl G (κ * Real.sqrt (Real.sqrt 2)) s c₁ cΓ)
    | .sine => Nonempty (SineBranchShellControl G κ s c₁ cΓ M)

/-- Combining the positive endpoint and covariance births with their
suffix bounds uses just the same ordinary prefix on both channels. -/
theorem Item4Pencil.item4_positiveRestrictions_of_preparedPrefix
    {D : KernelChart} {J : ℕ} {Q : JetKernelTreeNormParameters} (P : Item4Pencil D)
    (S : Item4ReserveConstants) (δ c₁ cΓ M L Ctag Ccov Cend Ctail Csuffix ecov eEnd eSuffix : ℝ)
    (hδ : 0 ≤ δ) (hP : 0 < P.activity) (hCcov : 0 ≤ Ccov) (hCend : 0 ≤ Cend)
    (hη : ∀ k ≤ J, 0 < P.relativeActivity k)
    (hεcov : (1 + item4OuterRadius) * P.activity ≤ ecov)
    (hεEnd : (1 + item4OuterRadius) * P.activity ≤ eEnd)
    (hεSuffix : (1 + item4OuterRadius) * P.activity ≤ eSuffix)
    (hWide : P.WideTrimMass (Qin := Q) (J := J) S L)
    (hTagged : P.TaggedTrimMass (Q := Q) (J := J) δ S.κ S.bWide Ctag item4InnerRadius)
    (hBirth : P.PositiveCovarianceBirthMass (Q := Q) (J := J) δ S.κ S.b Ccov)
    (hCtrl : P.PositiveShellControlsOnBall (Q := Q) (J := J) S.κ c₁ cΓ M)
    (hCovTail : D.Item4CovarianceSuffixAt S.κ S.b c₁ cΓ M L Ctail ecov)
    (hEndBirth : D.Item4EndpointBirthAt S S.κ c₁ cΓ M L Ctag Cend eEnd)
    (hEndTail : D.Item4EndpointSuffixAt S.κ S.b c₁ cΓ M L Csuffix eSuffix) :
    ∀ x ∈ ball (0 : Item4EndpointCoordinates D.p Q J) item4InnerRadius, ∀ v,
    ∀ k : Fin (J + 1), k.val ≠ 0 →
      P.CovarianceRestriction x v δ S.κ S.b (Ctail * Ccov) k ∧
      P.EndpointRestriction x v δ S.κ S.b (Csuffix * Cend) k := by
  intro x hx v
  have hxW : x ∈ ball 0 item4OuterRadius := ball_subset_ball
    (by norm_num [item4InnerRadius, item4OuterRadius]) hx
  let εW := (1 + item4OuterRadius) * P.activity
  have hPositive : 0 < εW := mul_pos (by norm_num [item4OuterRadius]) hP
  let prep := x.pencil P.activity P.relativeActivity P.ratio
  let u := P.history + prep.history
  let g := D.item4Pair P.history u P.covarianceDirection prep.1.covariance
  let Vx := P.V.add (x.endpoint.smul (P.activity : ℂ))
  have hb : S.b ≤ S.bWide := by dsimp only [Item4ReserveConstants.bWide]; linarith [S.b_ge_one]
  have hSteps (j : ℕ) (hj : j < J) :
      let H : Hist (j + 1) := fun l => u l.val
      let s := infraredScale D.shell (j + 1)
      let Rj := (D.item4AddressedOut Vx u g j).map (D.rem (j + 1))
      @JetSamplingKernel.Valid D.sampler D.shell (j + 2) ∧
      ‖(H (Fin.last (j + 1))).1‖ ≤ εW ∧ ‖KernelChart.z H‖ ≤ εW ∧
      (∑' i, wickJoinedNormAt (Rj.term i) S.κ S.b s) ≤ ENNReal.ofReal (L * εW) ∧
      ∃ G : JetKernelOneStepPairingData D.p, g (j + 1) = rescalePairing G (1 + KernelChart.z H) ∧
        match D.loc with
        | .taylor => Nonempty (JetKernelTreeShellControl G (S.κ * Real.sqrt (Real.sqrt 2)) s c₁ cΓ)
        | .sine => Nonempty (SineBranchShellControl G S.κ s c₁ cΓ M) := by
    obtain ⟨hv, hLocal, hRatio, hG⟩ := hCtrl x hx j hj
    let G := (P.basePair (j + 1)).perturb (P.covarianceDirection (j + 1)) (prep.1.covariance (j + 1))
    refine ⟨hv, hLocal, hRatio, ?_, G, rfl, hG⟩
    have hS : 0 ≤ infraredScale D.shell (j + 1) := (div_pos D.shell.dStar.property (by positivity)).le
    refine le_trans (ENNReal.tsum_le_tsum ?_) (hWide x hxW j hj.le)
    exact fun i => item4_joined_mono_reserve (D.rem (j + 1) ((D.item4AddressedOut Vx u g j).term i))
      le_rfl (zero_le_one.trans S.b_ge_one) hb hS
  have hCovFinal := hCovTail P δ Ccov hδ hP.le hCcov hη hBirth x hx v εW hPositive hεcov hSteps
  have hEndFinal := hEndTail P δ Cend hδ hP.le hCend x v εW hPositive hεSuffix hSteps
  intro k hk
  have hkJ : k.val ≤ J := Nat.le_of_lt_succ k.isLt
  let j := k.val - 1
  have hsucc : j + 1 = k.val := by dsimp only [j]; omega
  have hj : j < J := by omega
  obtain ⟨hv, hLocal, hRatio, hG⟩ := hCtrl x hx j hj
  have hEnd := hEndBirth P δ hδ hP.le hεEnd hWide hTagged x hx v j hj hv hLocal hRatio hG
  rw [hsucc] at hEnd
  exact ⟨hCovFinal k hk, hEndFinal k hEnd⟩

end TiltedIsing.Impl.RG.Packet3
