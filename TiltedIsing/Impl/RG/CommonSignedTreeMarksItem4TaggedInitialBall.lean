-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem4PositiveRestrictions
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem4InitialRestriction
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem4TaggedReserve

import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem4CovarianceLinear
import Mathlib.Tactic

/-! # Shell-zero restrictions and the propagated ordinary tag -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Metric
open scoped ENNReal

private theorem item4_wideTrimMass_at_output
    {D : KernelChart} {J : ℕ} {Q : JetKernelTreeNormParameters} (P : Item4Pencil D)
    (R : Item4ReserveConstants) (A : ℝ) (h : P.WideTrimMass (Qin := Q) (J := J) R A)
    (x : Item4EndpointCoordinates D.p Q J) (hx : x ∈ ball 0 item4OuterRadius) (j : ℕ) (hj : j ≤ J) :
    let p := x.pencil P.activity P.relativeActivity P.ratio
    let u := P.history + p.history
    let g := D.item4Pair P.history u P.covarianceDirection p.1.covariance
    let V := P.V.add (x.endpoint.smul (P.activity : ℂ))
    let O := D.item4AddressedOut V u g j
    (∑' i : Item4RootIx j, wickJoinedNormAt (D.rem (j + 1) (O.term i)) R.κ R.b
      (infraredScale D.shell (j + 1))) ≤ ENNReal.ofReal (A * ((1 + item4OuterRadius) * P.activity)) := by
  intro p u g V O
  have hb : R.b ≤ R.bWide := by dsimp only [Item4ReserveConstants.bWide]; linarith [R.b_ge_one]
  have hs : 0 ≤ infraredScale D.shell (j + 1) := (div_pos D.shell.dStar.property (by positivity)).le
  refine le_trans (ENNReal.tsum_le_tsum ?_) (h x hx j hj)
  exact fun i => item4_joined_mono_reserve (D.rem (j + 1) (O.term i)) le_rfl
    (zero_le_one.trans R.b_ge_one) hb hs

/-- Apply the initial restriction and ordinary tagged induction with
the two weights of the same prefix. -/
theorem Item4Pencil.item4_tagged_and_initialRestrictions_of_controls
    {D : KernelChart} {J : ℕ} {Q : JetKernelTreeNormParameters} (P : Item4Pencil D)
    (S : Item4ReserveConstants) (δ c₁ cΓ M L Ctag C₀ etag e₀ : ℝ)
    (hδ : 0 ≤ δ) (hδε : δ ≤ P.activity) (hP : 0 < P.activity)
    (hAct : (1 + item4OuterRadius) * P.activity ≤ 1 / 96)
    (hsmallTag : P.activity ≤ etag) (hsmallInit : P.activity ≤ e₀)
    (hκQ : S.κ ≤ Q.κ) (hBQ : S.bWide ≤ Q.ρ) (hQ : Q.s = infraredScale D.shell 0)
    (hV : wickJoinedNormAt P.V S.κ S.bWide (infraredScale D.shell 0) ≤ ENNReal.ofReal δ)
    (hz : (P.history 0).2 = 0) (hη : 0 < P.relativeActivity 0)
    (hv : @JetSamplingKernel.Valid D.sampler D.shell 1)
    (S₀ : JetKernelTreeShellControl (P.basePair 0) (S.κ * Real.sqrt (Real.sqrt 2))
      (infraredScale D.shell 0) c₁ cΓ)
    (T₀ : JetKernelTreeShellControl (P.covarianceDirection 0) (S.κ * Real.sqrt (Real.sqrt 2))
      (infraredScale D.shell 0) (P.relativeActivity 0 * c₁) (P.relativeActivity 0 * cΓ))
    (T₀' : JetKernelTreeShellControl (P.covarianceDirection 0) (S.κ * Real.sqrt (Real.sqrt 2))
      (infraredScale D.shell 0) (P.relativeActivity 0 * (2 * c₁)) (P.relativeActivity 0 * (2 * cΓ)))
    (hFirst : ∀ x ∈ ball (0 : Item4EndpointCoordinates D.p Q J) item4OuterRadius,
      let a := x.pencil P.activity P.relativeActivity P.ratio
      let u := P.history + a.history
      let g := D.item4Pair P.history u P.covarianceDirection a.1.covariance
      Nonempty (JetKernelTreeShellControl (g 0) (S.κ * Real.sqrt (Real.sqrt 2))
        (infraredScale D.shell 0) (2 * c₁) (2 * cΓ)))
    (hWide : P.WideTrimMass (Qin := Q) (J := J) S L)
    (hCtrl : P.PositiveShellControlsOnBall (Q := Q) (J := J) S.κ (2 * c₁) (2 * cΓ) M)
    (hTagged : D.Item4TaggedPrefixAt ⟨S.κ, S.κ_pos⟩ S.bWide c₁ cΓ M L Ctag etag)
    (hInitial : D.Item4InitialRestrictionAt ⟨S.κ, S.κ_pos⟩ S.b (2 * c₁) (2 * cΓ) M L C₀ e₀) :
    P.TaggedTrimMass (Q := Q) (J := J) δ S.κ S.bWide Ctag item4InnerRadius ∧
    (∀ x ∈ ball (0 : Item4EndpointCoordinates D.p Q J) item4InnerRadius, ∀ v,
      P.RestrictedMass x v δ S.κ S.b C₀ 0) := by
  have hrr : item4InnerRadius ≤ item4OuterRadius := by norm_num [item4InnerRadius, item4OuterRadius]
  have hr₁ : item4OuterRadius ≤ 1 := by norm_num [item4OuterRadius]
  have hr : 0 ≤ item4OuterRadius := by norm_num [item4OuterRadius]
  have hbB : S.b ≤ S.bWide := by dsimp only [Item4ReserveConstants.bWide]; linarith [S.b_ge_one]
  have hs₀ : 0 ≤ infraredScale D.shell 0 := (div_pos D.shell.dStar.property (by positivity)).le
  have hVsmall : wickJoinedNormAt P.V S.κ S.b (infraredScale D.shell 0) ≤ ENNReal.ofReal δ :=
    (item4_joined_mono_reserve _ le_rfl (zero_le_one.trans S.b_ge_one) hbB hs₀).trans hV
  constructor
  · intro x hx
    have hxW := ball_subset_ball hrr hx
    apply hTagged P δ item4OuterRadius hδ hδε hsmallTag hr hr₁ hκQ hBQ hQ hV hz hη hv S₀ T₀ x hxW
    intro j hj
    obtain ⟨hValid, hLoc, hRatio, hG⟩ := hCtrl x hx j hj
    let a := x.pencil P.activity P.relativeActivity P.ratio
    let u := P.history + a.history
    let g := D.item4Pair P.history u P.covarianceDirection a.1.covariance
    let G := (P.basePair (j + 1)).perturb (P.covarianceDirection (j + 1)) (a.1.covariance (j + 1))
    let ζ := 1 + (u (j + 1)).2
    have hsmall : ‖(u (j + 1)).2‖ ≤ 1 / 96 := hRatio.trans hAct
    have hζ : ζ ≠ 0 := by
      intro he
      have hh : (u (j + 1)).2 = -1 := eq_neg_of_add_eq_zero_right he
      rw [hh, norm_neg, norm_one] at hsmall
      norm_num at hsmall
    have heq : rescalePairing (g (j + 1)) ζ⁻¹ = G := item4_rescalePairing_cancel G ζ hζ
    refine ⟨hValid, hLoc, hRatio, hWide x hxW j hj.le, ?_⟩
    change (match D.loc with
      | .taylor => Nonempty (JetKernelTreeShellControl (rescalePairing (g (j + 1)) ζ⁻¹)
          (S.κ * Real.sqrt (Real.sqrt 2)) (infraredScale D.shell (j + 1)) (2 * c₁) (2 * cΓ))
      | .sine => Nonempty (SineBranchShellControl (rescalePairing (g (j + 1)) ζ⁻¹)
          S.κ (infraredScale D.shell (j + 1)) (2 * c₁) (2 * cΓ) M))
    rw [heq]
    exact hG
  · intro x hx
    have hxW := ball_subset_ball hrr hx
    obtain ⟨G₀⟩ := hFirst x hxW
    apply hInitial P δ item4OuterRadius hδ hδε hP hsmallInit hr hr₁ hκQ (hbB.trans hBQ)
      hQ hVsmall hz hη hv T₀' x hxW G₀
    intro j hj
    obtain ⟨hValid, hLoc, hRatio, hG⟩ := hCtrl x hx j hj
    let a := x.pencil P.activity P.relativeActivity P.ratio
    let G := (P.basePair (j + 1)).perturb (P.covarianceDirection (j + 1)) (a.1.covariance (j + 1))
    exact ⟨hValid, hLoc, hRatio, item4_wideTrimMass_at_output P S L hWide x hxW j hj.le, G, rfl, hG⟩

end TiltedIsing.Impl.RG.Packet3
