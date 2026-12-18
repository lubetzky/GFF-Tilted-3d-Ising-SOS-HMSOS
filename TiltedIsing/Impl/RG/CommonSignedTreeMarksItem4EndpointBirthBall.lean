-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem4PositiveEndpointMass
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem4RestrictedInputs

import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem4CovarianceLinear
import Mathlib.Tactic

/-! # All prescribed endpoint birth estimates from the moving trim prefix -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Metric
open scoped ENNReal

/-- The positive endpoint seed theorem at chosen chart weights and threshold. -/
@[expose] def KernelChart.Item4EndpointBirthAt (D : KernelChart)
    (S : Item4ReserveConstants) (κ c₁ cΓ M A Ctag C e₀ : ℝ) : Prop :=
    ∀ {J : ℕ} {Q : JetKernelTreeNormParameters} (P : Item4Pencil D) (δ : ℝ),
      0 ≤ δ → 0 ≤ P.activity → (1 + item4OuterRadius) * P.activity ≤ e₀ →
      P.WideTrimMass (Qin := Q) (J := J) S A →
      P.TaggedTrimMass (Q := Q) (J := J) δ κ S.bWide Ctag item4InnerRadius →
      ∀ x ∈ ball (0 : Item4EndpointCoordinates D.p Q J) item4InnerRadius, ∀ v, ∀ j < J,
        let p := x.pencil P.activity P.relativeActivity P.ratio
        let u := P.history + p.history
        let G := (P.basePair (j + 1)).perturb (P.covarianceDirection (j + 1)) (p.1.covariance (j + 1))
        let s := infraredScale D.shell (j + 1)
        let ε := (1 + item4OuterRadius) * P.activity
        @JetSamplingKernel.Valid D.sampler D.shell (j + 2) →
        ‖(u (j + 1)).1‖ ≤ ε → ‖(u (j + 1)).2‖ ≤ ε →
        (match D.loc with
          | .taylor => Nonempty (JetKernelTreeShellControl G (κ * Real.sqrt (Real.sqrt 2)) s c₁ cΓ)
          | .sine => Nonempty (SineBranchShellControl G κ s c₁ cΓ M)) →
        P.EndpointBirthMassAt x v δ κ S.b C (j + 1)

/-- The positive endpoint birth is the sum of a prescribed local
replacement and the ratio variation. The wide ordinary and tagged
observations supply the second part. All constants are fixed before
the moved endpoint, direction and depth. -/
theorem KernelChart.item4_endpointBirthMass_of_widePrefix (D : KernelChart) :
    ∃ cap : ℝ, 0 < cap ∧ ∀ κ : ℝ, 0 < κ → κ ≤ cap →
      ∃ Ctrim : ℝ, 0 < Ctrim ∧
      ∀ (S : Item4ReserveConstants) (c₁ cΓ M A Ctag : ℝ),
        S.κ = κ → 0 < c₁ → 0 < cΓ → 1 ≤ M → 0 ≤ A → 0 ≤ Ctag →
        Real.sqrt cΓ / S.bWide ≤ 6 / 125 →
        Ctrim * (4 * jetKernelOneStepSelfConstant * (Real.sqrt cΓ / S.bWide) ^ 2) ≤
          (jetFlowDecay - (2 : ℝ) ^ (-(15 / 16 : ℝ))) / 2 →
        1 / Real.sqrt (2 * (95 / 96 : ℝ)) + 4 * (Real.sqrt cΓ / S.b) ≤ 1 →
        ∃ C e₀ : ℝ, 0 < C ∧ 0 < e₀ ∧
      D.Item4EndpointBirthAt S κ c₁ cΓ M A Ctag C e₀ := by
  obtain ⟨cLoc, hcLoc, hLoc⟩ := D.item4_localBirthActivity_of_preparedMass
  obtain ⟨cOut, hcOut, hOut⟩ := D.item4_ordinaryObservation_of_trim
  obtain ⟨cTag, hcTag, hTag⟩ := D.item4_taggedObservation_step_of_wideMass
  refine ⟨min cLoc (min cOut cTag), lt_min hcLoc (lt_min hcOut hcTag), fun κ hκ hκcap => ?_⟩
  obtain ⟨Ctrim, hCtrim, hTag⟩ := hTag κ hκ (hκcap.trans ((min_le_right _ _).trans (min_le_right _ _)))
  refine ⟨Ctrim, hCtrim, ?_⟩
  intro S c₁ cΓ M A Ctag hk hc₁ hcΓ hM hA hCtag hGramWide hSelf hGram
  let b := S.b
  let B := S.bWide
  have hb := S.b_ge_one
  have hb' := zero_lt_one.trans_le hb
  have hbB : b < B := by dsimp only [b, B, Item4ReserveConstants.bWide]; linarith
  have hB := hb.trans hbB.le
  obtain ⟨Cloc, hCloc, hLoc⟩ := hLoc κ hκ (hκcap.trans (min_le_left _ _)) b cΓ M hb hcΓ hM
  obtain ⟨Cout, eOut, hCout, heOut, hOut⟩ :=
    hOut κ hκ (hκcap.trans ((min_le_right _ _).trans (min_le_left _ _)))
      B M c₁ cΓ A hB hM hc₁ hcΓ hA hGramWide
  obtain ⟨Obs, eTag, hObs, heTag, hTag⟩ := hTag B c₁ cΓ M A hB hc₁ hcΓ hM hA hGramWide hSelf
  obtain ⟨L, hL, hPrep⟩ := D.item4_preparedMass_of_trim κ b M hb hM
  let X := A + L
  have hX : 0 < X := add_pos_of_nonneg_of_pos hA hL
  let e₀ := min (min eOut eTag) (min (1 / 96 : ℝ) (1 / ((c₁ / cΓ) * X)))
  have he₀ : 0 < e₀ := lt_min (lt_min heOut heTag) (lt_min (by norm_num) (by positivity))
  obtain ⟨C, hC, hAssemble⟩ :=
    D.item4_endpointBirthMass_of_local_and_wideObservation κ b B (2 * Cloc) (2 * Cout) (Obs * Ctag)
      hb' hbB (by positivity) (by positivity) (by positivity)
  refine ⟨C, e₀, hC, he₀, ?_⟩
  intro J Q P δ hδ hP hε hWide hTagged x hx v j hj p u G s ε hv hHistory hRatio hShell
  have hxW : x ∈ ball 0 item4OuterRadius :=
    ball_subset_ball (by norm_num [item4InnerRadius, item4OuterRadius]) hx
  let k := j + 1
  let H : Hist k := fun l => u l.val
  let ζ := 1 + KernelChart.z H
  let t := infraredScale D.shell (j + 2)
  let g := D.item4Pair P.history u P.covarianceDirection p.1.covariance
  let V := P.V.add (x.endpoint.smul (P.activity : ℂ))
  let R := (D.item4AddressedOut V u g j).map (D.rem k)
  let U := D.rootInput H (R.insert (D.oldLocal H))
  let O := D.item4AddressedOut V u g k
  let O' := U.contract (rescalePairing G ζ)
  have hε₀ : 0 ≤ ε := mul_nonneg (by norm_num [item4OuterRadius]) hP
  have hε96 : ε ≤ 1 / 96 := hε.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hze : ‖ζ - 1‖ ≤ 1 / 96 := by
    change ‖(1 : ℂ) + (u k).2 - 1‖ ≤ _
    rw [add_sub_cancel_left]
    exact hRatio.trans hε96
  have hlo : (95 / 96 : ℝ) ≤ ‖ζ‖ := by
    have h := norm_sub_norm_le (1 : ℂ) ζ
    rw [norm_one, norm_sub_rev] at h
    linarith only [h, hze]
  have hζ : ζ ≠ 0 := norm_pos_iff.mp ((by norm_num : (0 : ℝ) < 95 / 96).trans_le hlo)
  have hζ' : (1 / 2 : ℝ) ≤ ‖ζ‖ := (by norm_num : (1 / 2 : ℝ) ≤ 95 / 96).trans hlo
  have hG : g k = rescalePairing G ζ := rfl
  have hG' : rescalePairing (g k) ζ⁻¹ = G := item4_rescalePairing_cancel G ζ hζ
  have hCompare : 1 / Real.sqrt (2 * ‖ζ‖) ≤ 1 / Real.sqrt (2 * (95 / 96 : ℝ)) :=
    one_div_le_one_div_of_le (by positivity)
      (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hlo (by norm_num)))
  have hGramζ : 1 / Real.sqrt (2 * ‖ζ‖) + 4 * (Real.sqrt cΓ / b) ≤ 1 :=
    (add_le_add hCompare le_rfl).trans hGram
  have heval (i : Item4RootIx k) : O.term i = O'.term i := by
    have h := D.item4AddressedOut_succ_term V u g j R.initialR i
    let F (q : JetKernelOneStepPairingData D.p) := ((U.contract q).term i)
    exact h.trans (congrArg F hG)
  have hWide₀ : (∑' i, wickJoinedNormAt (R.term i) κ B s) ≤ ENNReal.ofReal (A * ε) := by
    rw [← hk]
    exact hWide x hxW j hj.le
  have hWide₁ : (∑' i, wickJoinedNormAt (D.rem (j + 2) (O'.term i)) κ B t) ≤ ENNReal.ofReal (A * ε) := by
    have h := hWide x hxW k (Nat.succ_le_of_lt hj)
    have he : (∑' i : Item4RootIx k, wickJoinedNormAt (D.rem (j + 2) (O.term i)) κ B t) =
        ∑' i : O'.Ix, wickJoinedNormAt (D.rem (j + 2) (O'.term i)) κ B t :=
      tsum_congr fun i => congrArg (fun W => wickJoinedNormAt (D.rem (j + 2) W) κ B t) (heval i)
    exact he.symm.le.trans (hk ▸ h)
  let m := (δ + P.activity * x.endpointNorm) * memory (3 / 4) k 0
  have hm : 0 ≤ m := mul_nonneg (add_nonneg hδ (mul_nonneg hP (norm_nonneg _)))
    (Real.rpow_nonneg (by norm_num) _)
  have hTagIn : (∑' i : {i : R.Ix // R.initialR i = true}, wickJoinedNormAt (R.term i.val) κ B s) ≤
      ENNReal.ofReal (Ctag * m) :=
    (hTagged x hx j hj.le).trans_eq (congrArg ENNReal.ofReal (by dsimp only [m, k]; ring))
  have hTagShell :
      let G₀ := rescalePairing (g k) ζ⁻¹
      match D.loc with
      | .taylor => Nonempty (JetKernelTreeShellControl G₀ (κ * Real.sqrt (Real.sqrt 2)) s c₁ cΓ)
      | .sine => Nonempty (SineBranchShellControl G₀ κ s c₁ cΓ M) := by
    dsimp only
    rw [hG']
    exact hShell
  have hmark := hTag V u g j ε (Ctag * m) hε₀
    (hε.trans ((min_le_left _ _).trans (min_le_right _ _))) (mul_nonneg hCtag hm)
    hv hHistory hRatio hWide₀ hTagShell hTagIn
  have hGData : ∃ radius : ℝ, 0 ≤ radius ∧
      (∃ S : JetKernelTreeShellControl G (κ * Real.sqrt (Real.sqrt 2)) s c₁ cΓ,
        D.loc = .sine → S.HasDisplacementBound radius) ∧
      (D.loc = .sine → radius ≤ M * s ∧
        ∀ (l m : JetLeg) (a b : Option (Fin 2)),
          let F (x : Pt) := ‖sineWickCovariance G.value a b (l, x) (m, 0)‖ *
            jetKernelOneStepLineWeight (κ * Real.sqrt (Real.sqrt 2)) s x
          Summable F ∧ (∑' x, F x) ≤ (c₁ / s) *
            ((a.elim 1 (fun _ => radius)) * s ^ l.2.order) *
            ((b.elim 1 (fun _ => radius)) * s ^ m.2.order)) := by
    cases hD : D.loc
    · rw [hD] at hShell
      obtain ⟨T⟩ := hShell
      exact ⟨0, le_rfl, ⟨T, fun h => Loc.noConfusion h⟩, fun h => Loc.noConfusion h⟩
    · rw [hD] at hShell
      obtain ⟨T⟩ := hShell
      exact ⟨T.radius, T.radius_nonneg, ⟨T.shell, fun _ => T.displacement⟩, fun _ => ⟨T.radius_le, T.lines⟩⟩
  obtain ⟨radius, hr, hS, hLine⟩ := hGData
  have hOutPre := hOut H R G ε radius hv hε₀
    (hε.trans ((min_le_left _ _).trans (min_le_left _ _))) hr hHistory hRatio
    (fun i => D.rem_isIrrelevant _ _) hWide₀ hS hLine hWide₁
  have hOrd : (∑' i, D.item4OutputActivity k κ B (O.term i)) ≤ ENNReal.ofReal (Cout * ε) :=
    (tsum_congr (fun i => congrArg (D.item4OutputActivity k κ B) (heval i))).le.trans hOutPre
  have hsmall : (c₁ / cΓ) * (X * ε) ≤ 1 := by
    have h := (le_div_iff₀ (mul_pos (div_pos hc₁ hcΓ) hX)).mp
      (hε.trans ((min_le_right _ _).trans (min_le_right _ _)))
    simpa only [ε, mul_assoc, mul_comm, mul_left_comm] using h
  have hNarrow : (∑' i, wickJoinedNormAt (R.term i) κ b s) ≤ ENNReal.ofReal (A * ε) :=
    (ENNReal.tsum_le_tsum fun i => item4_joined_mono_reserve (R.term i) le_rfl hb'.le hbB.le
      (div_pos D.shell.dStar.property (by positivity)).le).trans hWide₀
  obtain ⟨_, hTay, hSine⟩ := hPrep H R ε (A * ε) hε₀ (hε96.trans (by norm_num))
    (mul_nonneg hA hε₀) hHistory hRatio hNarrow
  have hXε : A * ε + L * ε = X * ε := by dsimp only [X]; ring
  let d := v.pencil P.activity P.relativeActivity P.ratio
  let q := (u k).1.2.2
  let w := d.history k
  have hq : ‖q‖ ≤ ε := (norm_snd_le _).trans ((norm_snd_le _).trans hHistory)
  have hLocalOb := hLoc H R G hv hze hGramζ (X * ε) ε (mul_nonneg hX.le hε₀) hε₀ hsmall
  have hLocal := hLocalOb (by
    cases hD : D.loc
    · rw [hD] at hShell
      exact ⟨hShell, (hTay hD).trans_eq (congrArg ENNReal.ofReal hXε)⟩
    · rw [hD] at hShell
      obtain ⟨T⟩ := hShell
      exact ⟨T, fun i => (ENNReal.le_tsum i).trans_lt (hNarrow.trans_lt ENNReal.ofReal_lt_top),
        (hSine T.radius T.radius_nonneg T.radius_le).trans_eq (congrArg ENNReal.ofReal hXε)⟩)
    q w hq
  have hl :
      (∑' i : SingleMarkStepIx (Item4RootIx j) Bool,
        D.item4OutputActivity k κ b ((P.seed x v k .endpoint).term (.inl i))) ≤
        ENNReal.ofReal (Cloc * (‖w.1‖ + ε * ‖w.2‖)) :=
    (P.item4_localBirthMass_eq_oldUnit x v j κ b hζ).le.trans hLocal
  let εx := (1 + ‖x‖) * P.activity
  have hεxW : ε ≤ 2 * εx := by
    calc
      _ ≤ 2 * P.activity := mul_le_mul_of_nonneg_right (by norm_num [item4OuterRadius]) hP
      _ ≤ _ := by dsimp only [εx]; nlinarith only [mul_nonneg hP (norm_nonneg x)]
  have h₀ := mul_le_mul_of_nonneg_right hεxW (norm_nonneg w.2)
  apply hAssemble P j x v δ hδ hP hζ'
  · refine hl.trans (ENNReal.ofReal_le_ofReal ?_)
    have h₁ := mul_le_mul_of_nonneg_left h₀ hCloc.le
    nlinarith only [h₁, mul_nonneg hCloc.le (norm_nonneg w.1)]
  · refine hOrd.trans (ENNReal.ofReal_le_ofReal ?_)
    have h := mul_le_mul_of_nonneg_left hεxW hCout.le
    linarith only [h]
  · exact hmark.trans_eq (congrArg ENNReal.ofReal (by ring))

end TiltedIsing.Impl.RG.Packet3
