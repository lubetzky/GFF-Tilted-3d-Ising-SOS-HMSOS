-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem4CommonReserve
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem4InitialRestriction
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem4TaggedReserve

import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem4RootPrimitiveEnvelope
import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem4SineBirthReserve
import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem4CovarianceLinear
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem4TaggedInitialBall
import TiltedIsing.Impl.RG.CommonSignedTreeBoundsKernelShellUnits
import Mathlib.Tactic

/-! # The common reserve for the restricted fixed-trim induction -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Metric
open scoped ENNReal

/-- The quantitative wide trim and shell-zero restrictions share the
normal reserve. The additional constants precede the prescribed pencil
and the number of shells. See Theorem 5.17 [`thm:conditional-renormalized-trees`]; the proof of Theorem 5.17 [`thm:conditional-renormalized-trees`]. -/
theorem KernelChart.item4_commonReserve_with_taggedPrefix (D : KernelChart)
    (A : AdaptedInfraredCutoffData) (hS : D.sampler = jetF54SamplingKernel A) (hSh : D.shell = A.shell)
    (c₁ cΓ M κ₀ ℓ : ℝ) (hc₁ : 0 < c₁) (hcΓ : 0 < cΓ) (hM : 1 ≤ M)
    (hκ₀ : 0 < κ₀) (hℓ : 0 < ℓ) (hℓ₁ : ℓ ≤ 1 / 192) :
    ∃ (R : Item4ReserveConstants) (L C₀ Ctag Ccov Cend : ℝ), 0 < L ∧ 0 < C₀ ∧ 0 < Ctag ∧ 0 < Ccov ∧ 0 < Cend ∧
      D.Item4ReserveAt c₁ cΓ M κ₀ ℓ R (fun {J Qin Qout} P δ =>
        P.NormalReserve (P.canonicalLift (Qin := Qin) (Qout := Qout) (J := J))
          item4OuterRadius item4InnerRadius ∧
        P.WideTrimMass (Qin := Qin) (J := J) R L ∧
        P.TaggedTrimMass (Q := Qin) (J := J) δ R.κ R.bWide Ctag item4InnerRadius ∧
        (∀ x ∈ ball (0 : Item4EndpointCoordinates D.p Qin J) item4InnerRadius, ∀ v,
          P.RestrictedMass x v δ R.κ R.b C₀ 0) ∧
        ∀ x ∈ ball (0 : Item4EndpointCoordinates D.p Qin J) item4InnerRadius, ∀ v,
          ∀ k : Fin (J + 1), k.val ≠ 0 →
            P.CovarianceRestriction x v δ R.κ R.b Ccov k ∧ P.EndpointRestriction x v δ R.κ R.b Cend k) := by
  classical
  obtain ⟨cTag, hcTag, hTag⟩ := D.item4_taggedOrdinaryMass_of_widePrefix
  obtain ⟨cInit, hcInit, hInit⟩ := D.item4_initialRestrictedMass_of_widePrefix
  obtain ⟨cCov, hcCov, hCov⟩ := D.item4_covarianceBirthMass_of_trim
  obtain ⟨cTail, hcTail, hTail⟩ := D.item4_covarianceRestriction_of_birth_and_prefix
  obtain ⟨cEnd, hcEnd, hEnd⟩ := D.item4_endpointBirthMass_of_widePrefix
  obtain ⟨cEndTail, hcEndTail, hEndTail⟩ := D.item4_endpointRestriction_of_birth_and_prefix
  let cap := min (min κ₀ (min cCov cEnd)) (min (min cTag cEndTail) (min cInit cTail))
  have hcap : 0 < cap :=
    lt_min (lt_min hκ₀ (lt_min hcCov hcEnd)) (lt_min (lt_min hcTag hcEndTail) (lt_min hcInit hcTail))
  let tagCost (κ : {x : ℝ // 0 < x}) := if h : κ.val ≤ cTag then (hTag κ h).choose else 0
  let initCost (κ : {x : ℝ // 0 < x}) :=
    if h : κ.val ≤ cInit then (hInit κ h).choose else 0
  let tailCost (κ : {x : ℝ // 0 < x}) :=
    if h : κ.val ≤ cTail then (hTail κ.val κ.property h).choose else 0
  let endCost (κ : {x : ℝ // 0 < x}) :=
    if h : κ.val ≤ cEnd then (hEnd κ.val κ.property h).choose else 0
  let endTailCost (κ : {x : ℝ // 0 < x}) :=
    if h : κ.val ≤ cEndTail then (hEndTail κ.val κ.property h).choose else 0
  have hTailCost κ : 0 ≤ tailCost κ := by
    dsimp only [tailCost]
    split
    · exact (hTail κ.val κ.property ‹_›).choose_spec.1.le
    · rfl
  have hTagCost κ : 0 ≤ tagCost κ := by
    dsimp only [tagCost]
    split
    · exact (hTag κ ‹_›).choose_spec.1.le
    · rfl
  have hInitCost κ : 0 ≤ initCost κ := by
    dsimp only [initCost]
    split
    · exact (hInit κ ‹_›).choose_spec.1.le
    · rfl
  obtain ⟨S, L, hL, hGramWide, hGram, _, hBranch, hSelfTag, hSelfInit,
      hκ, hε, hr, hrr, hr₁, hCap, hData⟩ :=
    D.item4_commonReserve_of_degreeCosts A hS hSh c₁ cΓ M cap ℓ hc₁ hcΓ hM hcap hℓ hℓ₁
      (fun κ => (max (tagCost κ) (endCost κ), max (max (initCost κ) (tailCost κ)) (endTailCost κ)))
      (fun κ => ⟨(hTagCost κ).trans (le_max_left _ _),
        (hInitCost κ).trans ((le_max_left _ _).trans (le_max_left _ _))⟩)
  let κ : {x : ℝ // 0 < x} := ⟨S.κ, S.κ_pos⟩
  have hκwide : S.κ ≤ S.κWide := by
    dsimp only [Item4ReserveConstants.κWide]
    linarith [S.κ_pos]
  have hκcap : κ.val ≤ cap := hκwide.trans hκ
  have hκTag : κ.val ≤ cTag :=
    hκcap.trans ((min_le_right _ _).trans ((min_le_left _ _).trans (min_le_left _ _)))
  have hκEndTail : κ.val ≤ cEndTail :=
    hκcap.trans ((min_le_right _ _).trans ((min_le_left _ _).trans (min_le_right _ _)))
  have hκEnd : κ.val ≤ cEnd :=
    hκcap.trans ((min_le_left _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  have hκSmall : κ.val ≤ min cInit cTail :=
    hκcap.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hκInit : κ.val ≤ cInit := hκSmall.trans (min_le_left _ _)
  have hκTail : κ.val ≤ cTail := hκSmall.trans (min_le_right _ _)
  have hTagAt := (hTag κ hκTag).choose_spec.2
  have hInitAt := (hInit κ hκInit).choose_spec.2
  have hc : 0 < 2 * c₁ := by positivity
  have hd : 0 < 2 * cΓ := by positivity
  have hB : 1 ≤ S.bWide := by
    dsimp only [Item4ReserveConstants.bWide]
    linarith [S.b_ge_one]
  have hBranch₀ : 1 / Real.sqrt 2 + 4 * (Real.sqrt ((5 / 4) * (2 * cΓ)) / S.b) ≤ 1 := by
    have h := one_div_le_one_div_of_le (by positivity : 0 < Real.sqrt (2 * (95 / 96 : ℝ)))
      (Real.sqrt_le_sqrt (by norm_num : (2 : ℝ) * (95 / 96) ≤ 2))
    linarith
  let factorWide := 4 * jetKernelOneStepSelfConstant * (Real.sqrt (2 * cΓ) / S.bWide) ^ 2
  have hFactorWide : 0 ≤ factorWide := by
    have hs := jetKernelOneStep_le_self_constant 0
    norm_num at hs
    have hn : 0 ≤ jetKernelOneStepSelfConstant := by linarith only [hs]
    dsimp only [factorWide]
    positivity
  have hbudgetWide : max (tagCost κ) (endCost κ) * factorWide ≤
      (jetFlowDecay - (2 : ℝ) ^ (-(15 / 16 : ℝ))) / 2 := hSelfTag
  have htag :
      (hTag κ hκTag).choose * factorWide ≤ (jetFlowDecay - (2 : ℝ) ^ (-(15 / 16 : ℝ))) / 2 := by
    have h := (mul_le_mul_of_nonneg_right (le_max_left (tagCost κ) (endCost κ)) hFactorWide).trans hbudgetWide
    simpa only [tagCost, dite_eq_left hκTag] using h
  have hend :
      (hEnd κ.val κ.property hκEnd).choose * factorWide ≤
        (jetFlowDecay - (2 : ℝ) ^ (-(15 / 16 : ℝ))) / 2 := by
    have h := (mul_le_mul_of_nonneg_right (le_max_right (tagCost κ) (endCost κ)) hFactorWide).trans hbudgetWide
    simpa only [endCost, dite_eq_left hκEnd] using h
  let factor := 4 * jetKernelOneStepSelfConstant * (Real.sqrt (2 * cΓ) / S.b) ^ 2
  have hFactor : 0 ≤ factor := by
    have hs := jetKernelOneStep_le_self_constant 0
    norm_num at hs
    have hs' : 0 ≤ jetKernelOneStepSelfConstant := by linarith
    dsimp only [factor]
    positivity
  let top := max (max (initCost κ) (tailCost κ)) (endTailCost κ)
  have hbudget : top * factor ≤
      (jetFlowDecay - (2 : ℝ) ^ (-(15 / 16 : ℝ))) / 2 := hSelfInit
  have hinit :
      (hInit κ hκInit).choose * factor ≤ (jetFlowDecay - (2 : ℝ) ^ (-(15 / 16 : ℝ))) / 2 := by
    have h := (mul_le_mul_of_nonneg_right (show initCost κ ≤ top from
      (le_max_left _ _).trans (le_max_left _ _)) hFactor).trans hbudget
    simpa only [initCost, dite_eq_left hκInit] using h
  have htail :
      (hTail κ.val κ.property hκTail).choose * factor ≤
        (jetFlowDecay - (2 : ℝ) ^ (-(15 / 16 : ℝ))) / 2 := by
    have h := (mul_le_mul_of_nonneg_right (show tailCost κ ≤ top from
      (le_max_right _ _).trans (le_max_left _ _)) hFactor).trans hbudget
    simpa only [tailCost, dite_eq_left hκTail] using h
  have hEndTailBudget :
      (hEndTail κ.val κ.property hκEndTail).choose * factor ≤
        (jetFlowDecay - (2 : ℝ) ^ (-(15 / 16 : ℝ))) / 2 := by
    have h := (mul_le_mul_of_nonneg_right (show endTailCost κ ≤ top from le_max_right _ _) hFactor).trans hbudget
    simpa only [endTailCost, dite_eq_left hκEndTail] using h
  obtain ⟨Ctag, etag, hCtag, hetag, hTagged⟩ :=
    hTagAt S.bWide c₁ cΓ M L hB hc₁ hcΓ hM hL.le hGramWide htag
  obtain ⟨C₀, e₀, hC₀, he₀, hInitial⟩ :=
    hInitAt S.b (2 * c₁) (2 * cΓ) M L S.b_ge_one hc hd hM hL.le hGram hBranch₀ hinit
  obtain ⟨Ccov, ecov, hCcov, hecov, hCovAt⟩ :=
    hCov κ.val κ.property (hκcap.trans ((min_le_left _ _).trans ((min_le_right _ _).trans (min_le_left _ _))))
      S.b (2 * c₁) (2 * cΓ) M L S.b_ge_one hc hd hM hL.le
  obtain ⟨Ctail, etail, hCtail, hetail, hTailAt⟩ :=
    (hTail κ.val κ.property hκTail).choose_spec.2 S.b (2 * c₁) (2 * cΓ) M L
      S.b_ge_one hc hd hM hL.le hGram htail
  have hGramEnd : 1 / Real.sqrt (2 * (95 / 96 : ℝ)) + 4 * (Real.sqrt (2 * cΓ) / S.b) ≤ 1 :=
    (add_le_add le_rfl (mul_le_mul_of_nonneg_left
      (div_le_div_of_nonneg_right (Real.sqrt_le_sqrt (by linarith only [hcΓ]))
        (zero_lt_one.trans_le S.b_ge_one).le) (by norm_num))).trans hBranch
  obtain ⟨Cend, eEnd, hCend, heEnd, hEndAt⟩ :=
    (hEnd κ.val κ.property hκEnd).choose_spec.2 S (2 * c₁) (2 * cΓ) M L Ctag rfl hc hd
      hM hL.le hCtag.le hGramWide hend hGramEnd
  obtain ⟨Csuffix, eSuffix, hCsuffix, heSuffix, hEndSuffix⟩ :=
    (hEndTail κ.val κ.property hκEndTail).choose_spec.2 S.b (2 * c₁) (2 * cΓ) M L
      S.b_ge_one hc hd hM hL.le hGram hEndTailBudget
  let C := 4 * Ccov * max 1 Ctag
  have hC : 0 < C := mul_pos (by positivity) (zero_lt_one.trans_le (le_max_left _ _))
  let e₀' := min e₀ (min (ecov / 2) (etail / 2))
  let eBase := min S.ε₀ (min etag e₀')
  let e := min eBase (min (eEnd / 2) (eSuffix / 2))
  have heBase : 0 < eBase :=
    lt_min hε (lt_min hetag (lt_min he₀ (lt_min (half_pos hecov) (half_pos hetail))))
  have he : 0 < e := lt_min heBase (lt_min (half_pos heEnd) (half_pos heSuffix))
  have heS : e ≤ S.ε₀ := (min_le_left _ _).trans (min_le_left _ _)
  let R : Item4ReserveConstants :=
    { S with ε₀ := e, ε₀_le_inputDegree_inv := heS.trans S.ε₀_le_inputDegree_inv }
  have hden : 0 ≤ 1 + item4OuterRadius := by norm_num [item4OuterRadius]
  refine ⟨R, L, C₀, Ctag, Ctail * C, Csuffix * Cend, hL, hC₀, hCtag, mul_pos hCtail hC, mul_pos hCsuffix hCend,
    hκ.trans ((min_le_left _ _).trans (min_le_left _ _)), he, hr, hrr, hr₁,
    (mul_le_mul_of_nonneg_left heS hden).trans hCap, ?_⟩
  as_aux_lemma =>
    intro θ ε W hp δ h J dg η zRef hε' hδ hδε hz hRef hW hη h₀ t₀ hShell V Qin Qout P
    have hεBase : ε.val ≤ eBase := hε'.trans (min_le_left _ _)
    letI nInput := instNormedAddCommGroupJetKernelFiniteInputSpace D.p Qin
    letI cInput := instNormedSpaceComplexJetKernelFiniteInputSpace D.p Qin
    obtain ⟨hNorm, hWide⟩ :=
      hData ε W hp δ h J dg η zRef (hε'.trans heS) hδ hδε hz hRef hW hη h₀ t₀ hShell
    refine ⟨hNorm, hWide, ?_⟩
    have hκrt : κ.val ≤ κ.val * Real.sqrt (Real.sqrt 2) := by
      exact le_mul_of_one_le_right κ.property.le
        (Real.one_le_sqrt.mpr (Real.one_le_sqrt.mpr (by norm_num)))
    have hrtθ : κ.val * Real.sqrt (Real.sqrt 2) ≤ θ.val := by
      have h := Real.sqrt_le_self_iff.mpr (Or.inr (Real.one_le_sqrt.mpr (by norm_num : (1 : ℝ) ≤ 2)))
      exact (mul_le_mul_of_nonneg_left h κ.property.le).trans
        (by rw [mul_comm κ.val]; exact mul_le_mul_of_nonneg_left hκwide (Real.sqrt_nonneg _))
    have hκQ : κ.val ≤ Qin.κ := hκrt.trans hrtθ
    have hrt : 0 ≤ κ.val * Real.sqrt (Real.sqrt 2) := mul_nonneg κ.property.le (Real.sqrt_nonneg _)
    have hs₀ : 0 ≤ infraredScale D.shell 0 := (div_pos D.shell.dStar.property (by positivity)).le
    have hBQ : S.bWide ≤ Qin.ρ := by
      change S.bWide ≤ 2 * S.bWide
      linarith
    have hDegree : 2 * S.bWide ≤ ε.val⁻¹ :=
      (le_inv_comm₀ (by positivity : 0 < 2 * S.bWide) ε.property.1).2
        ((hε'.trans heS).trans S.ε₀_le_inputDegree_inv)
    have hV : wickJoinedNormAt P.V κ.val S.bWide (infraredScale D.shell 0) ≤ ENNReal.ofReal δ := by
      have hEnd := (wickJoinedNormAt_toJetKernel_le_endpointNorm W ε D.shell.dStar θ (2 * S.bWide)
        (by positivity) hDegree).trans hW
      have hCenter : wickJoinedNormAt P.V θ.val (2 * S.bWide) (infraredScale D.shell 0) ≤ ENNReal.ofReal δ := by
        change wickJoinedNormAt (hp ▸ W.toJetKernel) θ.val (2 * S.bWide) _ ≤ _
        have hCast {p p' : Fin 2 → ℝ × ℝ} (e : p = p') (K : JetKernel p) (s : ℝ) :
            wickJoinedNormAt (e ▸ K) θ.val (2 * S.bWide) s =
              wickJoinedNormAt K θ.val (2 * S.bWide) s := by cases e; rfl
        rw [hCast]
        simpa only [infraredScale, pow_zero, div_one] using hEnd
      exact (item4_joined_mono_reserve _ hκQ (zero_le_one.trans hB) hBQ hs₀).trans hCenter
    have hv (j : ℕ) : @JetSamplingKernel.Valid D.sampler D.shell (j + 1) := by
      rw [hS, hSh]
      exact jetF54SamplingKernel_valid A _
    have hHist j (hj : j < J) :
        ‖(P.history (j + 1)).1‖ ≤ P.activity ∧ ‖(P.history (j + 1)).2‖ ≤ P.activity :=
      ⟨(hShell j hj).1, (hShell j hj).2.1⟩
    obtain ⟨S₀⟩ := h₀
    obtain ⟨T₀⟩ := t₀
    let S₀' := S₀.lowerRate hrt hrtθ
    let T₀' := T₀.lowerRate hrt hrtθ
    have hShell' (j : ℕ) (hj : j < J) :
        let s := infraredScale D.shell (j + 1)
        let η := P.relativeActivity (j + 1)
        let G := P.basePair (j + 1)
        let dG := P.covarianceDirection (j + 1)
        match D.loc with
        | .taylor =>
          Nonempty (JetKernelTreeShellControl G (κ.val * Real.sqrt (Real.sqrt 2)) s c₁ cΓ) ∧
          Nonempty (JetKernelTreeShellControl dG (κ.val * Real.sqrt (Real.sqrt 2)) s (η * c₁) (η * cΓ))
        | .sine =>
          Nonempty (SineBranchShellControl G κ.val s c₁ cΓ M) ∧
          Nonempty (SineBranchShellControl dG κ.val s (η * c₁) (η * cΓ) M) := by
      have h := (hShell j hj).2.2
      cases hD : D.loc
      · rw [hD] at h
        obtain ⟨⟨T⟩, ⟨U⟩⟩ := h
        exact ⟨⟨T.lowerRate hrt hrtθ⟩, ⟨U.lowerRate hrt hrtθ⟩⟩
      · rw [hD] at h
        obtain ⟨⟨T⟩, ⟨U⟩⟩ := h
        exact ⟨⟨T.lowerRate κ.property.le hκQ⟩, ⟨U.lowerRate κ.property.le hκQ⟩⟩
    have hAct : (1 + item4OuterRadius) * P.activity ≤ 1 / 96 :=
      ((mul_le_mul_of_nonneg_left (hε'.trans heS) hden).trans hCap).trans (min_le_left _ _)
    obtain ⟨hFirst, hMovingHist, hMoving⟩ :=
      P.rootControls_of_scaledBall (Q := Qin) κ.val c₁ cΓ M item4OuterRadius hM hr₁.le
        ε.property.1.le hAct hη hz hRef hHist S₀' T₀' hShell'
    have hT₀' : JetKernelTreeShellControl (dg 0) (κ.val * Real.sqrt (Real.sqrt 2)) (infraredScale D.shell 0)
        (η 0 * (2 * c₁)) (η 0 * (2 * cΓ)) :=
      enlargePlainShellBudgets T₀'
        (mul_le_mul_of_nonneg_left (by linarith only [hc₁]) (hη 0 (Nat.zero_le J)).le)
        (mul_le_mul_of_nonneg_left (by linarith only [hcΓ]) (hη 0 (Nat.zero_le J)).le)
    have hεWcov : (1 + item4OuterRadius) * P.activity ≤ ecov := by
      have hs : P.activity ≤ ecov / 2 :=
        hεBase.trans ((min_le_right _ _).trans ((min_le_right _ _).trans
          ((min_le_right _ _).trans (min_le_left _ _))))
      calc
        _ ≤ 2 * P.activity := mul_le_mul_of_nonneg_right (by norm_num [item4OuterRadius]) ε.property.1.le
        _ ≤ _ := by linarith only [hs]
    let movedPair (x : Item4EndpointCoordinates D.p Qin J) (j : ℕ) :=
      (P.basePair (j + 1)).perturb (P.covarianceDirection (j + 1))
        ((x.pencil P.activity P.relativeActivity P.ratio).1.covariance (j + 1))
    have hG (x : Item4EndpointCoordinates D.p Qin J) (hxW : x ∈ ball 0 item4OuterRadius)
        (j : ℕ) (hj : j < J) :
        let s := infraredScale D.shell (j + 1)
        match D.loc with
        | .taylor => Nonempty (JetKernelTreeShellControl (movedPair x j) (κ.val * Real.sqrt (Real.sqrt 2)) s (2 * c₁) (2 * cΓ))
        | .sine => Nonempty (SineBranchShellControl (movedPair x j) κ.val s (2 * c₁) (2 * cΓ) M) := by
      cases hD : D.loc
      · obtain ⟨_, _, hPlain, _⟩ := hMoving j hj
        obtain ⟨T, _⟩ := hPlain x hxW
        exact ⟨T⟩
      · have hs := hShell' j hj
        rw [hD] at hs
        obtain ⟨⟨T⟩, ⟨U⟩⟩ := hs
        obtain ⟨_, _, _, hSine⟩ :=
          P.item4_sineBirthControls_of_scaledBall (Q := Qin) j hj κ.val c₁ cΓ M item4OuterRadius hM hr₁.le
            (hη _ (Nat.succ_le_of_lt hj)) T U
        obtain ⟨T', _⟩ := hSine x hxW
        exact ⟨T'⟩
    have hCtrl : P.PositiveShellControlsOnBall (Q := Qin) (J := J) S.κ (2 * c₁) (2 * cΓ) M := by
      intro x hx j hj
      have hxW := ball_subset_ball hrr.le hx
      obtain ⟨hLoc, hRatio, _⟩ := hMovingHist j hj x hxW
      exact ⟨hv (j + 1), hLoc, hRatio, hG x hxW j hj⟩
    have hsmallTag : P.activity ≤ etag :=
      hεBase.trans ((min_le_right _ _).trans (min_le_left _ _))
    have hsmallInit : P.activity ≤ e₀ :=
      hεBase.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
    obtain ⟨hTagged', hInitial'⟩ :=
      P.item4_tagged_and_initialRestrictions_of_controls S δ c₁ cΓ M L Ctag C₀ etag e₀ hδ hδε ε.property.1
        hAct hsmallTag hsmallInit hκQ hBQ rfl hV hz (hη 0 (Nat.zero_le J)) (hv 0)
        S₀' T₀' hT₀' hFirst hWide hCtrl hTagged hInitial
    refine ⟨hTagged', hInitial', ?_⟩
    have hBirth := P.item4_covarianceBirthMass_of_trimBall δ S L Ctag Ccov ecov c₁ cΓ M hc₁ hcΓ hM
      hδ ε.property.1.le hCtag hCcov hη hz hRef hBranch hAct hεWcov
      (fun j _ => hv j) hHist S₀' T₀' hShell' hWide hTagged' hCovAt
    let εW := (1 + item4OuterRadius) * P.activity
    have hPositive : 0 < εW := mul_pos (by norm_num [item4OuterRadius]) ε.property.1
    have hεTail : εW ≤ etail := by
      have hs : P.activity ≤ etail / 2 :=
        hεBase.trans ((min_le_right _ _).trans ((min_le_right _ _).trans
          ((min_le_right _ _).trans (min_le_right _ _))))
      calc
        _ ≤ 2 * P.activity := mul_le_mul_of_nonneg_right (by norm_num [item4OuterRadius]) ε.property.1.le
        _ ≤ _ := by linarith only [hs]
    have hεEnd : εW ≤ eEnd := by
      have hs : P.activity ≤ eEnd / 2 := hε'.trans ((min_le_right _ _).trans (min_le_left _ _))
      calc
        _ ≤ 2 * P.activity := mul_le_mul_of_nonneg_right (by norm_num [item4OuterRadius]) ε.property.1.le
        _ ≤ _ := by linarith only [hs]
    have hεSuffix : εW ≤ eSuffix := by
      have hs : P.activity ≤ eSuffix / 2 := hε'.trans ((min_le_right _ _).trans (min_le_right _ _))
      calc
        _ ≤ 2 * P.activity := mul_le_mul_of_nonneg_right (by norm_num [item4OuterRadius]) ε.property.1.le
        _ ≤ _ := by linarith only [hs]
    exact P.item4_positiveRestrictions_of_preparedPrefix S δ (2 * c₁) (2 * cΓ) M L Ctag C Cend
      Ctail Csuffix etail eEnd eSuffix hδ ε.property.1 hC.le hCend.le hη hεTail hεEnd hεSuffix
      hWide hTagged' hBirth hCtrl hTailAt hEndAt hEndSuffix

/-- The named reserve retains the quantitative wide prefix and its initial tag
as well as the normal envelope. -/
noncomputable def KernelChart.item4ReserveConstants (D : KernelChart) (A : AdaptedInfraredCutoffData)
    (hS : D.sampler = jetF54SamplingKernel A) (hSh : D.shell = A.shell)
    (c₁ cΓ M κ₀ ℓ : ℝ) (hc₁ : 0 < c₁) (hcΓ : 0 < cΓ) (hM : 1 ≤ M)
    (hκ₀ : 0 < κ₀) (hℓ : 0 < ℓ) (hℓ₁ : ℓ ≤ 1 / 192) : Item4ReserveConstants :=
  (D.item4_commonReserve_with_taggedPrefix A hS hSh c₁ cΓ M κ₀ ℓ hc₁ hcΓ hM hκ₀ hℓ hℓ₁).choose

/-- The quantitative fixed-trim masses on the named geometric reserve. -/
theorem KernelChart.item4_taggedPrefix_at_constants (D : KernelChart)
    (A : AdaptedInfraredCutoffData) (hS : D.sampler = jetF54SamplingKernel A) (hSh : D.shell = A.shell)
    (c₁ cΓ M κ₀ ℓ : ℝ) (hc₁ : 0 < c₁) (hcΓ : 0 < cΓ) (hM : 1 ≤ M)
    (hκ₀ : 0 < κ₀) (hℓ : 0 < ℓ) (hℓ₁ : ℓ ≤ 1 / 192) :
    let R := D.item4ReserveConstants A hS hSh c₁ cΓ M κ₀ ℓ hc₁ hcΓ hM hκ₀ hℓ hℓ₁
    ∃ (L C₀ Ctag Ccov Cend : ℝ), 0 < L ∧ 0 < C₀ ∧ 0 < Ctag ∧ 0 < Ccov ∧ 0 < Cend ∧
      D.Item4ReserveAt c₁ cΓ M κ₀ ℓ R (fun {J Qin Qout} P δ =>
        P.NormalReserve (P.canonicalLift (Qin := Qin) (Qout := Qout) (J := J))
          item4OuterRadius item4InnerRadius ∧
        P.WideTrimMass (Qin := Qin) (J := J) R L ∧
        P.TaggedTrimMass (Q := Qin) (J := J) δ R.κ R.bWide Ctag item4InnerRadius ∧
        (∀ x ∈ ball (0 : Item4EndpointCoordinates D.p Qin J) item4InnerRadius, ∀ v,
          P.RestrictedMass x v δ R.κ R.b C₀ 0) ∧
        ∀ x ∈ ball (0 : Item4EndpointCoordinates D.p Qin J) item4InnerRadius, ∀ v,
          ∀ k : Fin (J + 1), k.val ≠ 0 →
            P.CovarianceRestriction x v δ R.κ R.b Ccov k ∧ P.EndpointRestriction x v δ R.κ R.b Cend k) :=
  (D.item4_commonReserve_with_taggedPrefix A hS hSh c₁ cΓ M κ₀ ℓ hc₁ hcΓ hM hκ₀ hℓ hℓ₁).choose_spec

/-- The normal reserve on the canonical lift at the named choice of weights. -/
theorem KernelChart.item4_normalReserve_at_constants (D : KernelChart) (A : AdaptedInfraredCutoffData)
    (hS : D.sampler = jetF54SamplingKernel A) (hSh : D.shell = A.shell)
    (c₁ cΓ M κ₀ ℓ : ℝ) (hc₁ : 0 < c₁) (hcΓ : 0 < cΓ) (hM : 1 ≤ M)
    (hκ₀ : 0 < κ₀) (hℓ : 0 < ℓ) (hℓ₁ : ℓ ≤ 1 / 192) :
    D.Item4NormalReserveAt c₁ cΓ M κ₀ ℓ
      (D.item4ReserveConstants A hS hSh c₁ cΓ M κ₀ ℓ hc₁ hcΓ hM hκ₀ hℓ hℓ₁) := by
  let h := D.item4_commonReserve_with_taggedPrefix A hS hSh c₁ cΓ M κ₀ ℓ hc₁ hcΓ hM hκ₀ hℓ hℓ₁
  obtain ⟨_, _, _, _, _, _, _, _, _, _, hκ, hε, hr, hrr, hr₁, hCap, hP⟩ := h.choose_spec
  refine ⟨hκ, hε, hr, hrr, hr₁, hCap, ?_⟩
  intro θ ε W hp δ g J dg η zRef hsmall hδ hδε hz hRef hV hη h₀ t₀ hShell
  exact (hP ε W hp δ g J dg η zRef hsmall hδ hδε hz hRef hV hη h₀ t₀ hShell).1

end TiltedIsing.Impl.RG.Packet3
