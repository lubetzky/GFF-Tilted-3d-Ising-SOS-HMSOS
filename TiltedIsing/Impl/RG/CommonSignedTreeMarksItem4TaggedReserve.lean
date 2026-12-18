-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem4TaggedPrefix
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem4FirstTaggedMass

import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem4DegreePayment
import Mathlib.Tactic

/-! # The tagged ordinary seed and prefix on the same moving pencil -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Metric
open scoped ENNReal

/-- The ordinary initial tag estimate at fixed numerical reserves. -/
@[expose] def KernelChart.Item4TaggedPrefixAt (D : KernelChart)
    (κ : {x : ℝ // 0 < x}) (B c₁ cΓ M A C ε₀ : ℝ) : Prop :=
  ∀ {J : ℕ} {Q : JetKernelTreeNormParameters} (P : Item4Pencil D) (δ r : ℝ),
    0 ≤ δ → δ ≤ P.activity → P.activity ≤ ε₀ → 0 ≤ r → r ≤ 1 →
    κ.val ≤ Q.κ → B ≤ Q.ρ → Q.s = infraredScale D.shell 0 →
    wickJoinedNormAt P.V κ.val B (infraredScale D.shell 0) ≤ ENNReal.ofReal δ →
    (P.history 0).2 = 0 → 0 < P.relativeActivity 0 →
    @JetSamplingKernel.Valid D.sampler D.shell 1 →
    JetKernelTreeShellControl (P.basePair 0) (κ.val * Real.sqrt (Real.sqrt 2))
      (infraredScale D.shell 0) c₁ cΓ →
    JetKernelTreeShellControl (P.covarianceDirection 0) (κ.val * Real.sqrt (Real.sqrt 2))
      (infraredScale D.shell 0) (P.relativeActivity 0 * c₁) (P.relativeActivity 0 * cΓ) →
    ∀ x ∈ ball (0 : Item4EndpointCoordinates D.p Q J) r,
      let a := x.pencil P.activity P.relativeActivity P.ratio
      let u := P.history + a.history
      let g := D.item4Pair P.history u P.covarianceDirection a.1.covariance
      let v := P.V.add (x.endpoint.smul (P.activity : ℂ))
      let ε := (1 + r) * P.activity
      let R j := (D.item4AddressedOut v u g j).map (D.rem (j + 1))
      (∀ j < J,
        let H : Hist (j + 1) := fun l => u l.val
        let s := infraredScale D.shell (j + 1)
        let ζ := 1 + KernelChart.z H
        let G := rescalePairing (g (j + 1)) ζ⁻¹
        @JetSamplingKernel.Valid D.sampler D.shell (j + 2) ∧
        ‖(H (Fin.last (j + 1))).1‖ ≤ ε ∧ ‖KernelChart.z H‖ ≤ ε ∧
        (∑' i, wickJoinedNormAt ((R j).term i) κ.val B s) ≤ ENNReal.ofReal (A * ε) ∧
        match D.loc with
        | .taylor => Nonempty (JetKernelTreeShellControl G (κ.val * Real.sqrt (Real.sqrt 2)) s
            (2 * c₁) (2 * cΓ))
        | .sine => Nonempty (SineBranchShellControl G κ.val s (2 * c₁) (2 * cΓ) M)) →
      ∀ j ≤ J, (∑' i : {i : (R j).Ix // (R j).initialR i = true},
          wickJoinedNormAt ((R j).term i.val) κ.val B (infraredScale D.shell (j + 1))) ≤
        ENNReal.ofReal (C * (δ + P.activity * x.endpointNorm) * memory (3 / 4) (j + 1) 0)

/-- The actual moving endpoint seeds the ordinary initial tag at the
same degree weight used for every successor. The coefficient of the
tagged bound and the activity threshold precede the endpoint and depth.
The positive-shell wide ordinary mass pays the untagged siblings.
See the proof of Theorem 5.17 [`thm:conditional-renormalized-trees`]. -/
theorem KernelChart.item4_taggedOrdinaryMass_of_widePrefix (D : KernelChart) :
    ∃ cap : ℝ, 0 < cap ∧ ∀ (κ : {x : ℝ // 0 < x}), κ.val ≤ cap →
      ∃ Ctrim : ℝ, 0 < Ctrim ∧
      ∀ B c₁ cΓ M A : ℝ, 1 ≤ B → 0 < c₁ → 0 < cΓ → 1 ≤ M → 0 ≤ A →
      Real.sqrt (2 * cΓ) / B ≤ 6 / 125 →
      Ctrim * (4 * jetKernelOneStepSelfConstant * (Real.sqrt (2 * cΓ) / B) ^ 2) ≤
        (jetFlowDecay - (2 : ℝ) ^ (-(15 / 16 : ℝ))) / 2 →
      ∃ C ε₀ : ℝ, 0 < C ∧ 0 < ε₀ ∧
      D.Item4TaggedPrefixAt κ B c₁ cΓ M A C ε₀ := by
  obtain ⟨cap₀, hp₀, hFirst⟩ := D.item4_firstTaggedOrdinaryMass_of_endpointBudget
  obtain ⟨cap₁, hp₁, hPrefix⟩ := D.item4_taggedTrim_prefix_of_wideMass
  refine ⟨min cap₀ cap₁, lt_min hp₀ hp₁, fun κ hκ => ?_⟩
  obtain ⟨Ctrim, hCtrim, hPrefix⟩ := hPrefix κ.val κ.property (hκ.trans (min_le_right _ _))
  refine ⟨Ctrim, hCtrim, ?_⟩
  intro B c₁ cΓ M A hB hc₁ hcΓ hM hA hGram hSelf
  have hGram₀ : 1 / Real.sqrt 2 + 4 * (Real.sqrt (2 * cΓ) / B) ≤ 1 := by
    have h := (item4_positive_counting_degree_margin 1 (by norm_num) B (2 * cΓ) hGram).1
    rw [norm_one, mul_one] at h
    linarith
  obtain ⟨C, e₀, hC, he₀, hFirst⟩ := hFirst κ (hκ.trans (min_le_left _ _)) B c₁ cΓ hB hc₁ hcΓ hGram₀
  obtain ⟨e₁, he₁, hPrefix⟩ := hPrefix B (2 * c₁) (2 * cΓ) M A hB (by positivity) (by positivity) hM hA
    hGram hSelf
  refine ⟨C, min e₀ (e₁ / 2), hC, lt_min he₀ (half_pos he₁), ?_⟩
  intro J Q P δ r hδ hδε hε hr hr₁ hκQ hBQ hs hV hz hη hv S T x hx a u g v ε R hSteps
  have hAct : 0 ≤ P.activity := hδ.trans hδε
  have hδx : 0 ≤ δ + P.activity * x.endpointNorm := add_nonneg hδ (mul_nonneg hAct (norm_nonneg _))
  have hε₁ : ε ≤ e₁ := by
    dsimp only [ε]
    calc
      _ ≤ 2 * P.activity := mul_le_mul_of_nonneg_right (by linarith only [hr₁]) hAct
      _ ≤ e₁ := by linarith only [hε.trans (min_le_right e₀ (e₁ / 2))]
  have hx' : x ∈ ball 0 1 := ball_subset_ball hr₁ hx
  have h₀ := (hFirst P δ hδ hδε (hε.trans (min_le_left _ _)) hκQ hBQ hs hV hz hη hv S T x hx').2
  exact hPrefix ε (C * (δ + P.activity * x.endpointNorm)) v u g J
    (mul_nonneg (by linarith only [hr]) hAct) hε₁ (mul_nonneg hC.le hδx) h₀ hSteps

end TiltedIsing.Impl.RG.Packet3
