-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem4InheritedMemory
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem4FirstRestricted

import Mathlib.Tactic

/-! # All observation depths for births at shell zero -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Metric
open scoped ENNReal

/-- The shell-zero birth restrictions at fixed numerical reserves. -/
@[expose] def KernelChart.Item4InitialRestrictionAt (D : KernelChart)
    (κ : {x : ℝ // 0 < x}) (b c₁ cΓ M A C ε₀ : ℝ) : Prop :=
  ∀ {J : ℕ} {Q : JetKernelTreeNormParameters} (P : Item4Pencil D) (δ r : ℝ),
    0 ≤ δ → δ ≤ P.activity → 0 < P.activity → P.activity ≤ ε₀ → 0 ≤ r → r ≤ 1 →
    κ.val ≤ Q.κ → b ≤ Q.ρ → Q.s = infraredScale D.shell 0 →
    wickJoinedNormAt P.V κ.val b (infraredScale D.shell 0) ≤ ENNReal.ofReal δ →
    (P.history 0).2 = 0 → 0 < P.relativeActivity 0 →
    @JetSamplingKernel.Valid D.sampler D.shell 1 →
    JetKernelTreeShellControl (P.covarianceDirection 0) (κ.val * Real.sqrt (Real.sqrt 2))
      (infraredScale D.shell 0) (P.relativeActivity 0 * c₁) (P.relativeActivity 0 * cΓ) →
    ∀ x ∈ ball (0 : Item4EndpointCoordinates D.p Q J) r,
      let a := x.pencil P.activity P.relativeActivity P.ratio
      let u := P.history + a.history
      let g := D.item4Pair P.history u P.covarianceDirection a.1.covariance
      let V := P.V.add (x.endpoint.smul (P.activity : ℂ))
      let ε := (1 + r) * P.activity
      let R j := (D.item4AddressedOut V u g j).map (D.rem (j + 1))
      JetKernelTreeShellControl (g 0) (κ.val * Real.sqrt (Real.sqrt 2))
        (infraredScale D.shell 0) c₁ cΓ →
      (∀ j < J,
        let H : Hist (j + 1) := fun i => u i.val
        let s := infraredScale D.shell (j + 1)
        @JetSamplingKernel.Valid D.sampler D.shell (j + 2) ∧
        ‖(H (Fin.last (j + 1))).1‖ ≤ ε ∧ ‖KernelChart.z H‖ ≤ ε ∧
        (∑' i, wickJoinedNormAt ((R j).term i) κ.val b s) ≤ ENNReal.ofReal (A * ε) ∧
        ∃ G : JetKernelOneStepPairingData D.p,
          g (j + 1) = rescalePairing G (1 + KernelChart.z H) ∧
          match D.loc with
          | .taylor => Nonempty (JetKernelTreeShellControl G (κ.val * Real.sqrt (Real.sqrt 2)) s c₁ cΓ)
          | .sine => Nonempty (SineBranchShellControl G κ.val s c₁ cΓ M)) →
      ∀ v : Item4EndpointCoordinates D.p Q J, P.RestrictedMass x v δ κ.val b C 0

/-- Every shell-zero birth obeys the restricted output mass at every
observation depth. Endpoint marks keep their own direction activity;
unary and branching covariance marks retain respectively one and two
moving endpoint factors. The initial tag and the kind of covariance
mark restrict the same family of ordered suffix addresses. -/
theorem KernelChart.item4_initialRestrictedMass_of_widePrefix (D : KernelChart) :
    ∃ cap : ℝ, 0 < cap ∧ ∀ (κ : {x : ℝ // 0 < x}), κ.val ≤ cap →
      ∃ Ctrim : ℝ, 0 < Ctrim ∧
      ∀ b c₁ cΓ M A : ℝ, 1 ≤ b → 0 < c₁ → 0 < cΓ → 1 ≤ M → 0 ≤ A →
      Real.sqrt cΓ / b ≤ 6 / 125 →
      1 / Real.sqrt 2 + 4 * (Real.sqrt ((5 / 4) * cΓ) / b) ≤ 1 →
      Ctrim * (4 * jetKernelOneStepSelfConstant * (Real.sqrt cΓ / b) ^ 2) ≤
        (jetFlowDecay - (2 : ℝ) ^ (-(15 / 16 : ℝ))) / 2 →
      ∃ C ε₀ : ℝ, 0 < C ∧ 0 < ε₀ ∧
      D.Item4InitialRestrictionAt κ b c₁ cΓ M A C ε₀ := by
  obtain ⟨cap₀, hp₀, hFirst⟩ := D.item4_firstBirthActivity_of_endpointBudget
  obtain ⟨cap₁, hp₁, hSuffix⟩ := D.item4_inheritedActivity_suffix_of_widePrefix
  refine ⟨min cap₀ cap₁, lt_min hp₀ hp₁, fun κ hκ => ?_⟩
  obtain ⟨Ctrim, hCtrim, hSuffix⟩ := hSuffix κ.val κ.property (hκ.trans (min_le_right _ _))
  refine ⟨Ctrim, hCtrim, ?_⟩
  intro b c₁ cΓ M A hb h₁ hΓ hM hA hτ hG hSelf
  obtain ⟨C₀, e₀, hC₀, he₀, hFirst⟩ := hFirst κ (hκ.trans (min_le_left _ _)) b c₁ cΓ hb h₁ hΓ hG
  obtain ⟨C₁, e₁, hC₁, he₁, hSuffix⟩ := hSuffix b c₁ cΓ M A hb h₁ hΓ hM hA hτ hSelf
  let C := C₁ * C₀
  refine ⟨C, min e₀ (e₁ / 2), mul_pos hC₁ hC₀, lt_min he₀ (half_pos he₁), ?_⟩
  intro J Q P δ r hδ hδε hP hε hr hr₁ hκQ hbQ hs hV hz hη hv T x hx a u g V ε R S hShell v
  have hε' : 0 < ε := mul_pos (by linarith only [hr]) hP
  have hεcap : ε ≤ e₁ := by
    dsimp only [ε]
    calc
      _ ≤ 2 * P.activity := mul_le_mul_of_nonneg_right (by linarith only [hr₁]) hP.le
      _ ≤ _ := by linarith only [hε.trans (min_le_right e₀ (e₁ / 2))]
  obtain ⟨hE, hU, hB⟩ := hFirst P δ hδ hδε (hε.trans (min_le_left _ _)) hκQ hbQ hs hV hz hη hv T
    x (ball_subset_ball hr₁ hx) S v
  let μ := P.activity * v.endpointNorm
  let δx := δ + P.activity * x.endpointNorm
  let d := ‖(v.pencil P.activity P.relativeActivity P.ratio).1.covariance 0‖ * P.relativeActivity 0
  have hμ : 0 ≤ μ := mul_nonneg hP.le (norm_nonneg _)
  have hδx : 0 ≤ δx := add_nonneg hδ (mul_nonneg hP.le (norm_nonneg _))
  have hd : 0 ≤ d := mul_nonneg (norm_nonneg _) hη.le
  let F (c : Item4BirthChannel) (i : Item4SuffixIx 0 (Item4SeedIx D.loc 0 c) J) :=
    D.item4OutputActivity J κ.val b (P.mark x v ⟨0, c, i⟩)
  have hRun (c : Item4BirthChannel) (q : ℝ) (hq : 0 ≤ q)
      (hSeed : (∑' i, D.item4OutputActivity 0 κ.val b ((P.seed x v 0 c).term i)) ≤ ENNReal.ofReal (C₀ * q)) :
      (∑' i, F c i) ≤ ENNReal.ofReal (C * memory (3 / 4) J 0 * q) := by
    let Z (i : Item4SuffixIx 0 (Item4SeedIx D.loc 0 c) J) :=
      D.item4Propagate V u g 0 (P.seed x v 0 c).term J i
    have h : (∑' i, D.item4OutputActivity (0 + J) κ.val b (Z i)) ≤
        ENNReal.ofReal (C₁ * (C₀ * q) * memory (3 / 4) (0 + J) 0) :=
      (hSuffix ε (C₀ * q) hε' hεcap (mul_nonneg hC₀.le hq)
        V u g J 0 (P.seed x v 0 c).term hShell hSeed J (by simp)).2
    simp only [Nat.zero_add] at h
    have he : C₁ * (C₀ * q) * memory (3 / 4) J 0 = C * memory (3 / 4) J 0 * q := by
      dsimp only [C]
      ring
    have hF (i : Item4SuffixIx 0 (Item4SeedIx D.loc 0 c) J) :
        F c i = D.item4OutputActivity J κ.val b (Z i) := by
      simp only [F, Z, Item4Pencil.mark, Fin.val_zero, Nat.sub_zero, V, u, g, a]
    exact (tsum_congr hF).le.trans (h.trans_eq (congrArg ENNReal.ofReal he))
  have hE' := hRun .endpoint μ hμ hE
  have hU' := hRun .unary (d * δx) (mul_nonneg hd hδx) (hU.trans_eq (congrArg ENNReal.ofReal (by ring)))
  have hB' := hRun .branch (d * δx ^ 2) (mul_nonneg hd (sq_nonneg δx)) (hB.trans_eq
    (congrArg ENNReal.ofReal (by ring)))
  have hU'' := hU'.trans_eq (congrArg ENNReal.ofReal (show
    C * memory (3 / 4) J 0 * (d * δx) = C * memory (3 / 4) J 0 * d * δx by ring))
  have hB'' := hB'.trans_eq (congrArg ENNReal.ofReal (show
    C * memory (3 / 4) J 0 * (d * δx ^ 2) = C * memory (3 / 4) J 0 * d * δx ^ 2 by ring))
  have hone : memory (3 / 4) 0 0 = 1 := by norm_num [memory]
  simp only [Item4Pencil.RestrictedMass, Fin.val_zero, Nat.sub_zero, ite_true, hone, mul_one]
  refine ⟨hE', ?_, hU'', hB'', fun tree => ⟨?_, ?_, ?_, ?_⟩⟩
  · exact (ENNReal.tsum_comp_le_tsum_of_injective Subtype.val_injective _).trans hE'
  · exact (ENNReal.tsum_comp_le_tsum_of_injective Subtype.val_injective _).trans hU''
  · exact (ENNReal.tsum_comp_le_tsum_of_injective Subtype.val_injective _).trans hB''
  · exact (ENNReal.tsum_comp_le_tsum_of_injective Subtype.val_injective _).trans hU''
  · exact (ENNReal.tsum_comp_le_tsum_of_injective Subtype.val_injective _).trans
      (hB''.trans_eq (congrArg ENNReal.ofReal (by dsimp only [d, δx]; ring)))

end TiltedIsing.Impl.RG.Packet3
