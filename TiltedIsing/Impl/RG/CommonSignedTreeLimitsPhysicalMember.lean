-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeLimitsPhysicalMultiplierAnalytic
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem4PhysicalTaylorBounds
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT2Shell
public import TiltedIsing.Impl.RG.CommonSignedTreeBoundsKernelShellUnits
public import TiltedIsing.Impl.RG.CommonSignedTreeBoundsKernelSineBranchTuple
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT2ReferenceReserve
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT2BulkHistory
public import TiltedIsing.Impl.RG.CommonSignedTreeKernelReferencePrefix

import Mathlib.Tactic

/-! # Item 6 shell premises at the physical packet members

At the moving native charts of a packet member of small scale, the packet-member shell bounds (`physicalT2Shell_of_member`) and the old-unit
denominator bound (`physicalItem4_oldMultiplier_bounds_on_member`) discharge
the premises `hPrimitiveShell` and `hMultiplierAnalytic` of item 6 on the
wide history ball. -/

public section

open Metric

namespace TiltedIsing.Impl.RG.Packet3

open Weak51

/-- Primitive shell control is monotone in its two constants. -/
noncomputable def _root_.TiltedIsing.Impl.RG.JetKernelTreeShellControl.monoConst {p : Fin 2 → ℝ × ℝ}
    {g : JetKernelOneStepPairingData p} {κ s c₁ cΓ c₁' cΓ' : ℝ}
    (S : JetKernelTreeShellControl g κ s c₁ cΓ) (h₁ : c₁ ≤ c₁') (hΓ : cΓ ≤ cΓ') :
    JetKernelTreeShellControl g κ s c₁' cΓ' :=
  { S with
    line_pos := S.line_pos.trans_le h₁
    gram_pos := S.gram_pos.trans_le hΓ
    left_bound := fun l => (S.left_bound l).trans (mul_le_mul_of_nonneg_right
      (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_right hΓ S.scale_pos.le))
      (pow_nonneg S.scale_pos.le _))
    right_bound := fun l => (S.right_bound l).trans (mul_le_mul_of_nonneg_right
      (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_right hΓ S.scale_pos.le))
      (pow_nonneg S.scale_pos.le _))
    line_bound := fun l m => (S.line_bound l m).trans (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right h₁ (pow_nonneg S.scale_pos.le _)) S.scale_pos.le) }

/-- Every coordinate of a restricted prefix is bounded by the history. -/
theorem ordinaryLimitPrefix_norm_le {j : ℕ} (H : Hist j) (k : ℕ) (i : Fin (k + 1)) :
    ‖ordinaryLimitPrefix H k i‖ ≤ ‖H‖ := by
  unfold ordinaryLimitPrefix
  split_ifs with h
  · exact norm_le_pi_norm H _
  · simp

/-- A point of the wide ball about a history of norm at most `ε` has norm at
most `(1 + rWide) ε`. -/
theorem norm_le_of_mem_wideBall {j : ℕ} {H H' : Hist j} {ε rWide : ℝ} (hH : ‖H‖ ≤ ε)
    (hH' : H' ∈ ball H (ε * rWide)) : ‖H'‖ ≤ (1 + rWide) * ε := by
  have h1 : ‖H'‖ ≤ ‖H‖ + ‖H' - H‖ := by simpa using norm_add_le H (H' - H)
  have h2 : ‖H' - H‖ < ε * rWide := by simpa [dist_eq_norm] using hH'
  linarith

/-- `hMultiplierAnalytic` of item 6 at a packet member of small scale. The
denominator lower bound of the old-unit multiplier bound replaces the
dispersion remainder premise. -/
theorem physical_hMultiplierAnalytic_on_member (support : ℝ) (hsupport : 0 < support) :
    ∃ cap : ℝ, 0 < cap ∧
      ∀ (W : CoefficientRgCompactLiquidWeightSet) (s : {x : ℝ // 0 < x}) (b : ℝ)
        (P : VacuumPacketOneMember W support s b), s.val ≤ cap →
        ∀ (i : W.weights) (y : DressedSourceParameter s.val b),
          let A := movingNativeChart (P.O i y)
          ∀ {ε rWide : ℝ}, (1 + rWide) * ε ≤ 1 / 96 → ∀ {j : ℕ} (H : Hist j), ‖H‖ ≤ ε →
          ∀ k ≤ j, ∀ l m, AnalyticOnNhd ℂ
            (fun H' => ((physicalKernelChart A false).pair (ordinaryLimitPrefix H' k)).value l m)
            (ball H (ε * rWide)) := by
  obtain ⟨cap, hcap, hb⟩ := physicalItem4_oldMultiplier_bounds_on_member support hsupport
  refine ⟨cap, hcap, ?_⟩
  intro W s b P hs i y A ε rWide hsmall j H hH k _ l m H' hH'
  have hn : ‖H'‖ ≤ 1 / 96 := (norm_le_of_mem_wideBall hH hH').trans hsmall
  have hz : ∀ l, ‖physicalShellRatio (ordinaryLimitPrefix H' k) l‖ ≤ 1 / 96 := fun l =>
    (physicalShellRatio_ordinaryLimitPrefix_analytic k l H').2.trans hn
  refine physical_ordinaryLimitPair_analyticAt A H' (hn.trans (by norm_num)) k ?_ l m
  intro w q hq
  have h := (hb W s b P hs i y _ hz k w q).1 hq
  have ht : 0 < infraredScale (physicalNativeShellChart A).shell k :=
    div_pos (physicalNativeShellChart A).shell.dStar.property (by positivity)
  have hne : physicalItem4OldDenominator A k
      (physicalShellRatio (ordinaryLimitPrefix H' k)) w q ≠ 0 :=
    norm_pos_iff.mp (lt_of_lt_of_le (by positivity) h)
  exact hne

/-- `hPrimitiveShell` of item 6 at a packet member of small scale, with the
constants `2 c₁, 2 cΓ` of the packet-member shell bounds and any rate
`θ ≤ κ`. -/
theorem physical_hPrimitiveShell_on_member (support : ℝ) (hsupport : 0 < support) :
    ∃ S η κ c₁ cΓ : ℝ, 0 < S ∧ 0 < η ∧ 0 < κ ∧ 0 < c₁ ∧ 0 < cΓ ∧
      ∀ (W : CoefficientRgCompactLiquidWeightSet) (s : {x : ℝ // 0 < x}) (b : ℝ)
        (P : VacuumPacketOneMember W support s b), s.val ≤ S →
        ∀ (i : W.weights) (y : DressedSourceParameter s.val b),
          let A := movingNativeChart (P.O i y)
          ∀ (θ M : ℝ), 0 ≤ θ → θ ≤ κ →
          ∀ {ε rWide : ℝ}, (1 + rWide) * ε ≤ min η (1 / 96) → ∀ {j : ℕ} (H : Hist j),
          ‖H‖ ≤ ε → ∀ H' ∈ ball H (ε * rWide),
            (physicalKernelChart A false).ordinaryLimitShellBudget H' θ (2 * c₁) (2 * cΓ) M := by
  obtain ⟨I, S, η, κ, c₁, cΓ, _, hS, hη, _, hκ, hc₁, hcΓ, hT⟩ :=
    physicalT2Shell_of_member support hsupport
  refine ⟨S, η, κ, c₁, cΓ, hS, hη, hκ, hc₁, hcΓ, ?_⟩
  intro W s b P hs i y A θ M hθ hθκ ε rWide hsmall j H hH H' hH'
  have hn := (norm_le_of_mem_wideBall hH hH').trans hsmall
  have hnη : ‖H'‖ ≤ η := hn.trans (min_le_left _ _)
  have hn96 : ‖H'‖ ≤ 1 / 96 := hn.trans (min_le_right _ _)
  have hratio (n : ℕ) : ∀ k, ‖(ordinaryLimitPrefix H' n k).2‖ ≤ η := fun k =>
    (norm_snd_le _).trans ((ordinaryLimitPrefix_norm_le H' n k).trans hnη)
  have hpair (n : ℕ) : Nonempty (JetKernelTreeShellControl
      ((physicalKernelChart A false).pair (ordinaryLimitPrefix H' n)) κ
      (infraredScale (physicalKernelChart A false).shell n) c₁ cΓ) :=
    (hT W s b P hs i y n (ordinaryLimitPrefix H' n) (hratio n)).2.2.2.2.1.1.2
  refine ⟨?_, ?_⟩
  · obtain ⟨S₀⟩ := hpair 0
    exact ⟨(S₀.lowerRate hθ hθκ).monoConst (by linarith) (by linarith)⟩
  · intro k _
    obtain ⟨Sk⟩ := hpair (k + 1)
    have hz : ‖KernelChart.z (ordinaryLimitPrefix H' (k + 1))‖ ≤ 1 / 96 :=
      (norm_snd_le _).trans ((ordinaryLimitPrefix_norm_le H' (k + 1) _).trans hn96)
    exact ⟨((physicalKernelChart A false).oldUnitPair_shellControl _ Sk hz).lowerRate hθ hθκ⟩

/-- `hReferenceDivisor` of item 6 at a packet member of small scale, from the
magnitude bound of the physical reference scalar, on every wide ball
of radius at most `min r η (2K)⁻¹` in history norm. -/
theorem physical_hReferenceDivisor_on_member (support : ℝ) (hsupport : 0 < support) :
    ∃ S ρ : ℝ, 0 < S ∧ 0 < ρ ∧
      ∀ (W : CoefficientRgCompactLiquidWeightSet) (s : {x : ℝ // 0 < x}) (b : ℝ)
        (P : VacuumPacketOneMember W support s b), s.val ≤ S →
        ∀ (i : W.weights) (y : DressedSourceParameter s.val b),
          let A := movingNativeChart (P.O i y)
          ∀ {ε rWide : ℝ}, (1 + rWide) * ε ≤ ρ → ∀ {j : ℕ} (H : Hist j), ‖H‖ ≤ ε →
          ∀ H' ∈ ball H (ε * rWide),
            (1 / 2 : ℝ) ≤ ‖1 + physicalT2ReferenceScalar A j (quarticPrefix H') (ratioPrefix H')‖ := by
  obtain ⟨S, η, r, K, M, hS, hη, _, hr, hK, _, hT⟩ :=
    physicalT2_referenceMagnitude_of_member support hsupport
  refine ⟨S, min (min r η) (2 * K)⁻¹, hS, lt_min (lt_min hr hη) (by positivity), ?_⟩
  intro W s b P hs i y A ε rWide hsmall j H hH H' hH'
  have hn := (norm_le_of_mem_wideBall hH hH').trans hsmall
  have hnr : ‖H'‖ ≤ r := hn.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hnη : ‖H'‖ ≤ η := hn.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hnK : ‖H'‖ ≤ (2 * K)⁻¹ := hn.trans (min_le_right _ _)
  have hq : ∀ k, ‖quarticPrefix H' k‖ ≤ ‖H'‖ := fun k =>
    ((norm_snd_le _).trans ((norm_snd_le _).trans (norm_fst_le _))).trans
      (norm_le_pi_norm H' k)
  have hz : ∀ k, ‖ratioPrefix H' k‖ ≤ η := fun k =>
    ((norm_snd_le _).trans (norm_le_pi_norm H' k)).trans hnη
  have href := (hT W s b P hs i y).2 j (quarticPrefix H') (ratioPrefix H') ‖H'‖
    (norm_nonneg _) hnr hq hz
  have hKe : K * ‖H'‖ ≤ 1 / 2 := by
    have h := mul_le_mul_of_nonneg_left hnK hK.le
    have he : K * (2 * K)⁻¹ = 1 / 2 := by field_simp
    linarith
  have h1 := norm_sub_norm_le (1 : ℂ) (-physicalT2ReferenceScalar A j (quarticPrefix H')
    (ratioPrefix H'))
  rw [sub_neg_eq_add, norm_neg, norm_one] at h1
  linarith

/-- The consumer premise `SourceRGShellBounds` along the generated physical
shells at a packet member of small scale, from the packet-member shell
bounds, once the generated history through shell `j` has norm at most `η`. -/
theorem physical_generatedSourceShells_on_member (support : ℝ) (hsupport : 0 < support) :
    ∃ S η κ c₁ cΓ : ℝ, 0 < S ∧ 0 < η ∧ 0 < κ ∧ 0 < c₁ ∧ 0 < cΓ ∧
      ∀ (W : CoefficientRgCompactLiquidWeightSet) (s : {x : ℝ // 0 < x}) (b : ℝ)
        (P : VacuumPacketOneMember W support s b), s.val ≤ S →
        ∀ (i : W.weights) (y : DressedSourceParameter s.val b),
          let A := movingNativeChart (P.O i y)
          ∀ (V : JetKernel A.shell.p) (j : ℕ),
          ‖(PhysicalT2BulkHistory.state A V j).1‖ ≤ η →
          ∀ k < j + 1, SourceRGShellBounds (physicalNativeShellChart A) k κ c₁ cΓ
            (PhysicalT2BulkHistory.shells A V k) := by
  obtain ⟨I, S, η, κ, c₁, cΓ, _, hS, hη, _, hκ, hc₁, hcΓ, hT⟩ :=
    physicalT2Shell_of_member support hsupport
  refine ⟨S, η, κ, c₁, cΓ, hS, hη, hκ, hc₁, hcΓ, ?_⟩
  intro W s b P hs i y A V j hH k hk
  have hratio : ∀ l, ‖((PhysicalT2BulkHistory.state A V k).1 l).2‖ ≤ η := by
    intro l
    have e1 := (physicalKernelChart A false).referenceGenerated_prefix_eq
      (physicalT2ReferenceScalar A) V
      (jetFlowLocalEncode (V.localReadout (infraredScale (physicalKernelChart A false).shell 0)))
      k l
    have e2 := (physicalKernelChart A false).referenceGenerated_prefix_eq
      (physicalT2ReferenceScalar A) V
      (jetFlowLocalEncode (V.localReadout (infraredScale (physicalKernelChart A false).shell 0)))
      j ⟨l.val, by omega⟩
    have he : (PhysicalT2BulkHistory.state A V k).1 l =
        (PhysicalT2BulkHistory.state A V j).1 ⟨l.val, by omega⟩ := by
      change _ = _
      exact e1.trans e2.symm
    rw [he]
    exact (norm_snd_le _).trans ((norm_le_pi_norm _ _).trans hH)
  exact (hT W s b P hs i y k _ hratio).2.2.2.2.1

end TiltedIsing.Impl.RG.Packet3
