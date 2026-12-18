-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeLimitsSourceEndpointGeometry
public import TiltedIsing.Impl.RG.CommonSignedTreeLimitsJoinedEndpoint
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5ProductionConclusion

import Mathlib.Tactic

/-! # Endpoint-cutoff comparison for the production source recursion -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Filter
open scoped ENNReal

namespace Item5PrescribedExpansion

variable {D : KernelChart}

/-- Cut both actual endpoints before the signed expansion. All
prescribed local and shell tables are evaluated at the same parameters. -/
@[expose] noncomputable def truncateEndpoints (X : Item5PrescribedExpansion D) (N : ℕ) :
    Item5PrescribedExpansion D :=
  { X with ordinary := X.ordinary.truncate N
           initial := sourceEndpointTruncate X.initial (infraredScale D.shell 0) N }

private theorem truncatedEndpointMass_le (U : PosWord → Raw) (N : ℕ) (κ b s ρ : ℝ) :
    item5EndpointMass (Item5Expansion.positiveWords (sourceEndpointTruncate U s N)) κ b s ρ ≤
      item5EndpointMass (Item5Expansion.positiveWords U) κ b s ρ := by
  unfold item5EndpointMass
  refine ENNReal.tsum_le_tsum fun m => mul_le_mul_right (ENNReal.tsum_le_tsum fun n => ?_) _
  unfold jointSectorMass
  refine iSup_mono fun y => ENNReal.tsum_le_tsum fun e =>
    ENNReal.tsum_le_tsum fun a => ENNReal.tsum_le_tsum fun x => ?_
  cases he : List.ofFn e.val with
  | nil => simp [Item5Expansion.positiveWords]
  | cons f fs =>
    simp only [Item5Expansion.positiveWords, sourceEndpointTruncate]
    split_ifs
    · exact le_rfl
    · simp

private theorem truncateJoinedNorm_le (V : JetKernel D.p) (N : ℕ) (κ b s : ℝ)
    (hs : 0 ≤ s) :
    wickJoinedNormAt (V.truncate N) κ b s ≤ wickJoinedNormAt V κ b s := by
  have h : wickJoinedReweight (V.truncate N) κ s = (wickJoinedReweight V κ s).truncate N := by
    apply JetKernel.ext_value
    funext n a x
    simp only [wickJoinedReweight, JetKernel.truncate]
    split_ifs <;> simp
  rw [← wickJoinedReweight_normAt (V.truncate N) κ b s hs, h,
    ← wickJoinedReweight_normAt V κ b s hs]
  exact (wickJoinedReweight V κ s).truncate_normAt_le N κ b s

/-- The marked degree and range cutoff preserves admissibility at any
production reserve. -/
theorem truncateEndpoints_admissible_of_admissible (X : Item5PrescribedExpansion D)
    {κ b ρ Cend Cz Cs c₁ cΓ M δ η : ℝ}
    {j : ℕ} (hX : X.Admissible κ b ρ Cend Cz Cs c₁ cΓ M δ η j) (N : ℕ) :
    (X.truncateEndpoints N).Admissible κ b ρ Cend Cz Cs c₁ cΓ M δ η j := by
  obtain ⟨h₀, hOrd, hLaw, hSym, hTrans, hMass, hShell⟩ := hX
  have hs : 0 < infraredScale D.shell 0 := div_pos D.shell.dStar.property (by positivity)
  refine ⟨h₀, (truncateJoinedNorm_le X.ordinary N κ b _ hs.le).trans hOrd,
    sourceEndpointTruncate_law_of_sourceLaw hLaw _ _,
    sourceEndpointTruncate_symmetry_of_sourceSymmetry hSym _ _,
    sourceEndpointTruncate_translation_of_sourceTranslation hTrans _ _, ?_, hShell⟩
  exact (truncatedEndpointMass_le X.initial N κ b _ ρ).trans hMass

/-- The literal endpoint cutoff has zero primitive shell activity.
Its only difference costs are the two discarded endpoint masses. -/
theorem truncateEndpoints_differenceBudget_of_tail (X : Item5PrescribedExpansion D)
    {κ b ρ c₁ cΓ M η aIn : ℝ} {j N : ℕ} (haIn : 0 ≤ aIn)
    (hOrd : wickJoinedNormAt (X.ordinary.truncationTail N) κ b (infraredScale D.shell 0) ≤
      ENNReal.ofReal aIn)
    (hTail : item5EndpointMass
      (sourceTruncationTail (Item5Expansion.positiveWords X.initial) (infraredScale D.shell 0) N)
        κ b (infraredScale D.shell 0) ρ ≤ ENNReal.ofReal aIn) :
    X.DifferenceBudget (X.truncateEndpoints N) κ b ρ c₁ cΓ M η aIn (fun _ => 0) j := by
  refine ⟨haIn, ?_, ?_, ?_⟩
  · have h : X.ordinary.add ((X.ordinary.truncate N).smul (-1)) =
        X.ordinary.truncationTail N := by
      apply JetKernel.ext_value
      funext n a x
      simp only [JetKernel.add, JetKernel.smul, JetKernel.truncate, JetKernel.truncationTail]
      split_ifs <;> simp
    rw [show (X.truncateEndpoints N).ordinary = X.ordinary.truncate N from rfl, h]
    exact hOrd
  · simpa only [truncateEndpoints, sourceEndpointTruncate_difference] using hTail
  · intro t _
    refine ⟨le_rfl, ?_, ?_, ?_⟩
    · simp [truncateEndpoints]
    · intro e v w
      simp [truncateEndpoints]
    · intro α β _
      simp [truncateEndpoints]

end Item5PrescribedExpansion

/-- The production scalar, sourced remainder and positive beta obey
the item-5 bounds against the actual cutoff endpoint. A single cutoff
works across all admissible expansions and depths for the prescribed
endpoint error activity. The marked source endpoint has the wider
input weights `κStrong,bStrong`; its source radius is unchanged. -/
theorem KernelChart.sourceEndpoint_observationExhaustion_of_valid (D : KernelChart)
    (c₁ cΓ M κ₀ ℓ ρ Cend Cz Cs : ℝ)
    (hValid : ∀ j, D.sampler.Valid D.shell (j + 1))
    (hc₁ : 0 < c₁) (hcΓ : 0 < cΓ) (hM : 1 ≤ M) (hκ₀ : 0 < κ₀)
    (hℓ₀ : 0 < ℓ) (hℓ : ℓ ≤ 1 / 192) (hρ : 0 < ρ)
    (hCend : 0 < Cend) (hCz : 0 ≤ Cz) (hCs : 0 < Cs) :
    ∃ κOut κWide bOut bWide δ₀ η₀ : ℝ,
      0 < κOut ∧ κOut ≤ κWide ∧ κWide ≤ κ₀ ∧
      1 ≤ bOut ∧ bOut ≤ bWide ∧ 0 < δ₀ ∧ 0 < η₀ ∧
      ∀ m : ℕ, 0 < m → ∃ Cₘ : ℝ, 0 < Cₘ ∧
      ∀ κStrong bStrong B ε : ℝ, κWide < κStrong → bWide < bStrong → 0 < ε →
      ∀ᶠ N : ℕ in atTop, ∀ (X : Item5PrescribedExpansion D) (δ η : ℝ) (j : ℕ),
        0 ≤ δ → δ ≤ δ₀ → 0 ≤ η → η ≤ η₀ →
        X.Admissible κWide bWide ρ Cend Cz Cs c₁ cΓ M δ η j →
        wickJoinedNormAt X.ordinary κStrong bStrong (infraredScale D.shell 0) ≤ ENNReal.ofReal B →
        item5EndpointMass (Item5Expansion.positiveWords X.initial) κStrong bStrong
          (infraredScale D.shell 0) ρ ≤ ENNReal.ofReal B →
        X.ObservationBounds (X.truncateEndpoints N) κOut bOut Cₘ η m j ε (fun _ => 0) := by
  have h := D.item5_of_valid c₁ cΓ M κ₀ ℓ ρ Cend Cz Cs hValid hc₁ hcΓ hM hκ₀ hℓ₀ hℓ hρ hCend hCz hCs
  obtain ⟨κ, κWide, b, bWide, δ₀, η₀, τ, hκ, hκw, hκcap, _, _, hb, _, hbw,
    hδ, _, hη, hObs⟩ := h
  have hOut : 1 ≤ (2 : ℝ) ^ (5 / 2 : ℝ) * b :=
    one_le_mul_of_one_le_of_one_le
      (Real.one_le_rpow (by norm_num) (by norm_num)) hb
  refine ⟨Real.sqrt 2 * κ, κWide, (2 : ℝ) ^ (5 / 2 : ℝ) * b, bWide, δ₀, η₀,
    by positivity, hκw, hκcap, hOut, hbw, hδ, hη, ?_⟩
  intro m hm
  obtain ⟨Cₘ, hC, hBound⟩ := hObs m hm
  refine ⟨Cₘ, hC, ?_⟩
  intro κStrong bStrong B ε hk hb' hε
  have hbWide : 0 ≤ bWide := (zero_le_one.trans hOut).trans hbw
  have hs : 0 < infraredScale D.shell 0 := div_pos D.shell.dStar.property (by positivity)
  filter_upwards [eventually_truncationTail_wickJoinedNormAt_lt_of_reserve
    (p := D.p) (B := B) hk hbWide hb' hs hε,
    eventually_item5EndpointMass_sourceTruncationTail_lt_of_reserve ρ
    (B := B) hk hbWide hb' hs hε] with N hNo hNs
  intro X δ η j hδ₁ hδ₂ hη₁ hη₂ hX hOrd hMass
  have hY := X.truncateEndpoints_admissible_of_admissible hX N
  have hDiff : X.DifferenceBudget (X.truncateEndpoints N) κWide bWide ρ c₁ cΓ M η ε
      (fun _ => 0) j := X.truncateEndpoints_differenceBudget_of_tail hε.le
    (hNo X.ordinary hOrd).le (hNs (Item5Expansion.positiveWords X.initial) hMass).le
  exact (hBound X _ δ η j ε (fun _ => 0) hδ₁ hδ₂ hη₁ hη₂ hX hY hDiff).2.2.2

end TiltedIsing.Impl.RG.Packet3
