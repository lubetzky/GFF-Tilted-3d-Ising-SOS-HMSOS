-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5RootedCovarianceInitialCutoff
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5TaggedMass

import all TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5RootedCovarianceAdmissible
import all TiltedIsing.Impl.RG.CommonSignedTreeKernelSource
import Mathlib.Tactic

/-! # The initial branching covariance birth on admissible prefixes -/

public section

open Classical
open scoped BigOperators ENNReal

namespace TiltedIsing.Impl.RG.Packet3.Item5PrescribedExpansion

private theorem joinedEndpoint_le_of_degree {D : KernelChart} (V : JetKernel D.p)
    {κ b bWide s : ℝ} (hb : 0 ≤ b) (hbb : b ≤ bWide) (hs : 0 < s) :
    wickJoinedNormAt V κ b s ≤ wickJoinedNormAt V κ bWide s := by
  unfold wickJoinedNormAt
  apply ENNReal.tsum_le_tsum
  intro n
  apply mul_le_mul_left
  apply mul_le_mul_left
  exact ENNReal.ofReal_le_ofReal
    (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hb hbb _) (Real.rpow_nonneg hs.le _))

private theorem sourceEndpoint_le_of_degree (V : SourceWord → Raw)
    {κ b bWide s ρ : ℝ} (hb : 0 ≤ b) (hbb : b ≤ bWide) (hs : 0 < s) :
    item5EndpointMass V κ b s ρ ≤ item5EndpointMass V κ bWide s ρ := by
  unfold item5EndpointMass jointSectorMass
  refine ENNReal.tsum_le_tsum fun _ => mul_le_mul_right (ENNReal.tsum_le_tsum fun n => ?_) _
  refine iSup_mono fun _ => ENNReal.tsum_le_tsum fun _ => ENNReal.tsum_le_tsum fun _ =>
    ENNReal.tsum_le_tsum fun _ => ENNReal.ofReal_le_ofReal ?_
  have hdeg : b ^ n / n.factorial ≤ bWide ^ n / n.factorial :=
    div_le_div_of_nonneg_right (pow_le_pow_left₀ hb hbb _) (by positivity)
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hdeg (norm_nonneg _)) (Real.rpow_nonneg hs.le _))
      (pow_nonneg hs.le _)) (Real.exp_nonneg _)

private theorem KernelChart.item5ShellControl_initial_lowerRate {D : KernelChart}
    {g : JetKernelOneStepPairingData D.p} {κ κWide c₁ cΓ M : ℝ}
    (hκ : 0 ≤ κ) (hwide : κ ≤ κWide) (h : D.item5ShellControl 0 g κWide c₁ cΓ M) :
    D.item5ShellControl 0 g κ c₁ cΓ M := by
  cases hD : D.loc <;> simp only [KernelChart.item5ShellControl, hD] at h ⊢ <;>
    exact h.map fun S => S.lowerRate hκ hwide

/-- At shell zero the admissible joined endpoint budgets and the old-unit
covariance change control the original branching birth. The incoming
ratios are both one and the common constant is fixed before the
expansions and truncations. -/
theorem sourceWickCovariance_zero_env_of_admissible
    {b c₁ cΓ M ρ Cend : ℝ} (hb : 1 ≤ b) (h₁ : 0 ≤ c₁) (hΓ : 0 < cΓ)
    (hM : 0 ≤ M) (hρ : 0 < ρ) (hCend : 0 ≤ Cend)
    (hdegree : 4 * (Real.sqrt cΓ / b) ≤ 9 / 100) (m : ℕ) :
    ∃ C : ℝ, 0 < C ∧
    ∀ {D : KernelChart} (X Y : Item5PrescribedExpansion D) (J : ℕ)
      (F : Item5Cutoff) (tags : Set (Option ℕ)) {κ κWide τ bWide δ q Cz Cs η aIn : ℝ}
      {a : ℕ → ℝ}
      (hκ : 0 ≤ κ) (hτ : 0 ≤ τ) (hwide : κ + 12 * τ ≤ κWide)
      (hrate : (κ + τ) * Real.sqrt (Real.sqrt 2) ≤ κWide) (hbb : b ≤ bWide)
      (hδ : 0 ≤ δ) (hq : 0 ≤ q)
      (hδ₁ : (Item5InputComponent.all.card : ℝ) * δ ≤ 1)
      (hsmall : c₁ / cΓ * ((Item5InputComponent.all.card : ℝ) * δ) ≤ 1)
      (hX : X.Admissible κWide bWide ρ Cend Cz Cs c₁ cΓ M δ η J)
      (hY : Y.Admissible κWide bWide ρ Cend Cz Cs c₁ cΓ M δ η J)
      (hXY : X.DifferenceBudget Y κWide bWide ρ c₁ cΓ M η aIn a J)
      (hTags : Y.OrdinaryEndpointBudget κWide bWide J tags q),
      let old := X.toPrimitive.replaceBefore Y.toPrimitive 0
      let new := X.toPrimitive.replaceBefore Y.toPrimitive 1
      let s := infraredScale D.shell 0
      let A := old.sourceWickAddresses new 0 false
      let covariance (v : Σ p : Item5RelativeSourceSlot m, (A (p.atAnchor 0)).Ix) :=
        old.sourceWickMarkKind new 0 false (v.1.atAnchor 0) v.2 ≠ .child
      let keep (tag : Bool) (ts : List (Option ℕ)) := tag = true → ∃ k ∈ ts, k ∈ tags
      ∀ tag, Env (fun u v => if covariance v then item5RelativeOccurrenceRow A
        (D.item5PositiveAddressTransport.wick old new 0 false m) F
        (Item5AddressFamily.allSegmentsWeight D τ (keep tag)) κ b s (infraredScale D.shell 1) u v else 0)
        (ENNReal.ofReal (C * (if tag then q else 1) * a 0)) := by
  obtain ⟨C, hC, hstep⟩ := Item5BranchPlacementLabel.sourceWickCovariance_zero_env_of_endpointBounds
    hb h₁ hΓ hM hρ hCend hdegree m
  refine ⟨C, hC, ?_⟩
  intro D X Y J F tags κ κWide τ bWide δ q Cz Cs η aIn a hκ hτ hwide hrate hbb hδ hq hδ₁ hsmall
    hX hY hXY hTags
  have hrate₀ : 0 ≤ (κ + τ) * Real.sqrt (Real.sqrt 2) :=
    mul_nonneg (add_nonneg hκ hτ) (Real.sqrt_nonneg _)
  have hs : 0 < infraredScale D.shell 0 := div_pos D.shell.dStar.property (by positivity)
  have hb₀ : 0 ≤ b := zero_le_one.trans hb
  obtain ⟨ha, _, _, hrel⟩ := hXY.2.2.2 0 (Nat.zero_le _)
  exact hstep X Y F tags hκ hτ hwide hδ hq ha hδ₁ hsmall
    (KernelChart.item5ShellControl_initial_lowerRate hrate₀ hrate (hX.2.2.2.2.2.2 0 (Nat.zero_le _)).2.2.2.2)
    (KernelChart.item5ShellControl_initial_lowerRate hrate₀ hrate (hY.2.2.2.2.2.2 0 (Nat.zero_le _)).2.2.2.2)
    (hrel.lowerRate hrate) hX.1 hY.1 hY.2.2.2.2.1
    ((sourceEndpoint_le_of_degree _ hb₀ hbb hs).trans hY.2.2.2.2.2.1)
    ((joinedEndpoint_le_of_degree _ hb₀ hbb hs).trans hY.2.1)
    (fun h => (joinedEndpoint_le_of_degree _ hb₀ hbb hs).trans (hTags.1 h))

end TiltedIsing.Impl.RG.Packet3.Item5PrescribedExpansion
