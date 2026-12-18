-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ConditionalRenormalizedTreesUniformStatements
public import TiltedIsing.Impl.RG.CriticalFlowSampledCausalBeta
import TiltedIsing.Impl.RG.JetKernelTreeLocalZeroTerms
import TiltedIsing.Impl.RG.CriticalFlowComplexHistory
import Mathlib.Tactic

/-! # Initial-endpoint comparison in the critical force, the proof of Theorem 5.25 [`thm:critical-flow-fixed-dispersion`] -/

public section
open Classical
open scoped ENNReal
namespace TiltedIsing.Impl.RG

private theorem normalized_zero {p : Fin 2 → ℝ × ℝ} (ζ : ℂ) :
    (JetKernel.zero p).normalize ζ = JetKernel.zero p := by
  apply JetKernel.ext_value
  funext n a x
  exact mul_zero _

private theorem local_zero_readout (p : Fin 2 → ℝ × ℝ) (s : ℝ) :
    jetFlowLocalEncode ((JetKernel.zero p).localReadout s) = 0 := by
  apply Prod.ext
  · funext w
    simp [jetFlowLocalEncode, JetKernel.localReadout, JetKernel.symbol, JetKernel.zero]
  · apply Prod.ext
    · funext w a
      simp [jetFlowLocalEncode, JetKernel.localReadout, JetKernel.zero, JetKernel.symbol]
    · simp [jetFlowLocalEncode, JetKernel.localReadout, JetKernel.symbol, JetKernel.zero]

private theorem trim_zero [sampler : JetSamplingKernel]
    (p : Fin 2 → ℝ × ℝ) (S : InfraredShellData) (j : ℕ) :
    (JetKernel.zero p).trim S j = JetKernel.zero p :=
  (JetKernel.zero p).trim_eq_zero_of_onsite_quadratic_zeroJets
    (fun _ _ _ _ => rfl) (fun _ _ _ h => (h rfl).elim) S j

private theorem sampled_trim_zero (D : AdaptedInfraredCutoffData) (j : ℕ) :
    let _ : JetSamplingKernel := jetF54SamplingKernel D
    (JetKernel.zero D.shell.p).trim D.shell j = JetKernel.zero D.shell.p :=
  @trim_zero (jetF54SamplingKernel D) D.shell.p D.shell j

private theorem source_self_zero
    (D : AdaptedInfraredCutoffData) (g : SourceRGNormalizedShells) (j : ℕ)
    (t : (sourceRGIntegration D g).selfDatum j) :
    (sourceRGIntegration D g).self j t (JetKernel.zero D.shell.p) = JetKernel.zero D.shell.p :=
  jetKernelTreeCanonicalSelf_zero (sourceRGShellPairing D (g j)) t

set_option backward.isDefEq.respectTransparency false in
private theorem source_branch_zero
    (D : AdaptedInfraredCutoffData) (g : SourceRGNormalizedShells) (j : ℕ)
    {I : Type} (K : I → JetKernel D.shell.p) (ζ : ℂ)
    (t : JetKernelTreeBranchingIndex (sourceRGIntegration D g) j I)
    (i : Fin (t.1 + 2)) (hi : K (t.2.2 i) = JetKernel.zero D.shell.p) :
    jetKernelTreeBranchingTerm (sourceRGIntegration D g) j K ζ t = JetKernel.zero D.shell.p := by
  apply JetKernel.ext_value
  funext n a x
  have hz := JetKernel.oneStepColorContraction_value_zero_of_input_zero
    (sourceRGShellPairing D (g j)) t.2.1 (fun l => K (t.2.2 l)) i (by rw [hi]; exact fun _ _ _ => rfl) n a x
  change ζ⁻¹ ^ (n / 2) * (((t.1 + 2).factorial : ℂ)⁻¹ * _) = 0
  change ((sourceRGIntegration D g).branching j (t.1 + 2) t.2.1
    (fun l => K (t.2.2 l))).value n a x = 0 at hz
  rw [hz, mul_zero, mul_zero]

private theorem source_branch_congr {p : Fin 2 → ℝ × ℝ}
    (G : JetKernelIntegration p) (j : ℕ) {I : Type} (K L : I → JetKernel p) (ζ : ℂ)
    (t : JetKernelTreeBranchingIndex G j I) (h : ∀ i, K (t.2.2 i) = L (t.2.2 i)) :
    jetKernelTreeBranchingTerm G j K ζ t = jetKernelTreeBranchingTerm G j L ζ t :=
  congrArg (fun F => ((G.branching j (t.1 + 2) t.2.1 F).smul _).normalize ζ) (funext h)

-- Check one root with abstract child families and a fixed sampler.
-- Congruence transports the child equalities through each operation.
set_option backward.isDefEq.respectTransparency false in
private theorem sampled_step_initial_partition_of_zero_rules [sampler : JetSamplingKernel]
    {p : Fin 2 → ℝ × ℝ} (G : JetKernelIntegration p) (S : InfraredShellData) (j : ℕ)
    (l : JetLocalCoefficients) (ζ : ℂ) {I : Type} (Z V : I → JetKernel p)
    (hasInitial : I → Prop)
    (hself : ∀ t, G.self j t (JetKernel.zero p) = JetKernel.zero p)
    (hbranch : ∀ (K : JetKernelTreeLocalIndex ⊕ I → JetKernel p)
      (t : JetKernelTreeBranchingIndex G j (JetKernelTreeLocalIndex ⊕ I))
      (i : Fin (t.1 + 2)), K (t.2.2 i) = JetKernel.zero p →
      jetKernelTreeBranchingTerm G j K ζ t = JetKernel.zero p)
    (ih : ∀ t, (hasInitial t → Z t = JetKernel.zero p) ∧
      (¬ hasInitial t → V t = Z t)) :
    let selected : JetKernelTreePositiveStepIndex G j I → Prop :=
      Sum.elim hasInitial (Sum.elim (fun t => hasInitial t.2)
        (fun t => ∃ i u, t.2.2 i = Sum.inr u ∧ hasInitial u))
    ∀ t, (selected t → jetKernelTreeSampledPositiveStepTerm G S j Z (infraredScale S j) l ζ t =
      JetKernel.zero p) ∧
      (¬ selected t → jetKernelTreeSampledPositiveStepTerm G S j V (infraredScale S j) l ζ t =
        jetKernelTreeSampledPositiveStepTerm G S j Z (infraredScale S j) l ζ t) := by
  let normalize (K : JetKernel p) := K.normalize ζ
  let trim (K : JetKernel p) := @JetKernel.trim sampler p K S (j + 1)
  let input (K : I → JetKernel p) := jetKernelTreeInputFamily (infraredScale S j) l K
  dsimp only
  rintro (t | (t | t))
  · exact ⟨fun ht => (congrArg normalize ((ih t).1 ht)).trans (normalized_zero ζ),
      fun ht => congrArg normalize ((ih t).2 ht)⟩
  · let self (K : JetKernel p) := G.self j t.1 K
    constructor
    · intro ht
      have hz : self (Z t.2) = JetKernel.zero p :=
        (congrArg self ((ih t.2).1 ht)).trans (hself t.1)
      exact (congrArg trim ((congrArg normalize hz).trans (normalized_zero ζ))).trans
        (trim_zero p S (j + 1))
    · intro ht
      exact congrArg (fun K => trim (normalize (self K))) ((ih t.2).2 ht)
  · constructor
    · rintro ⟨i, u, he, hu⟩
      have hz : input Z (t.2.2 i) = JetKernel.zero p :=
        (congrArg (input Z) he).trans ((ih u).1 hu)
      exact (congrArg trim (hbranch (input Z) t i hz)).trans (trim_zero p S (j + 1))
    · intro ht
      refine congrArg trim (source_branch_congr G j (input V) (input Z) ζ t ?_)
      intro i
      cases he : t.2.2 i with
      | inl u => rfl
      | inr u => exact (ih u).2 (fun hu => ht ⟨i, u, he, hu⟩)

-- Selection at the successor is the one-step selection on its children.
private theorem tree_hasInitial_succ {p : Fin 2 → ℝ × ℝ}
    (G : JetKernelIntegration p) (j : ℕ)
    (t : JetKernelTreePositiveIndex G Unit (j + 1)) :
    JetKernelTreeHasInitial G Unit (j + 1) t =
      Sum.elim (JetKernelTreeHasInitial G Unit j)
        (Sum.elim (fun u => JetKernelTreeHasInitial G Unit j u.2)
          (fun u => ∃ i v, u.2.2 i = Sum.inr v ∧ JetKernelTreeHasInitial G Unit j v)) t := by
  rcases t with (t | (t | t)) <;> rfl

set_option backward.isDefEq.respectTransparency false in
private theorem sampled_positive_partition_of_zero_rules [sampler : JetSamplingKernel]
    {p : Fin 2 → ℝ × ℝ} (G : JetKernelIntegration p) (S : InfraredShellData)
    (H : JetKernelPrescribedHistory) (Z₀ V₀ : Unit → JetKernel p)
    (hzero : ∀ u, Z₀ u = JetKernel.zero p)
    (hself : ∀ j t, G.self j t (JetKernel.zero p) = JetKernel.zero p)
    (hbranch : ∀ j {I : Type} (K : I → JetKernel p) (t : JetKernelTreeBranchingIndex G j I)
      (i : Fin (t.1 + 2)), K (t.2.2 i) = JetKernel.zero p →
      jetKernelTreeBranchingTerm G j K (H.normalization j) t = JetKernel.zero p) :
    ∀ j (t : JetKernelTreePositiveIndex G Unit j),
      (JetKernelTreeHasInitial G Unit j t →
        jetKernelTreeSampledPositiveFamily G S H Z₀ j t = JetKernel.zero p) ∧
      (¬ JetKernelTreeHasInitial G Unit j t →
        jetKernelTreeSampledPositiveFamily G S H V₀ j t =
          jetKernelTreeSampledPositiveFamily G S H Z₀ j t) := by
  intro j
  induction j with
  | zero =>
    intro t
    exact ⟨fun _ => hzero t, fun h => (h trivial).elim⟩
  | succ j ih =>
    intro t
    rw [tree_hasInitial_succ]
    exact sampled_step_initial_partition_of_zero_rules G S j (H.localCoefficients j)
      (H.normalization j) (jetKernelTreeSampledPositiveFamily G S H Z₀ j)
      (jetKernelTreeSampledPositiveFamily G S H V₀ j) (JetKernelTreeHasInitial G Unit j)
      (hself j) (fun K u i hi => hbranch j K u i hi) ih t

set_option backward.isDefEq.respectTransparency false in
private theorem source_irrelevant_initial_partition
    (D : AdaptedInfraredCutoffData) (g : SourceRGNormalizedShells)
    (H : JetKernelPrescribedHistory) (V : JetKernel D.shell.p) :
    ∀ j (t : JetKernelTreePositiveIndex (sourceRGIntegration D g) Unit j),
      (JetKernelTreeHasInitial (sourceRGIntegration D g) Unit j t →
        sourceRGSampledIrrelevantTree D g H (JetKernel.zero D.shell.p) j t = JetKernel.zero D.shell.p) ∧
      (¬ JetKernelTreeHasInitial (sourceRGIntegration D g) Unit j t →
        sourceRGSampledIrrelevantTree D g H V j t =
          sourceRGSampledIrrelevantTree D g H (JetKernel.zero D.shell.p) j t) :=
  @sampled_positive_partition_of_zero_rules (jetF54SamplingKernel D) D.shell.p
    (sourceRGIntegration D g) D.shell H
    (fun _ => @JetKernel.trim (jetF54SamplingKernel D) D.shell.p
      (JetKernel.zero D.shell.p) D.shell 0)
    (fun _ => @JetKernel.trim (jetF54SamplingKernel D) D.shell.p V D.shell 0)
    (fun _ => sampled_trim_zero D 0) (source_self_zero D g)
    (fun j {I} K t i hi => source_branch_zero D g j (I := I) K (H.normalization j) t i hi)

/-- A beta root contains an initial remainder exactly when an input tree does. -/
@[expose] def sourceRGBetaRootHasInitial
    (D : AdaptedInfraredCutoffData) (g : SourceRGNormalizedShells) (j : ℕ) :
    JetKernelTreeContractedRootIndex (sourceRGIntegration D g) j
      (JetKernelTreeLocalIndex ⊕ JetKernelTreePositiveIndex (sourceRGIntegration D g) Unit j) → Prop :=
  Sum.elim (fun t => sourceRGBetaInputHasInitial g j t.2)
    (fun t => ∃ i, sourceRGBetaInputHasInitial g j (t.2.2 i))

-- Use the same child equalities for both kinds of untrimmed beta root.
set_option backward.isDefEq.respectTransparency false in
private theorem beta_root_initial_partition_of_zero_rules
    {p : Fin 2 → ℝ × ℝ} (G : JetKernelIntegration p) (j : ℕ) {I : Type}
    (Z V : I → JetKernel p) (ζ : ℂ) (hasInitial : I → Prop)
    (hself : ∀ t, G.self j t (JetKernel.zero p) = JetKernel.zero p)
    (hbranch : ∀ (t : JetKernelTreeBranchingIndex G j I) (i : Fin (t.1 + 2)),
      Z (t.2.2 i) = JetKernel.zero p →
      jetKernelTreeBranchingTerm G j Z ζ t = JetKernel.zero p)
    (hinput : ∀ u, (hasInitial u → Z u = JetKernel.zero p) ∧
      (¬ hasInitial u → V u = Z u)) :
    let selected : JetKernelTreeContractedRootIndex G j I → Prop :=
      Sum.elim (fun t => hasInitial t.2) (fun t => ∃ i, hasInitial (t.2.2 i))
    ∀ t, (selected t → jetKernelTreeContractedRootTerm G j Z ζ t = JetKernel.zero p) ∧
      (¬ selected t → jetKernelTreeContractedRootTerm G j V ζ t =
        jetKernelTreeContractedRootTerm G j Z ζ t) := by
  let normalize (K : JetKernel p) := K.normalize ζ
  dsimp only
  rintro (t | t)
  · let self (K : JetKernel p) := G.self j t.1 K
    constructor
    · intro ht
      have hz : self (Z t.2) = JetKernel.zero p :=
        (congrArg self ((hinput t.2).1 ht)).trans (hself t.1)
      exact (congrArg normalize hz).trans (normalized_zero ζ)
    · intro ht
      exact congrArg (fun K => normalize (self K)) ((hinput t.2).2 ht)
  · constructor
    · rintro ⟨i, hi⟩
      exact hbranch t i ((hinput _).1 hi)
    · intro ht
      exact source_branch_congr G j V Z ζ t (fun i => (hinput _).2 (fun hi => ht ⟨i, hi⟩))

private theorem tree_input_initial_partition_of_child_partition
    {p : Fin 2 → ℝ × ℝ} {I : Type} (s : ℝ) (l : JetLocalCoefficients)
    (Z V : I → JetKernel p) (hasInitial : I → Prop)
    (h : ∀ t, (hasInitial t → Z t = JetKernel.zero p) ∧ (¬ hasInitial t → V t = Z t)) :
    let selected : JetKernelTreeLocalIndex ⊕ I → Prop := Sum.elim (fun _ => False) hasInitial
    ∀ u, (selected u → jetKernelTreeInputFamily s l Z u = JetKernel.zero p) ∧
      (¬ selected u → jetKernelTreeInputFamily s l V u = jetKernelTreeInputFamily s l Z u) := by
  dsimp only
  rintro (u | u)
  · exact ⟨False.elim, fun _ => rfl⟩
  · exact h u

private theorem source_beta_input_initial_partition
    (D : AdaptedInfraredCutoffData) (g : SourceRGNormalizedShells)
    (H : JetKernelPrescribedHistory) (V : JetKernel D.shell.p) (j : ℕ)
    (u : JetKernelTreeLocalIndex ⊕ JetKernelTreePositiveIndex (sourceRGIntegration D g) Unit j) :
    (sourceRGBetaInputHasInitial g j u →
      sourceRGTreeInput D g H (JetKernel.zero D.shell.p) j u = JetKernel.zero D.shell.p) ∧
    (¬ sourceRGBetaInputHasInitial g j u →
      sourceRGTreeInput D g H V j u = sourceRGTreeInput D g H (JetKernel.zero D.shell.p) j u) :=
  tree_input_initial_partition_of_child_partition (infraredScale D.shell j) (H.localCoefficients j)
    (sourceRGSampledIrrelevantTree D g H (JetKernel.zero D.shell.p) j)
    (sourceRGSampledIrrelevantTree D g H V j)
    (JetKernelTreeHasInitial (sourceRGIntegration D g) Unit j)
    (source_irrelevant_initial_partition D g H V j) u

/-- Deleting the initial remainder kills exactly the terms selected for the
initial-endpoint comparison, while the other root kernels agree termwise. -/
theorem sourceRGBetaTree_initial_partition
    (D : AdaptedInfraredCutoffData) (g : SourceRGNormalizedShells)
    (H : JetKernelPrescribedHistory) (V : JetKernel D.shell.p) (j : ℕ) (t) :
    (sourceRGBetaRootHasInitial D g j t →
      sourceRGBetaTree D g H (JetKernel.zero D.shell.p) j t = JetKernel.zero D.shell.p) ∧
    (¬ sourceRGBetaRootHasInitial D g j t →
      sourceRGBetaTree D g H V j t =
        sourceRGBetaTree D g H (JetKernel.zero D.shell.p) j t) :=
  beta_root_initial_partition_of_zero_rules (sourceRGIntegration D g) j
    (sourceRGTreeInput D g H (JetKernel.zero D.shell.p) j) (sourceRGTreeInput D g H V j)
    (H.normalization j) (sourceRGBetaInputHasInitial g j) (source_self_zero D g j)
    (fun u i => source_branch_zero D g j (sourceRGTreeInput D g H (JetKernel.zero D.shell.p) j)
      (H.normalization j) u i) (source_beta_input_initial_partition D g H V j) t

-- Read both kernels in both charts before specializing the causal history.
private theorem local_readout_sub_of_halfScale
    {p : Fin 2 → ℝ × ℝ} (U W : JetKernel p) (s sHalf : ℝ)
    (hscale : sHalf = s / 2) (a b : JetLocalCoefficients) (correction : Fin 2 → Fin 2 → ℂ) :
    let inner (K : JetKernel p) :=
      let B := K.localReadout sHalf
      jetFlowLocalEncode ⟨fun w => B.nu w - 2 * a.nu w,
        fun w i => B.slope w i - a.slope w i - correction w i, B.quartic - a.quartic⟩
    let outer (K : JetKernel p) :=
      let B := K.localReadout s
      jetFlowLocalEncode ⟨fun w => B.nu w - b.nu w,
        fun w i => B.slope w i - b.slope w i, B.quartic - b.quartic⟩
    let Δ := outer U - outer W
    inner U - inner W = ((2 : ℂ) • Δ.1, Δ.2) := by
  subst sHalf
  dsimp only
  apply Prod.ext
  · funext w
    simp only [jetFlowLocalEncode, Prod.fst_sub, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
      criticalComplexLocalReadout_halfScale_mass]
    ring
  · apply Prod.ext
    · funext w i
      simp only [jetFlowLocalEncode, JetKernel.localReadout, Prod.snd_sub, Prod.fst_sub,
        Pi.sub_apply]
      ring
    · simp only [jetFlowLocalEncode, JetKernel.localReadout, Prod.snd_sub]
      ring

/-- The full and zero-endpoint forces differ only in the initial-containing
beta roots. The causal normalization and the slope correction are the same
on both sides because the quartic history has been held fixed. -/
theorem sourceCausalCriticalBeta_sub_zeroEndpoint_le_of_treeStatements
    (D : AdaptedInfraredCutoffData)
    (V : JetKernel D.shell.p) (H : SourceCriticalHistory) (κ ρ C δ : ℝ) (j : ℕ)
    (hC : 0 ≤ C) (hδ : 0 ≤ δ)
    (hr : let R := criticalCausalNormalization (criticalCanonicalNormalizationJet D H.lambda)
      let Dh := criticalHalfCutoff D
      let g := criticalCausalShells Dh (criticalMatchingShell Dh (adaptedInfraredCutoff D 0) false)
        R.z R.Z false
      let A := criticalOuterHistory (sourceCriticalPrescribedHistory H (fun k => 1 + (R.z (k + 1) : ℂ)))
      ConditionalRenormalizedTreesSourceRepresentationStatement D g A V κ ρ j ∧
        ConditionalRenormalizedTreesSourceRepresentationStatement D g A
          (JetKernel.zero D.shell.p) κ ρ j ∧
        ConditionalRenormalizedTreesInitialBetaMemoryStatement D g A V C δ j) :
    ‖jetFlowLocalEncode (sourceSampledCausalCriticalBeta D V H j) -
      jetFlowLocalEncode (sourceSampledCausalCriticalBeta D
        (JetKernel.zero D.shell.p) H j)‖ ≤ 2 * (C * δ * (2 : ℝ) ^ (-shortMemoryExponent * j)) := by
  let R := criticalCausalNormalization (criticalCanonicalNormalizationJet D H.lambda)
  let Dh := criticalHalfCutoff D
  let g := criticalCausalShells Dh (criticalMatchingShell Dh (adaptedInfraredCutoff D 0) false)
    R.z R.Z false
  let A := criticalOuterHistory (sourceCriticalPrescribedHistory H (fun k => 1 + (R.z (k + 1) : ℂ)))
  let Z := JetKernel.zero D.shell.p
  let I := JetKernelTreeContractedRootIndex (sourceRGIntegration D g) j
    (JetKernelTreeLocalIndex ⊕ JetKernelTreePositiveIndex (sourceRGIntegration D g) Unit j)
  let b (K : JetKernel D.shell.p) (t : I) := jetFlowLocalEncode
    ((sourceRGBetaTree D g A K j t).localReadout (infraredScale D.shell (j + 1)))
  let Δ := jetFlowLocalEncode (sourceRGSampledGeneratedBeta D g A V j) -
    jetFlowLocalEncode (sourceRGSampledGeneratedBeta D g A Z j)
  have hscale : infraredScale (criticalHalfCutoff D).shell (j + 1) =
      infraredScale D.shell (j + 1) / 2 :=
    (criticalHalfCutoff_scale D (j + 1)).trans (infraredScale_succ D.shell (j + 1))
  have hβ : jetFlowLocalEncode (sourceSampledCausalCriticalBeta D V H j) -
      jetFlowLocalEncode (sourceSampledCausalCriticalBeta D Z H j) =
      ((2 : ℂ) • Δ.1, Δ.2) :=
    local_readout_sub_of_halfScale
      (coefficientRgSampledIntegratedKernel D g A V (j + 1))
      (coefficientRgSampledIntegratedKernel D g A Z (j + 1))
      (infraredScale D.shell (j + 1)) (infraredScale Dh.shell (j + 1)) hscale
      ((sourceCriticalPrescribedHistory H (fun k => 1 + (R.z (k + 1) : ℂ))).localCoefficients j)
      (sourceRGPropagatedLocalPart A j)
      (fun w i => (R.z (j + 1) : ℂ) * linearDispersion Dh.shell w (jetMomentumBasis i) /
        (1 + (R.z (j + 1) : ℂ)))
  have hnorm : ‖((2 : ℂ) • Δ.1, Δ.2)‖ ≤ 2 * ‖Δ‖ := by
    rw [Prod.norm_def, max_le_iff]
    constructor
    · calc
        ‖(2 : ℂ) • Δ.1‖ ≤ ‖(2 : ℂ)‖ * ‖Δ.1‖ := norm_smul_le _ _
        _ ≤ 2 * ‖Δ‖ := by
          rw [show ‖(2 : ℂ)‖ = 2 by norm_num]
          exact mul_le_mul_of_nonneg_left (le_max_left _ _) (by norm_num)
    · have hd : ‖Δ.2‖ ≤ ‖Δ‖ := le_max_right _ _
      linarith [norm_nonneg Δ]
  have hzero : jetFlowLocalEncode (Z.localReadout (infraredScale D.shell (j + 1))) = 0 := by
    simpa [Z] using local_zero_readout D.shell.p (infraredScale D.shell (j + 1))
  rcases hr with ⟨⟨_, hV, eV⟩, ⟨_, hZ, eZ⟩, hM⟩
  change Summable (fun t => ‖b V t‖) at hV
  change Summable (fun t => ‖b Z t‖) at hZ
  change (∑' t, b V t) = _ at eV
  change (∑' t, b Z t) = _ at eZ
  let S := {t : I | sourceRGBetaRootHasInitial D g j t}
  have hb : (fun t => b V t - b Z t) = S.indicator (b V) := by
    funext t
    obtain ⟨hz, he⟩ := sourceRGBetaTree_initial_partition D g A V j t
    by_cases ht : t ∈ S
    · rw [Set.indicator_of_mem ht]
      have : b Z t = 0 := by simpa only [b, Z, hz ht] using hzero
      rw [this, sub_zero]
    · rw [Set.indicator_of_notMem ht]
      exact sub_eq_zero.mpr (congrArg
        (fun K => jetFlowLocalEncode (K.localReadout (infraredScale D.shell (j + 1)))) (he ht))
  rw [hβ]
  apply hnorm.trans
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  dsimp only [Δ]
  rw [← eV, ← eZ, ← Summable.tsum_sub hV.of_norm hZ.of_norm, hb, ← tsum_subtype]
  have hs : Summable (fun t : S => ‖b V t.val‖) := hV.subtype S
  apply (norm_tsum_le_tsum_norm hs).trans
  apply (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp
  rw [ENNReal.ofReal_tsum_of_nonneg (fun _ => norm_nonneg _) hs]
  exact hM

end TiltedIsing.Impl.RG

/-!
## Verbatim helper statements

### sourceRGBetaTree_initial_partition

```lean
theorem sourceRGBetaTree_initial_partition
    (D : AdaptedInfraredCutoffData) (g : SourceRGNormalizedShells)
    (H : JetKernelPrescribedHistory) (V : JetKernel D.shell.p) (j : ℕ) (t) :
    (sourceRGBetaRootHasInitial D g j t →
      sourceRGBetaTree D g H (JetKernel.zero D.shell.p) j t = JetKernel.zero D.shell.p) ∧
    (¬ sourceRGBetaRootHasInitial D g j t →
      sourceRGBetaTree D g H V j t =
        sourceRGBetaTree D g H (JetKernel.zero D.shell.p) j t)
```

See the proof of Theorem 5.25 [`thm:critical-flow-fixed-dispersion`]. The first implication identifies the roots killed by removing the initial endpoint. The second gives termwise equality on the complementary subfamily.

### sourceCausalCriticalBeta_sub_zeroEndpoint_le_of_treeStatements

```lean
theorem sourceCausalCriticalBeta_sub_zeroEndpoint_le_of_treeStatements
    (D : AdaptedInfraredCutoffData)
    (V : JetKernel D.shell.p) (H : SourceCriticalHistory) (κ ρ C δ : ℝ) (j : ℕ)
    (hC : 0 ≤ C) (hδ : 0 ≤ δ)
    (hr : let R := criticalCausalNormalization (criticalCanonicalNormalizationJet D H.lambda)
      let Dh := criticalHalfCutoff D
      let g := criticalCausalShells Dh (criticalMatchingShell Dh (adaptedInfraredCutoff D 0) false)
        R.z R.Z false
      let A := criticalOuterHistory (sourceCriticalPrescribedHistory H (fun k => 1 + (R.z (k + 1) : ℂ)))
      ConditionalRenormalizedTreesSourceRepresentationStatement D g A V κ ρ j ∧
        ConditionalRenormalizedTreesSourceRepresentationStatement D g A
          (JetKernel.zero D.shell.p) κ ρ j ∧
        ConditionalRenormalizedTreesInitialBetaMemoryStatement D g A V C δ j) :
    ‖jetFlowLocalEncode (sourceSampledCausalCriticalBeta D V H j) -
      jetFlowLocalEncode (sourceSampledCausalCriticalBeta D
        (JetKernel.zero D.shell.p) H j)‖ ≤ 2 * (C * δ * (2 : ℝ) ^ (-shortMemoryExponent * j))
```

See the proof of Theorem 5.25 [`thm:critical-flow-fixed-dispersion`]. The two representation clauses supply the signed series on the same history. The initial-root clause bounds the difference before weighting in the history norm.
-/
