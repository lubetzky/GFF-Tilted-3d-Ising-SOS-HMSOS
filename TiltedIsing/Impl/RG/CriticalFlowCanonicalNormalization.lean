-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CriticalFlowScalarJetSampling
public import TiltedIsing.Impl.RG.CriticalFlowCausalOuterChart
public import TiltedIsing.Impl.RG.JetKernelOneStepF54Sampling
public import TiltedIsing.Impl.RG.ConditionalRenormalizedTreesSourcePropagatorMemory
import Mathlib.Tactic

/-! # Causal normalization read from the canonical reference recursion

§5.4.1 [`sec:infrared-scales`]; Theorem 5.25 [`thm:critical-flow-fixed-dispersion`]. The output jet at step `j` uses
the already absorbed ratios through `j`. In applying a prescribed-history
bound the unused ratio after the current integration is set to one.
-/

public section
namespace TiltedIsing.Impl.RG

/-- An integration uses only the pairing from its current shell. -/
theorem canonicalIntegration_congr_step
    {p : Fin 2 → ℝ × ℝ} {g g' : ℕ → JetKernelOneStepPairingData p}
    (j : ℕ) (h : g j = g' j) (V : JetKernel p) :
    (jetKernelCanonicalIntegration g).integration j V =
      (jetKernelCanonicalIntegration g').integration j V := by
  simp only [JetKernelIntegration.integration, JetKernelIntegration.selfPart,
    JetKernelIntegration.branchingPart, jetKernelCanonicalIntegration, h]

/-- The sampled remainder through scale `j` depends only on completed steps. -/
theorem canonicalIrrelevantFlow_congr_prefix
    [JetSamplingKernel] {p : Fin 2 → ℝ × ℝ}
    (D : InfraredShellData) (V : JetKernel p)
    {g g' : ℕ → JetKernelOneStepPairingData p} {H H' : JetKernelPrescribedHistory}
    (j : ℕ) (hg : ∀ k < j, g k = g' k)
    (hl : ∀ k < j, H.localCoefficients k = H'.localCoefficients k)
    (hz : ∀ k < j, H.normalization k = H'.normalization k) :
    (jetKernelCanonicalIntegration g).irrelevantFlow D H V j =
      (jetKernelCanonicalIntegration g').irrelevantFlow D H' V j := by
  induction j with
  | zero => simp only [JetKernelIntegration.irrelevantFlow]
  | succ j ih =>
    have hj := Nat.lt_succ_self j
    rw [JetKernelIntegration.irrelevantFlow, JetKernelIntegration.irrelevantFlow,
      hl j hj, hz j hj,
      ih (fun k hk => hg k (hk.trans hj)) (fun k hk => hl k (hk.trans hj))
        (fun k hk => hz k (hk.trans hj))]
    rw [canonicalIntegration_congr_step j (hg j hj)]

/-- The causal reference shells with their engineering scales in the
outer chart. In particular shell zero is the matching shell. -/
@[expose] noncomputable def criticalCanonicalReferencePairing
    (D : AdaptedInfraredCutoffData) (z : ℕ → ℝ) (j : ℕ) :
    JetKernelOneStepPairingData D.shell.p :=
  let d := criticalHalfCutoff D
  let initial := criticalMatchingShell d (adaptedInfraredCutoff D 0) true
  sourceRGShellPairing D
    (criticalCausalShells d initial z (criticalCumulativeNormalization z) true j)

/-- Prescribed history for an unrescaled readout at a terminal step.
Field ratios at and after that terminal step are unused. -/
@[expose] def criticalCanonicalReadoutHistory (l z : ℕ → ℝ) (j : ℕ) :
    JetKernelPrescribedHistory :=
  ⟨(criticalPureReferenceHistory l z).localCoefficients,
    fun k => if k < j then (criticalPureReferenceHistory l z).normalization k else 1⟩

/-- Unrescaled canonical reference output at an admissible prefix. -/
@[expose] noncomputable def criticalCanonicalReferenceUnrescaled
    (D : AdaptedInfraredCutoffData) (l z : ℕ → ℝ) (j : ℕ) : JetKernel D.shell.p :=
  letI : JetSamplingKernel := jetF54SamplingKernel D
  let G := jetKernelCanonicalIntegration (criticalCanonicalReferencePairing D z)
  G.integration j
    (G.flowInput D.shell (criticalCanonicalReadoutHistory l z j) (JetKernel.zero D.shell.p) j)

/-- Readout of the canonical recursion is independent of how the given
quartic and scalar histories are extended past the queried prefix. -/
theorem criticalCanonicalReferenceUnrescaled_congr_prefix
    (D : AdaptedInfraredCutoffData) {l l' z z' : ℕ → ℝ} (j : ℕ)
    (hl : ∀ k ≤ j, l k = l' k) (hz : ∀ k ≤ j, z k = z' k) :
    criticalCanonicalReferenceUnrescaled D l z j = criticalCanonicalReferenceUnrescaled D l' z' j := by
  letI : JetSamplingKernel := jetF54SamplingKernel D
  have hg (k : ℕ) (hk : k ≤ j) :
      criticalCanonicalReferencePairing D z k = criticalCanonicalReferencePairing D z' k := by
    simp only [criticalCanonicalReferencePairing]
    rw [criticalCausalShells_congr_prefix _ _ true k
      (fun i hi => hz i (hi.trans hk))
      (fun i hi => criticalCumulativeNormalization_congr_prefix i
        (fun a ha => hz a ((ha.trans hi).trans hk)))]
  let H := criticalCanonicalReadoutHistory l z j
  let H' := criticalCanonicalReadoutHistory l' z' j
  have hloc (k : ℕ) (hk : k ≤ j) : H.localCoefficients k = H'.localCoefficients k := by
    simp [H, H', criticalCanonicalReadoutHistory, criticalPureReferenceHistory, hl k hk]
  have hratio (k : ℕ) (hk : k < j) : H.normalization k = H'.normalization k := by
    simp [H, H', criticalCanonicalReadoutHistory, criticalPureReferenceHistory, hk,
      hz (k + 1) (Nat.succ_le_of_lt hk)]
  have hI := canonicalIrrelevantFlow_congr_prefix D.shell (JetKernel.zero D.shell.p)
    (g := criticalCanonicalReferencePairing D z) (g' := criticalCanonicalReferencePairing D z')
    (H := H) (H' := H') j (fun k hk => hg k hk.le) (fun k hk => hloc k hk.le) hratio
  simp only [criticalCanonicalReferenceUnrescaled, JetKernelIntegration.flowInput]
  dsimp only [H, H'] at hI hloc
  rw [hloc j le_rfl, hI]
  exact canonicalIntegration_congr_step j (hg j le_rfl) _

/-- The scalar jet functional used by the canonical recursion. -/
@[expose] noncomputable def criticalCanonicalNormalizationJet
    (D : AdaptedInfraredCutoffData) (l : CriticalQuarticHistory) : ReferenceNormalizationJet where
  lambda := l
  scalarJet j q z := criticalReferenceScalarReadout D j
    (criticalCanonicalReferenceUnrescaled D (criticalExtendPrefix q) (criticalExtendPrefix z) j)

/-- The jet recurrence closes at every prefix when the canonical
unrescaled outputs satisfy the uniform scalar bound in that prefix. -/
theorem criticalCanonicalNormalization_ratio_of_prefix_bound
    (D : AdaptedInfraredCutoffData) (l : CriticalQuarticHistory)
    {b : ℝ} (hb₀ : 0 ≤ b) (hb₁ : b < 1)
    (h : let R := criticalCausalNormalization (criticalCanonicalNormalizationJet D l)
      ∀ j, (∀ k ≤ j, |R.z k| ≤ b) →
        |criticalReferenceScalarReadout D j (criticalCanonicalReferenceUnrescaled D l R.z j)| ≤ b) :
    let R := criticalCausalNormalization (criticalCanonicalNormalizationJet D l)
    (∀ j, 0 < R.Z j) ∧ ∀ j, |R.Z (j + 1) / R.Z j - 1| ≤ b := by
  let R := criticalCausalNormalization (criticalCanonicalNormalizationJet D l)
  have he (j : ℕ) : R.z (j + 1) = criticalReferenceScalarReadout D j
      (criticalCanonicalReferenceUnrescaled D l R.z j) := by
    have hp (u : ℕ → ℝ) (k : ℕ) (hk : k ≤ j) :
        criticalExtendPrefix (fun i : Fin (j + 1) => u i.val) k = u k := by
      simp only [criticalExtendPrefix, dite_eq_left (Nat.lt_succ_of_le hk)]
    rw [(R.step j).1]
    exact congrArg (criticalReferenceScalarReadout D j)
      (criticalCanonicalReferenceUnrescaled_congr_prefix D j (hp l) (hp R.z))
  have hz : ∀ k : ℕ, |R.z k| ≤ b := by
    intro k
    induction k using Nat.strong_induction_on with
    | h k ih =>
      cases k with
      | zero => simpa only [R.z_zero, abs_zero] using hb₀
      | succ j =>
        rw [he j]
        exact h j fun k hk => ih k (Nat.lt_succ_of_le hk)
  have hr := criticalReferenceNormalization_ratio_of_jet_bound R hb₁ (fun j => hz (j + 1))
  exact ⟨hr.1, hr.2.2⟩

/-- The sampled scalar estimate controls every canonical reference
ratio under the shell estimates and the flow bounds for the admissible
prefix. The proof does not require a norm for a raw causal carry. -/
theorem criticalCanonicalNormalization_ratio_of_theoremOne
    (D : AdaptedInfraredCutoffData) (C : JetFlowConstants) :
    ∃ K > 0, ∀ (l : CriticalQuarticHistory) (ε : ℝ),
      letI : JetSamplingKernel := jetF54SamplingKernel D
      let b := K * ε ^ 2 / ‖linearDispersion D.shell 0 (jetMomentumBasis 0)‖
      let R := criticalCausalNormalization (criticalCanonicalNormalizationJet D l)
      let g := criticalCanonicalReferencePairing D R.z
      0 ≤ ε → ε ≤ C.ε₀ → (∀ k, |l k| ≤ ε) →
      (C.c₁ / C.cΓ) * ((C.CLoc + C.C₁ * C.CLoc ^ 2) * ε) ≤ 1 →
      b < 1 →
      (∀ j, (∀ k ≤ j, |R.z k| ≤ b) →
        ∃ _ : JetKernelTreeShellControl (g j) C.κ (infraredScale D.shell j) C.c₁ C.cΓ,
        JetFlowTheorem1StatementWithSampling C g D.shell
          (criticalCanonicalReadoutHistory l R.z j) (JetKernel.zero D.shell.p) j ε 0) →
      (∀ j, 0 < R.Z j) ∧ ∀ j, |R.Z (j + 1) / R.Z j - 1| ≤ b := by
  letI : JetSamplingKernel := jetF54SamplingKernel D
  obtain ⟨K, hK, hscalar⟩ := criticalReferenceScalarReadout_sampled_le_of_theoremOne C
  refine ⟨K, hK, ?_⟩
  intro l ε
  dsimp only
  intro he heC hl hsmall hb hinput
  apply criticalCanonicalNormalization_ratio_of_prefix_bound D l (by positivity) hb
  dsimp only
  intro j hj
  obtain ⟨S, hT⟩ := hinput j hj
  exact hscalar D _ _ j ε he heC
    ⟨(l j : ℂ), rfl, by simpa [Complex.norm_real, Real.norm_eq_abs] using hl j⟩ S hT hsmall

end TiltedIsing.Impl.RG
