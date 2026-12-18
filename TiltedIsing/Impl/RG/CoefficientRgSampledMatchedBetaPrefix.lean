-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CoefficientRgSampledMatchedFlow
import Mathlib.Tactic

/-! # Finite history dependence of the sampled forcing -/

public section

namespace TiltedIsing.Impl.RG

/-- At integration index `j`, the sampled action uses the pairings,
prescribed local coefficients and field ratios through index `j`. -/
theorem coefficientRgSampledIntegratedKernel_succ_congr_prefix
    (D : AdaptedInfraredCutoffData) (V : JetKernel D.shell.p)
    {g g' : SourceRGNormalizedShells} {H H' : JetKernelPrescribedHistory} (j : ℕ)
    (hg : ∀ k ≤ j, g k = g' k)
    (hl : ∀ k ≤ j, H.localCoefficients k = H'.localCoefficients k)
    (hz : ∀ k ≤ j, H.normalization k = H'.normalization k) :
    coefficientRgSampledIntegratedKernel D g H V (j + 1) =
      coefficientRgSampledIntegratedKernel D g' H' V (j + 1) := by
  let _ := jetF54SamplingKernel D
  let G := fun k => sourceRGShellPairing D (g k)
  let G' := fun k => sourceRGShellPairing D (g' k)
  have hPair (k : ℕ) (hk : k ≤ j) : G k = G' k :=
    congrArg (sourceRGShellPairing D) (hg k hk)
  have hIrrelevant := canonicalIrrelevantFlow_congr_prefix D.shell V
    (g := G) (g' := G') (H := H) (H' := H') j
    (fun k hk => hPair k hk.le) (fun k hk => hl k hk.le) (fun k hk => hz k hk.le)
  change (jetKernelCanonicalIntegration G).flowOutput D.shell H V j =
    (jetKernelCanonicalIntegration G').flowOutput D.shell H' V j
  simp only [JetKernelIntegration.flowOutput, JetKernelIntegration.flowInput]
  rw [hIrrelevant, hl j le_rfl, hz j le_rfl, canonicalIntegration_congr_step j (hPair j le_rfl)]

/-- The canonical ratio at index `k + 1` uses the quartic prescription
only through index `k` (§5.4.1 [`sec:infrared-scales`]). -/
theorem criticalCanonicalNormalization_z_congr_prefix
    (D : AdaptedInfraredCutoffData) {l l' : ℕ → ℝ} (j : ℕ)
    (hl : ∀ k ≤ j, l k = l' k) :
    ∀ k ≤ j + 1, (criticalCausalNormalization (criticalCanonicalNormalizationJet D l)).z k =
      (criticalCausalNormalization (criticalCanonicalNormalizationJet D l')).z k := by
  let R := criticalCausalNormalization (criticalCanonicalNormalizationJet D l)
  let R' := criticalCausalNormalization (criticalCanonicalNormalizationJet D l')
  change ∀ k ≤ j + 1, R.z k = R'.z k
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro hk
    cases k with
    | zero => rw [R.z_zero, R'.z_zero]
    | succ k =>
      rw [(R.step k).1, (R'.step k).1]
      have hq : (fun i : Fin (k + 1) => l i.val) = (fun i => l' i.val) := by
        funext i
        exact hl i.val ((Nat.le_of_lt_succ i.isLt).trans (Nat.le_of_succ_le_succ hk))
      have hz : (fun i : Fin (k + 1) => R.z i.val) = (fun i => R'.z i.val) := by
        funext i
        exact ih i.val i.isLt (i.isLt.le.trans hk)
      change (criticalCanonicalNormalizationJet D l).scalarJet k
          (fun i => l i.val) (fun i => R.z i.val) =
        (criticalCanonicalNormalizationJet D l').scalarJet k
          (fun i => l' i.val) (fun i => R'.z i.val)
      rw [hq, hz]
      rfl

/-- The ordinary sampled forcing at integration index `j` is a function
of the actual initial kernel and the mass, slope and quartic entries
through `j`. The outgoing field ratio is computed from that same prefix
(§5.4.1 [`sec:infrared-scales`]; §5.4.2 [`sec:critical-flow`]). -/
theorem sourceSampledCausalCriticalBeta_congr_prefix
    (D : AdaptedInfraredCutoffData) (V : JetKernel D.shell.p)
    {H H' : SourceCriticalHistory} (j : ℕ)
    (hq : ∀ k ≤ j, H.q k = H'.q k) (hl : ∀ k ≤ j, H.lambda k = H'.lambda k) :
    sourceSampledCausalCriticalBeta D V H j = sourceSampledCausalCriticalBeta D V H' j := by
  let Dh := criticalHalfCutoff D
  let full := criticalMatchingShell Dh (adaptedInfraredCutoff D 0) false
  let R := criticalCausalNormalization (criticalCanonicalNormalizationJet D H.lambda)
  let R' := criticalCausalNormalization (criticalCanonicalNormalizationJet D H'.lambda)
  let ζ := fun k => 1 + (R.z (k + 1) : ℂ)
  let ζ' := fun k => 1 + (R'.z (k + 1) : ℂ)
  let A := sourceCriticalPrescribedHistory H ζ
  let A' := sourceCriticalPrescribedHistory H' ζ'
  let g := criticalCausalShells Dh full R.z R.Z false
  let g' := criticalCausalShells Dh full R'.z R'.Z false
  have hz : ∀ k ≤ j + 1, R.z k = R'.z k :=
    criticalCanonicalNormalization_z_congr_prefix D j hl
  have hζ (k : ℕ) (hk : k ≤ j) : ζ k = ζ' k := by
    simp only [ζ, ζ', hz _ (Nat.succ_le_succ hk)]
  have hA (k : ℕ) (hk : k ≤ j) : A.localCoefficients k = A'.localCoefficients k := by
    simp only [A, A', sourceCriticalPrescribedHistory, hq k hk, hl k hk]
  have hg (k : ℕ) (hk : k ≤ j) : g k = g' k := by
    exact criticalCausalShells_congr_prefix Dh full false k
      (fun i hi => hz i (hi.trans (Nat.le_succ_of_le hk)))
      (fun i hi => criticalCumulativeNormalization_congr_prefix i
        (fun m hm => hz m (hm.trans (hi.trans (Nat.le_succ_of_le hk)))))
  have hOuter (k : ℕ) (hk : k ≤ j) :
      (criticalOuterHistory A).localCoefficients k = (criticalOuterHistory A').localCoefficients k := by
    simp only [criticalOuterHistory, hA k hk]
  have hU := coefficientRgSampledIntegratedKernel_succ_congr_prefix D V j hg hOuter hζ
  let read (U : JetKernel D.shell.p) (a : JetLocalCoefficients) (z : ℝ) (ratio : ℂ) :
      JetLocalCoefficients :=
    let B := U.localReadout (infraredScale Dh.shell (j + 1))
    ⟨fun w => B.nu w - 2 * a.nu w,
      fun w i => B.slope w i - a.slope w i -
        (z : ℂ) * linearDispersion Dh.shell w (jetMomentumBasis i) / ratio,
      B.quartic - a.quartic⟩
  change read (coefficientRgSampledIntegratedKernel D g (criticalOuterHistory A) V (j + 1))
      (A.localCoefficients j) (R.z (j + 1)) (ζ j) =
    read (coefficientRgSampledIntegratedKernel D g' (criticalOuterHistory A') V (j + 1))
      (A'.localCoefficients j) (R'.z (j + 1)) (ζ' j)
  rw [hU, hA j le_rfl, hz (j + 1) le_rfl, hζ j le_rfl]

end TiltedIsing.Impl.RG
