-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.External.Defs.GMT17PrintedFunctionalHasPrintedTrajectory
public import TiltedIsing.Impl.RG.CriticalFlowCanonicalNormalization

/-! # Prescribed-history reference localization comparison -/

@[expose] public section

namespace TiltedIsing.Impl.Reference.GMT17Printed

open GMT17Native TiltedIsing.Impl.RG

/-- The canonical per-site raw quartic, written `L / 2` in the
comparison. The readout is taken at the outgoing scale before absorption. -/
noncomputable def canonicalReferenceRawQuartic (D : AdaptedInfraredCutoffData)
    (u ρ : ℕ → ℝ) (j : ℕ) : ℂ :=
  ((criticalCanonicalReferenceUnrescaled D u ρ j).localReadout
    (infraredScale D.shell (j + 1))).quartic

/-- Prescribed history starts with the bare action and zero ratio.
Each successor and its jets use the same finite prefix of prescribed
quartics and previously generated ratios. -/
def PrintedPrescribedPrefix (a : ℝ) (u : ℕ → ℝ) (J : ℕ)
    (V : (k : ℕ) → Action k) (ell z : ℕ → ℝ) : Prop :=
  V 0 = bare a ∧ z 0 = 0 ∧
    (∀ k ≤ J + 1, 1 + z k ≠ 0) ∧
    ∀ k ≤ J, Functional.Step a k (fun i => (4 * u i.val, z i.val)) (V (k + 1)) ∧
      Jets (k + 1) (V (k + 1)) (ell (k + 1)) (z (k + 1))

/-- Statement for the all-depth comparison in
the proof of Lemma 5.23 [`lem:reference-localization-comparison`]. The set of members represents the
fixed compact liquid family with its common cutoff. The next prescribed
quartic enters only when the next step is constructed. -/
def ReferenceLocalizationComparison (charts : Set AdaptedInfraredCutoffData) : Prop :=
  ∃ r C : ℝ, 0 < r ∧ r < 8 ∧ 0 < C ∧
    ∀ (D : AdaptedInfraredCutoffData), D ∈ charts →
      ∀ (J : ℕ) (u : Fin (J + 1) → ℝ) (η : ℝ), 0 ≤ η → η ≤ r →
        (∀ k, |u k| ≤ η) →
        let u' := criticalExtendPrefix u
        let v := 4 * u 0
        let a := Real.log (1 - v / 32)
        let ρ := (criticalCausalNormalization (criticalCanonicalNormalizationJet D u')).z
        0 < 1 - v / 32 ∧ ρ 0 = 0 ∧
        (∀ k ≤ J + 1, 1 + ρ k ≠ 0) ∧
        ∃ (V : (k : ℕ) → Action k) (ell z : ℕ → ℝ),
          PrintedPrescribedPrefix a u' J V ell z ∧
          ∀ j ≤ J,
            |ρ (j + 1) - z (j + 1)| ≤ C * η * (2 : ℝ) ^ (-(j : ℝ) / 2) ∧
            |((canonicalReferenceRawQuartic D u' ρ j).re / (1 + ρ (j + 1)) ^ 2 - u' j) -
              (ell (j + 1) / (1 + z (j + 1)) ^ 2 - 4 * u' j) / 4| ≤
              C * η ^ 2 * (2 : ℝ) ^ (-(j : ℝ) / 2)

end TiltedIsing.Impl.Reference.GMT17Printed
