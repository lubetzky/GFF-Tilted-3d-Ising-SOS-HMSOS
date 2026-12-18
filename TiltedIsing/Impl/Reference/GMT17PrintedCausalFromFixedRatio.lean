-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PrintedCausalPhysicalComparison
public import TiltedIsing.Impl.Reference.GMT17PrintedFixedRatioError
import TiltedIsing.Impl.Reference.GMT17PrintedBare
import TiltedIsing.Impl.Reference.GMT17PrintedJets
import Mathlib.Tactic

/-! # Causal comparison after the positive-shell estimate in units -/

public section

namespace TiltedIsing.Impl.Reference.GMT17Printed

open GMT17Native TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Packet3 Weak51

/-- The measured printed trajectory supplies every finite prescribed
prefix at `u = w / 4`, with its original jets and initial zero ratio. -/
theorem Functional.HasPrintedTrajectory.exists_prescribedPrefixesV2
    {a : ℝ} {w : ℕ → ℝ} (h : Functional.HasPrintedTrajectory a w) :
    ∃ (V : (k : ℕ) → Action k) (ell z : ℕ → ℝ),
      (∀ J, PrintedPrescribedPrefix a (fun k => w k / 4) J V ell z) ∧
      ∀ k, w k = ell k / (1 + z k) ^ 2 := by
  obtain ⟨V, ell, z, hV, H⟩ := h
  have h0 : z 0 = 0 := (Jets.unique (H 0).1 (hV.symm ▸ bare_jets a)).2
  refine ⟨V, ell, z, fun J => ⟨hV, h0, fun k _ => (H k).2.1, ?_⟩, fun k => (H k).2.2.1⟩
  intro k _
  refine ⟨?_, (H (k + 1)).1⟩
  have he : (fun i : Fin (k + 1) => (4 * (w i.val / 4), z i.val)) = fun i => (w i.val, z i.val) := by
    funext i
    rw [show (4 : ℝ) * (w i.val / 4) = w i.val by ring]
  change Functional.Step a k (fun i : Fin (k + 1) => (4 * (w i.val / 4), z i.val)) (V (k + 1))
  rw [he]
  exact (H k).2.2.2

/-- On an actual supplied printed prefix the weighted causal induction
closes the native ratio guard. The outgoing quartic comparison uses the
two separate square divisors and applies to every eligible resize, in
the canonical units of Lemma 5.23 [`lem:reference-localization-comparison`]. -/
theorem printedCausalPhysicalComparisonV2_of_printedPrefix
    (E : InfraredShellData) (support : ℝ) (hsupport : 0 < support) :
    ∃ S r g C : ℝ, 0 < S ∧ 0 < r ∧ 0 < g ∧ 0 < C ∧
      ∀ (W : CoefficientRgCompactLiquidWeightSet) (s : {x : ℝ // 0 < x}) (b : ℝ)
        (P : VacuumPacketOneMember W support s b), s.val ≤ S →
        ∀ (i : W.weights) (y : DressedSourceParameter s.val b),
          let B := physicalNativeShellChart (movingNativeChart (P.O i y))
          ∀ (cut : {x : ℝ // 0 < x}) (hcut : cut.val ≤ B.shell.dStar.val) (e : ℝ),
            0 < e → e ≤ r → ∀ (J : ℕ) (u : ℕ → ℝ) (a : ℝ),
              bareCoordinate a = 4 * u 0 → (∀ k ≤ J, |u k| ≤ e) →
              ∀ (V : (k : ℕ) → Action k) (ell z : ℕ → ℝ),
                PrintedPrescribedPrefix a u J V ell z →
                let D := criticalResizeCutoff B cut hcut
                let Δ := |D.A.toLinearEquiv.toLinearMap.det|
                let t : ℕ → ℝ := fun k => Δ * u k
                let ρ := (criticalCausalNormalization (criticalCanonicalNormalizationJet D t)).z
                (∀ k ≤ J + 1, |z k| < g ∧ 1 + ρ k ≠ 0) ∧
                ∀ j ≤ J, |ρ (j + 1) - z (j + 1)| ≤ C * e * (2 : ℝ) ^ (-(j : ℝ) / 2) ∧
                  |normalizedPureReferenceBeta D t j / Δ -
                    (ell (j + 1) / (1 + z (j + 1)) ^ 2 - 4 * u j) / 4| ≤ C * e ^ 2 * (2 : ℝ) ^ (-(j : ℝ) / 2) := by
  obtain ⟨_, _, _, _, _, hS, hr, hg, hA, hQ, H⟩ := printedFixedRatioErrorV2_of_step_on_resizes E support hsupport
  exact printedCausalPhysicalComparisonV2_of_fixedRatioError support hsupport hS hr hg hA.le hQ.le H

end TiltedIsing.Impl.Reference.GMT17Printed
