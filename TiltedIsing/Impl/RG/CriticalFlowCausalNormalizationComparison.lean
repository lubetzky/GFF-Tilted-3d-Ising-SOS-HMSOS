-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CriticalFlowFiniteVolumeScalarReadout
public import TiltedIsing.Impl.RG.CriticalFlowCanonicalNormalization
import Mathlib.Tactic

/-! # Transport of normalization through causal prefixes, §5.4.1 [`sec:infrared-scales`] -/

public section
open Filter
open scoped Topology
namespace TiltedIsing.Impl.RG

/-- Equality of the unrescaled scalar readouts on admissible prefixes
identifies the scalar and multiplicative normalizations at every step.
Only prefixes of the actual causal history are queried. -/
theorem sourceCriticalNormalization_eq_canonical_of_prefix_readouts
    (D : AdaptedInfraredCutoffData) (l : CriticalQuarticHistory) {b : ℝ}
    (hp : let d := criticalHalfCutoff D
      let initial := criticalMatchingShell d (adaptedInfraredCutoff D 0) true
      let R := sourceCriticalNormalization d initial l
      ∀ j, (∀ k ≤ j, |R.z k| ≤ b) →
        criticalReferenceScalarReadout d j (criticalReferenceUnrescaled d initial l R.z j) =
          criticalReferenceScalarReadout D j (criticalCanonicalReferenceUnrescaled D l R.z j))
    (hbound : let R := criticalCausalNormalization (criticalCanonicalNormalizationJet D l)
      ∀ k, |R.z k| ≤ b) :
    let d := criticalHalfCutoff D
    let initial := criticalMatchingShell d (adaptedInfraredCutoff D 0) true
    let R := sourceCriticalNormalization d initial l
    let S := criticalCausalNormalization (criticalCanonicalNormalizationJet D l)
    R.z = S.z ∧ R.Z = S.Z := by
  let d := criticalHalfCutoff D
  let initial := criticalMatchingShell d (adaptedInfraredCutoff D 0) true
  let R := sourceCriticalNormalization d initial l
  let S := criticalCausalNormalization (criticalCanonicalNormalizationJet D l)
  change R.z = S.z ∧ R.Z = S.Z
  have extend (j : ℕ) (u : ℕ → ℝ) (k : ℕ) (hk : k ≤ j) :
      criticalExtendPrefix (fun i : Fin (j+1) => u i.val) k = u k := by
    simp only [criticalExtendPrefix, dite_eq_left (Nat.lt_succ_of_le hk)]
  have hR (j : ℕ) : R.z (j+1) =
      criticalReferenceScalarReadout d j (criticalReferenceUnrescaled d initial l R.z j) := by
    rw [(R.step j).1]
    exact congrArg (criticalReferenceScalarReadout d j)
      (criticalReferenceUnrescaled_congr_prefix d initial j (extend j l) (extend j R.z))
  have hS (j : ℕ) : S.z (j+1) =
      criticalReferenceScalarReadout D j (criticalCanonicalReferenceUnrescaled D l S.z j) := by
    rw [(S.step j).1]
    exact congrArg (criticalReferenceScalarReadout D j)
      (criticalCanonicalReferenceUnrescaled_congr_prefix D j (extend j l) (extend j S.z))
  have hz : R.z = S.z := by
    funext k
    induction k using Nat.strong_induction_on with
    | h k ih =>
      cases k with
      | zero => exact R.z_zero.trans S.z_zero.symm
      | succ j =>
        have hj (k : ℕ) (hk : k ≤ j) := ih k (Nat.lt_succ_of_le hk)
        have hb (k : ℕ) (hk : k ≤ j) : |R.z k| ≤ b := by rw [hj k hk]; exact hbound k
        rw [hR j, hS j, hp j hb, criticalCanonicalReferenceUnrescaled_congr_prefix D j
          (fun _ _ => rfl) hj]
  refine ⟨hz, ?_⟩
  change criticalCumulativeNormalization R.z = criticalCumulativeNormalization S.z
  rw [hz]

/-- Winding probe errors smaller than the probe displacement identify
the scalar normalization at the queried prefix. The same threshold and
same actual scalar entries occur in both outputs. -/
theorem criticalReferenceScalarReadout_eq_of_approximateProbes
    (D : AdaptedInfraredCutoffData) (j : ℕ) (U V : JetKernel D.shell.p)
    (u : ℕ → ℝ) (hu : Tendsto u atTop (𝓝[≠] 0)) :
    let f := fun t : ℝ =>
      U.symbol 1 (jetQuadraticLabels 0) (fun _ => t • jetMomentumBasis 0)
    let g := fun t : ℝ =>
      V.symbol 1 (jetQuadraticLabels 0) (fun _ => t • jetMomentumBasis 0)
    DifferentiableAt ℝ f 0 → DifferentiableAt ℝ g 0 → f 0 = g 0 →
    Tendsto (fun N => ‖f (u N) - g (u N)‖ / |u N|) atTop (𝓝 0) →
    criticalReferenceScalarReadout (criticalHalfCutoff D) j U =
      criticalReferenceScalarReadout D j V := by
  intro f g hf hg hzero he
  change (deriv f 0 / linearDispersion D.shell 0 (jetMomentumBasis 0)).re =
    (deriv g 0 / linearDispersion D.shell 0 (jetMomentumBasis 0)).re
  rw [criticalSlope_eq_of_approximateFiniteMomentumProbes hf hg u hu hzero he]

/-- The canonical bound on the ratio transfers to the actual ratio
after the prefix comparison. -/
theorem sourceCriticalNormalization_ratio_of_canonical_and_prefix_readouts
    (D : AdaptedInfraredCutoffData) (l : CriticalQuarticHistory) {b : ℝ}
    (hcompare : let d := criticalHalfCutoff D
      let initial := criticalMatchingShell d (adaptedInfraredCutoff D 0) true
      let R := sourceCriticalNormalization d initial l
      ∀ j, (∀ k ≤ j, |R.z k| ≤ b) →
        criticalReferenceScalarReadout d j (criticalReferenceUnrescaled d initial l R.z j) =
          criticalReferenceScalarReadout D j (criticalCanonicalReferenceUnrescaled D l R.z j))
    (hcanonical : let S := criticalCausalNormalization (criticalCanonicalNormalizationJet D l)
      (∀ j, 0 < S.Z j) ∧ ∀ j, |S.Z (j + 1) / S.Z j - 1| ≤ b) :
    let d := criticalHalfCutoff D
    let initial := criticalMatchingShell d (adaptedInfraredCutoff D 0) true
    let R := sourceCriticalNormalization d initial l
    (∀ j, 0 < R.Z j) ∧ ∀ j, |R.Z (j + 1) / R.Z j - 1| ≤ b := by
  let S := criticalCausalNormalization (criticalCanonicalNormalizationJet D l)
  have hb (j : ℕ) : |S.z (j+1)| ≤ b := by
    have hpos := (show ∀ j, 0 < S.Z j from hcanonical.1) j
    have he : S.Z (j+1) / S.Z j - 1 = S.z (j+1) := by
      rw [(S.step j).2, mul_div_cancel_left₀ _ hpos.ne']
      ring
    rw [← he]
    exact hcanonical.2 j
  have hall (j : ℕ) : |S.z j| ≤ b := by
    cases j with
    | zero => rw [S.z_zero, abs_zero]; exact (abs_nonneg _).trans (hb 0)
    | succ j => exact hb j
  have hZ := (sourceCriticalNormalization_eq_canonical_of_prefix_readouts D l hcompare hall).2
  dsimp only at hZ ⊢
  rw [hZ]
  exact hcanonical

end TiltedIsing.Impl.RG
