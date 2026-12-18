-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.HmsosDiagonalFiniteCellPairing
public import TiltedIsing.Impl.Transfer.HmsosPhysicalLocalLimitPalmSlopes

import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.Tactic

/-! # Scalar interpolation errors under Palm restriction

The interpolation error is a scalar random variable. Convergence in measure under the stationary
matching law passes to its restriction to the physical Palm section by the measure domination
`μ.restrict S ≤ μ`. The normalization of the Palm law is a fixed finite positive factor and can be
applied afterward. This keeps the residual part of the Slutsky comparison scalar
(the proof of Theorem 5.58 [`thm:dimer-height-gff`]).
-/

@[expose] public section

namespace TiltedIsing.Impl.Transfer

open MeasureTheory Filter Topology
open TiltedIsing.Impl.Lozenge
open scoped ContDiff

/-- Convergence in measure is preserved by restriction to any measurable set. The proof uses the
event measure inequality from `Measure.restrict_le_self`. -/
theorem hmsosScalarTendstoInMeasure_restrict
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ]
    (S : Set Ω) (X : ℕ → Ω → ℝ)
    (hX : TendstoInMeasure μ X atTop (fun _ => 0)) :
    TendstoInMeasure (μ.restrict S) X atTop (fun _ => 0) := by
  rw [tendstoInMeasure_iff_measureReal_norm] at hX ⊢
  intro ε hε
  have hbase := hX ε hε
  have hupper : ∀ n,
      (μ.restrict S).real {x | ε ≤ ‖X n x - 0‖} ≤
        μ.real {x | ε ≤ ‖X n x - 0‖} := by
    intro n
    change ((μ.restrict S) {x | ε ≤ ‖X n x - 0‖}).toReal ≤
      (μ {x | ε ≤ ‖X n x - 0‖}).toReal
    apply ENNReal.toReal_mono (measure_ne_top μ _)
    exact Measure.le_iff'.mp Measure.restrict_le_self _
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0 : ℝ)) atTop (𝓝 0))
    hbase
    (Filter.Eventually.of_forall fun n => measureReal_nonneg)
    (Filter.Eventually.of_forall hupper)

/-- The finite-scalar diagonal interpolation comparison remains valid after restricting to the
physical Palm section. It compares the scalar continuum surface pairing with the frozen scalar
`testPairing`; no pointwise realization of an `L²`-valued integral is used. -/
theorem hmsosDiagonalSurfaceInterpolationPairing_sub_testPairing_tendstoInMeasure_restrictPalm
    (L : StationaryErgodicLozengeLaw) (hMix : HmsosMixingLozengeLaw L)
    (F : DiagonalPoint → ℝ) (hF : ContDiff ℝ ∞ F)
    (hcompact : HasCompactSupport F) (hzero : ∫ t, F t = 0) :
    TendstoInMeasure (L.measure.restrict physicalPalmSection)
      (fun n M => hmsosDiagonalSurfaceInterpolationPairing L M F
          ((⟨n + 1, Nat.succ_pos n⟩ : ℕ+) : ℝ) -
        TiltedIsing.testPairing (L.measure.map matchingHeight)
          ⟨n + 1, Nat.succ_pos n⟩ (coordinateChangeProductTest F) (matchingHeight M))
      atTop (fun _ => 0) := by
  letI : IsProbabilityMeasure L.measure := L.probability
  exact hmsosScalarTendstoInMeasure_restrict L.measure physicalPalmSection _
    (hmsosDiagonalSurfaceInterpolationPairing_sub_testPairing_tendstoInMeasure
      L hMix F hF hcompact hzero)

/-! ### Helper statement

`hmsosDiagonalSurfaceInterpolationPairing_sub_testPairing_tendstoInMeasure_restrictPalm` is the
scalar interpolation Slutsky input under the unnormalized Palm restriction. Its only
hypotheses are the stationary mixing law (mixing is a Lean hypothesis; Proposition 6.6 [`prop:physical-height-transfer`]
assumes a stationary ergodic law) and the smooth compactly supported zero-mean test. The
conditional Palm normalization is a fixed positive scalar, so it preserves this convergence.
-/

end TiltedIsing.Impl.Transfer

end
