-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CriticalFlowSampledCausalBeta
import TiltedIsing.Impl.RG.CriticalFlowReferenceTrimReality
import Mathlib.Tactic

/-! # Reality of the sampled forcing before solving the causal recursion -/

public section

namespace TiltedIsing.Impl.RG

open scoped ComplexConjugate

set_option backward.isDefEq.respectTransparency false in
/-- The sampled recursion preserves physical reality for prescribed real
local coefficients and normalization ratios and reflection-compatible
shells. trimming preserves reality between successive untrimmed
outputs (§5.4.2 [`sec:critical-flow`]). -/
theorem coefficientRgSampledIntegratedKernel_physicalReal
    (D : AdaptedInfraredCutoffData) (g : SourceRGNormalizedShells)
    (A : JetKernelPrescribedHistory) (V : JetKernel D.shell.p)
    (hV : V.PhysicalReal) (hloc : ∀ j, CriticalLocalCoefficientsReal (A.localCoefficients j))
    (hζ : ∀ j, ∃ r : ℝ, A.normalization j = (r : ℂ))
    (hg : ∀ j w q, g j (criticalFermiExchange w) (-q) = conj (g j w q))
    (j : ℕ) : (coefficientRgSampledIntegratedKernel D g A V j).PhysicalReal := by
  induction j with
  | zero => exact hV
  | succ j ih =>
    have hinput : (sourceRGSampledSourceFreeInput D g A V j).PhysicalReal := by
      rw [sourceRGSampledSourceFreeInput_eq_add_trim]
      have hlocal := JetKernel.localize_physicalReal D.shell.p (infraredScale D.shell j)
        (A.localCoefficients j) (hloc j)
      have htrim := ih.trim_f54 D j
      intro n a x
      simp only [JetKernel.add, hlocal n a x, htrim n a x, map_add]
    obtain ⟨r, hr⟩ := hζ j
    rw [coefficientRgSampledIntegratedKernel_succ, hr]
    exact (sourceRGGaussianStep_physicalReal_of_reflect D j g (hg j) _ hinput).normalize r

/-- Specialize sampled reality to the canonical shells and normalization
of a real critical history (§5.4.2 [`sec:critical-flow`]). -/
theorem coefficientRgSampledIntegratedKernel_physicalReal_of_realHistory
    (D : AdaptedInfraredCutoffData) (V : JetKernel D.shell.p) (H : SourceCriticalHistory)
    (hV : V.PhysicalReal) (hH : SourceCriticalHistoryReal H) (j : ℕ) :
    let R := criticalCausalNormalization (criticalCanonicalNormalizationJet D H.lambda)
    let P := sourceCriticalPrescribedHistory H (fun k => 1 + (R.z (k + 1) : ℂ))
    let Dh := criticalHalfCutoff D
    let g := criticalCausalShells Dh
      (criticalMatchingShell Dh (adaptedInfraredCutoff D 0) false) R.z R.Z false
    (coefficientRgSampledIntegratedKernel D g (criticalOuterHistory P) V j).PhysicalReal := by
  intro R P Dh g
  let A := criticalOuterHistory P
  refine coefficientRgSampledIntegratedKernel_physicalReal D g A V hV ?_ ?_ ?_ j
  · intro k
    refine ⟨?_, hH.2 k, Complex.conj_ofReal _⟩
    intro w
    change (H.q k).1 (criticalFermiExchange w) / 2 = conj ((H.q k).1 w / 2)
    rw [hH.1 k w, map_div₀, map_ofNat]
  · intro k
    refine ⟨1 + R.z (k + 1), ?_⟩
    change 1 + (R.z (k + 1) : ℂ) = _
    simp only [Complex.ofReal_add, Complex.ofReal_one]
  · exact criticalCausalShells_reflect Dh
      (criticalMatchingShell Dh (adaptedInfraredCutoff D 0) false)
      (criticalMatchingShell_reflect Dh (adaptedInfraredCutoff D 0)
        (adaptedInfraredCutoff_even D 0) false) R.z R.Z false

/-- The actual sampled forcing maps real histories to real local jets
before the fixed-point step. The kinetic subtraction inherits the odd
reflection-conjugation identity for the linear symbol (§5.4.2 [`sec:critical-flow`]). -/
theorem sourceSampledCausalCriticalBeta_real
    (D : AdaptedInfraredCutoffData) (V : JetKernel D.shell.p) (H : SourceCriticalHistory)
    (hV : V.PhysicalReal) (hH : SourceCriticalHistoryReal H) (j : ℕ) :
    CriticalLocalCoefficientsReal (sourceSampledCausalCriticalBeta D V H j) := by
  let Dh := criticalHalfCutoff D
  let R := criticalCausalNormalization (criticalCanonicalNormalizationJet D H.lambda)
  let ζ := fun k => 1 + (R.z (k + 1) : ℂ)
  let P := sourceCriticalPrescribedHistory H ζ
  let g := criticalCausalShells Dh
    (criticalMatchingShell Dh (adaptedInfraredCutoff D 0) false) R.z R.Z false
  let U := coefficientRgSampledIntegratedKernel D g (criticalOuterHistory P) V (j + 1)
  let B := U.localReadout (infraredScale Dh.shell (j + 1))
  let a := P.localCoefficients j
  have hU : U.PhysicalReal :=
    coefficientRgSampledIntegratedKernel_physicalReal_of_realHistory D V H hV hH (j + 1)
  have hB : CriticalLocalCoefficientsReal B := hU.localReadout _
  have ha : CriticalLocalCoefficientsReal a :=
    ⟨hH.1 j, hH.2 j, Complex.conj_ofReal _⟩
  refine ⟨fun w => ?_, fun w i => ?_, ?_⟩
  · change B.nu (criticalFermiExchange w) - 2 * a.nu (criticalFermiExchange w) =
      conj (B.nu w - 2 * a.nu w)
    rw [hB.1, ha.1, map_sub, map_mul, map_ofNat]
  · let L := fun w => linearDispersion Dh.shell w (jetMomentumBasis i)
    have hL : L (criticalFermiExchange w) = -conj (L w) := by
      have he := criticalLinearDispersion_reflect Dh w (jetMomentumBasis i)
      rw [show linearDispersion Dh.shell (criticalFermiExchange w) (-jetMomentumBasis i) =
        -L (criticalFermiExchange w) from (Dh.shell.differential _).map_neg _] at he
      exact neg_eq_iff_eq_neg.mp he
    change B.slope (criticalFermiExchange w) i - a.slope (criticalFermiExchange w) i -
      (R.z (j + 1) : ℂ) * L (criticalFermiExchange w) / ζ j =
      -conj (B.slope w i - a.slope w i - (R.z (j + 1) : ℂ) * L w / ζ j)
    rw [hB.2.1, ha.2.1, hL]
    simp only [ζ, map_sub, map_add, map_div₀, map_mul, Complex.conj_ofReal, map_one]
    ring
  · change conj (B.quartic - a.quartic) = B.quartic - a.quartic
    rw [map_sub, hB.2.2, ha.2.2]

end TiltedIsing.Impl.RG
