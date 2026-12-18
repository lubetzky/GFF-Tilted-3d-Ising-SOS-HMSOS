-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CoefficientRgComplexBetaCauchy
public import TiltedIsing.Impl.RG.CoefficientRgCriticalHistoryDirections
import TiltedIsing.Impl.RG.CriticalFlowComplexRealShells
import TiltedIsing.Impl.RG.CriticalFlowReferenceTrimReality
import TiltedIsing.Impl.RG.JetKernelBetaNormalization
import Mathlib.Tactic

/-! # Signed readouts for the real restriction -/

public section

open scoped ComplexConjugate

namespace TiltedIsing.Impl.RG

/-- At a prescribed real scalar prefix, the complex pure-reference
recursion is the real -sampled recursion as an actual kernel. This
uses the same matching shell, local quartic and terminal convention
(§5.4.1 [`sec:infrared-scales`]; §5.4.2 [`sec:critical-flow`]). -/
theorem coefficientRgComplexReferenceUnrescaled_ofReal
    (D : AdaptedInfraredCutoffData) (l z : ℕ → ℝ) (hz : z 0 = 0) (j : ℕ) :
    criticalComplexCanonicalUnrescaled D (criticalComplexPureHistory fun k => (l k : ℂ))
      (JetKernel.zero D.shell.p) (fun k => (z k : ℂ)) true j =
      criticalCanonicalReferenceUnrescaled D l z j := by
  let _ : JetSamplingKernel := jetF54SamplingKernel D
  let P : JetKernelPrescribedHistory :=
    ⟨fun k => ⟨fun _ => (0 : ℂ) / 2, 0, l k⟩,
      fun k => if k < j then 1 + (z (k + 1) : ℂ) else 1⟩
  have hP : P = criticalCanonicalReadoutHistory l z j := by
    simp [P, criticalCanonicalReadoutHistory, criticalPureReferenceHistory, Pi.zero_def]
  let g := fun k => sourceRGShellPairing D (criticalComplexShells D (fun n => (z n : ℂ)) true k)
  have hg : g = criticalCanonicalReferencePairing D z := by
    funext k
    change sourceRGShellPairing D (criticalComplexShells D (fun n => (z n : ℂ)) true k) = _
    rw [criticalComplexShells_ofReal D z hz true k]
    rfl
  change (jetKernelCanonicalIntegration g).integration j
    ((jetKernelCanonicalIntegration g).flowInput D.shell P (JetKernel.zero D.shell.p) j) = _
  rw [hg, hP]
  rfl

/-- The scalar equality follows once the signed raw and reference
outputs agree on a positive symbol ball and the kinetic quotient
is real along the actual real causal prefixes. The complex recursion
then uses that same real scalar at every scale (§5.4.1 [`sec:infrared-scales`]; §5.4.2 [`sec:critical-flow`]). -/
theorem coefficientRgComplexScalarHistory_of_referenceSymbols
    (D : AdaptedInfraredCutoffData) (l : ℕ → ℝ) :
    let Dh := criticalHalfCutoff D
    let ref := criticalMatchingShell Dh (adaptedInfraredCutoff D 0) true
    let R := sourceCriticalNormalization Dh ref l
    (∀ j, ∃ a : ℝ, 0 < a ∧
      (criticalReferenceUnrescaled Dh ref l R.z j).SymbolEquivalent a
        (criticalCanonicalReferenceUnrescaled D l R.z j)) →
    (∀ j, (((criticalCanonicalReferenceUnrescaled D l R.z j).localReadout
      (infraredScale D.shell (j + 1))).slope 0 0 /
        linearDispersion D.shell 0 (jetMomentumBasis 0)).im = 0) →
    ∀ k, criticalComplexScalarHistory D (fun k => (l k : ℂ)) k = (R.z k : ℂ) := by
  intro Dh ref R hsymbol him k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    cases k with
    | zero => rw [criticalComplexScalarHistory, R.z_zero, Complex.ofReal_zero]
    | succ j =>
      let Raw := criticalReferenceUnrescaled Dh ref l R.z j
      let S := criticalCanonicalReferenceUnrescaled D l R.z j
      let U := criticalComplexCanonicalUnrescaled D
        (criticalComplexPureHistory fun k => (l k : ℂ)) (JetKernel.zero D.shell.p)
        (criticalComplexScalarHistory D fun k => (l k : ℂ)) true j
      have hU : U = S :=
        (criticalComplexCanonicalUnrescaled_congr_prefix D _ _ true j
          (fun k hk => ih k (Nat.lt_succ_of_le hk))).trans
          (coefficientRgComplexReferenceUnrescaled_ofReal D l R.z R.z_zero j)
      have hprefix (a : ℕ → ℝ) (k : ℕ) (hk : k ≤ j) :
          criticalExtendPrefix (fun i : Fin (j + 1) => a i.val) k = a k :=
        dite_eq_left (Nat.lt_succ_of_le hk)
      have hR : R.z (j + 1) = criticalReferenceScalarReadout Dh j Raw := by
        rw [(R.step j).1]
        exact congrArg (criticalReferenceScalarReadout Dh j)
          (criticalReferenceUnrescaled_congr_prefix Dh ref j (hprefix l) (hprefix R.z))
      obtain ⟨a, ha, hcomp⟩ := hsymbol j
      have hread := hcomp.localReadout_eq ha (infraredScale Dh.shell (j + 1))
      let q := (S.localReadout (infraredScale D.shell (j + 1))).slope 0 0 /
        linearDispersion D.shell 0 (jetMomentumBasis 0)
      have hRq : R.z (j + 1) = q.re := by
        rw [hR, criticalReferenceScalarReadout, hread]
        rfl
      have hz : criticalComplexScalarHistory D (fun k => (l k : ℂ)) (j + 1) = q := by
        have hstep := criticalComplexScalarHistory_step D (fun k => (l k : ℂ)) j
        change _ = (U.localReadout (infraredScale D.shell (j + 1))).slope 0 0 /
          linearDispersion D.shell 0 (jetMomentumBasis 0) at hstep
        simpa only [hU] using hstep
      rw [hz, hRq]
      exact Complex.ext (Complex.ofReal_re _).symm (by simpa only [Complex.ofReal_im] using him j)

/-- The ordered quartic increment of the complex pure-reference
recursion restricts to the real causal beta. The reality relation
makes the quartic readout real, and the common scalar is used twice
in the normalization (§5.4.1 [`sec:infrared-scales`]; §5.4.2 [`sec:critical-flow`]). -/
theorem coefficientRgComplexReferenceQuartic_eq_real_of_symbols
    (D : AdaptedInfraredCutoffData) (l : ℕ → ℝ) :
    let Dh := criticalHalfCutoff D
    let ref := criticalMatchingShell Dh (adaptedInfraredCutoff D 0) true
    let R := sourceCriticalNormalization Dh ref l
    let z := criticalComplexScalarHistory D (fun k => (l k : ℂ))
    (∀ j, ∃ a : ℝ, 0 < a ∧
      (criticalReferenceUnrescaled Dh ref l R.z j).SymbolEquivalent a
        (criticalCanonicalReferenceUnrescaled D l R.z j)) →
    (∀ k, z k = (R.z k : ℂ)) →
    ∀ j,
      (criticalComplexOutputReadout D (criticalComplexPureHistory fun k => (l k : ℂ))
        (JetKernel.zero D.shell.p) z true j).2.2 - (l j : ℂ) =
        (sourceCausalReferenceBeta Dh ref l j : ℂ) := by
  intro Dh ref R z hRef hz j
  have hz : z = fun k => (R.z k : ℂ) := funext hz
  let S := criticalCanonicalReferenceUnrescaled D l R.z j
  let s := infraredScale D.shell (j + 1)
  let t := infraredScale Dh.shell (j + 1)
  have hU : criticalComplexCanonicalUnrescaled D (criticalComplexPureHistory (fun k => (l k : ℂ)))
      (JetKernel.zero D.shell.p) z true j = S := by
    rw [hz]
    exact coefficientRgComplexReferenceUnrescaled_ofReal D l R.z R.z_zero j
  let u := (S.localReadout s).quartic
  have hu : conj u = u :=
    (criticalCanonicalReferenceUnrescaled_localReadout_real D l R.z j).2.2
  have huReal : (u.re : ℂ) = u := by
    apply Complex.ext
    · simp
    · have h := congrArg Complex.im hu
      simp only [Complex.conj_im] at h
      simpa only [Complex.ofReal_im] using (show (0 : ℝ) = u.im by linarith)
  obtain ⟨b, hb, hRef⟩ := hRef j
  have hRaw := hRef.localReadout_eq hb t
  have hβ : sourceCausalReferenceBeta Dh ref l j =
      u.re / (1 + R.z (j + 1)) ^ 2 - l j := by
    change ((criticalReferenceUnrescaled Dh ref l R.z j).localReadout t).quartic.re /
      (1 + R.z (j + 1)) ^ 2 - l j = _
    rw [hRaw]
    rfl
  have hread : (criticalComplexOutputReadout D (criticalComplexPureHistory (fun k => (l k : ℂ)))
      (JetKernel.zero D.shell.p) z true j).2.2 =
      (1 + (R.z (j + 1) : ℂ))⁻¹ ^ 2 * u := by
    unfold criticalComplexOutputReadout
    rw [hU, JetKernel.localReadout_normalize, congrFun hz (j + 1)]
    rfl
  rw [hread, hβ]
  push_cast
  rw [huReal, div_eq_mul_inv, inv_pow, mul_comm u]

/-- Compatibility on the two signed symbol outputs yields the real
restriction field of the two-history assembly. The pure reference
quartic is real by the reflection identity, so the real beta
addend uses the precise scalar field rescaling (§5.4.1 [`sec:infrared-scales`]; §5.4.2 [`sec:critical-flow`]). -/
theorem coefficientRgCausalBeta_eq_complex_add_reference_of_symbols
    (D : AdaptedInfraredCutoffData) (V : JetKernel D.shell.p) (H : SourceCriticalHistory) :
    let Dh := criticalHalfCutoff D
    let χ := adaptedInfraredCutoff D 0
    let full := criticalMatchingShell Dh χ false
    let ref := criticalMatchingShell Dh χ true
    let R := sourceCriticalNormalization Dh ref H.lambda
    let g := criticalCausalShells Dh full R.z R.Z false
    let P := sourceCriticalPrescribedHistory H (fun k => 1 + (R.z (k + 1) : ℂ))
    let Q := coefficientRgComplexHistoryOfReal H
    let z := criticalComplexScalarHistory D Q.lambda
    (∀ j, ∃ a : ℝ, 0 < a ∧
      (criticalReferenceUnrescaled Dh ref H.lambda R.z j).SymbolEquivalent a
        (criticalCanonicalReferenceUnrescaled D H.lambda R.z j)) →
    (∀ j, (((criticalCanonicalReferenceUnrescaled D H.lambda R.z j).localReadout
      (infraredScale D.shell (j + 1))).slope 0 0 /
        linearDispersion D.shell 0 (jetMomentumBasis 0)).im = 0) →
    ∀ j, ∀ a : ℝ, 0 < a →
      (sourceRGIntegratedKernel Dh g P V (j + 1)).SymbolEquivalent a
        ((criticalComplexCanonicalUnrescaled D Q V z false j).normalize (1 + z (j + 1))) →
      jetFlowLocalEncode (sourceCausalCriticalBeta Dh full ref V H j) =
        sourceCriticalComplexNonreferenceBeta D V Q j +
          (0, 0, (sourceCausalReferenceBeta Dh ref H.lambda j : ℂ)) := by
  intro Dh χ full ref R g P Q z hRef hIm j a ha hFull
  have hz : z = fun k => (R.z k : ℂ) :=
    funext (coefficientRgComplexScalarHistory_of_referenceSymbols D H.lambda hRef hIm)
  have he := coefficientRgCausalBeta_eq_complex_of_symbolEquivalent D V H j ha
    (congrFun hz (j + 1)) hFull
  refine he.trans ?_
  congr 1
  exact congrArg (fun x : ℂ => ((0, 0, x) : JetFlowLocalVector))
    (coefficientRgComplexReferenceQuartic_eq_real_of_symbols D H.lambda hRef (congrFun hz) j)

end TiltedIsing.Impl.RG
