-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ConditionalRenormalizedTreesSourceClasses
public import TiltedIsing.Impl.RG.CriticalFlowPhysicalShellReality
import TiltedIsing.Impl.RG.JetKernelSymbolPermutation
import TiltedIsing.Impl.RG.JetKernelSymbolJets
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Tactic

/-! # Conjugation of zero-momentum localization, §5.4.1 [`sec:infrared-scales`]; the proof of Theorem 5.25 [`thm:critical-flow-fixed-dispersion`] -/

public section

open scoped ComplexConjugate
namespace TiltedIsing.Impl.RG

/-- Exchange both ordered black–white pairs of the quartic vertex. -/
@[expose] def criticalQuarticExchange : Equiv.Perm (Fin 4) :=
  (Equiv.swap 0 2).trans (Equiv.swap 1 3)

/-- The exchange of pairs has positive exterior sign. -/
theorem criticalQuarticExchange_sign : Equiv.Perm.sign criticalQuarticExchange = 1 := by
  decide

/-- The real subspace of the Taylor coefficients has conjugate masses,
negative conjugate slopes, and a real quartic value. -/
@[expose] def CriticalLocalCoefficientsReal (l : JetLocalCoefficients) : Prop :=
  (∀ w, l.nu (criticalFermiExchange w) = conj (l.nu w)) ∧
    (∀ w a, l.slope (criticalFermiExchange w) a = -conj (l.slope w a)) ∧
    conj l.quartic = l.quartic

/-- Taylor localization carries reflection-conjugation of the ordered
symbols into the three physical reality relations. -/
theorem JetKernel.localReadout_real_of_conjugateSymbols
    {p : Fin 2 → ℝ × ℝ} (K : JetKernel p) (s : ℝ)
    (h₂ : ∀ w q, K.symbol 1 (jetQuadraticLabels (criticalFermiExchange w)) (fun _ => -q) =
      conj (K.symbol 1 (jetQuadraticLabels w) (fun _ => q)))
    (h₄ : K.symbol 3 criticalQuarticExchange 0 = conj (K.symbol 3 id 0)) :
    CriticalLocalCoefficientsReal (K.localReadout s) := by
  refine ⟨?_, ?_, ?_⟩
  · intro w
    change K.symbol 1 (jetQuadraticLabels (criticalFermiExchange w)) 0 / (s : ℂ) =
      conj (K.symbol 1 (jetQuadraticLabels w) 0 / (s : ℂ))
    rw [map_div₀, Complex.conj_ofReal]
    congr 1
    simpa only [neg_zero, Pi.zero_def] using h₂ w (0 : ℝ × ℝ)
  · intro w a
    let f := fun t : ℝ => K.symbol 1 (jetQuadraticLabels w) (fun _ => t • jetMomentumBasis a)
    let g := fun t : ℝ => K.symbol 1 (jetQuadraticLabels (criticalFermiExchange w))
      (fun _ => t • jetMomentumBasis a)
    have hg : (fun t : ℝ => g (-t)) = fun t => conj (f t) := by
      funext t
      simpa only [f, g, neg_smul] using h₂ w (t • jetMomentumBasis a)
    change deriv g 0 = -conj (deriv f 0)
    have he : deriv (fun t : ℝ => g (-t)) 0 = conj (deriv f 0) := by
      rw [hg]
      by_cases hd : DifferentiableAt ℝ f 0
      · exact (Complex.conjCLE.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt 0
          hd.hasDerivAt).deriv
      · have hc : ¬ DifferentiableAt ℝ (fun t : ℝ => conj (f t)) 0 := by
          intro hc
          apply hd
          have h := Complex.conjCLE.toContinuousLinearMap.differentiableAt.comp 0 hc
          simpa [Function.comp_def] using h
        simp only [deriv_zero_of_not_differentiableAt hc, deriv_zero_of_not_differentiableAt hd, map_zero]
    rw [deriv_comp_neg, neg_zero] at he
    linear_combination -he
  · change conj (K.symbol 3 id 0) = K.symbol 3 id 0
    rw [← h₄]
    have hc : InfraredReciprocalMomentum
        (jetWordMomentum p (fun i : Fin 4 => (id i, JetMultiIndex.zero)) +
          jetQuasiMomentum (id : Fin 4 → Fin 4) 0) := by
      refine ⟨0, 0, ?_⟩
      simp [jetWordMomentum, jetQuasiMomentum, jetLabelSign,
        infraredSignedMomentum, infraredLabelFlavor, Fin.sum_univ_succ]
      rfl
    simpa [Function.id_comp, Pi.zero_comp, criticalQuarticExchange_sign] using K.symbol_permute 3 id 0 hc criticalQuarticExchange

/-- The difference defining the beta increment preserves the reality
relations for the output and the propagated local part. -/
theorem sourceRGAction_betaIncrement_real_of_localParts
    {D : AdaptedInfraredCutoffData} {j : ℕ} (U : SourceRGAction D j)
    (l : JetLocalCoefficients)
    (hU : CriticalLocalCoefficientsReal (SourceRGAction.localPart U))
    (hl : CriticalLocalCoefficientsReal l) :
    CriticalLocalCoefficientsReal (SourceRGAction.betaIncrement U l) := by
  refine ⟨?_, ?_, ?_⟩
  · intro w
    simp [SourceRGAction.betaIncrement, hU.1 w, hl.1 w]
  · intro w a
    simp [SourceRGAction.betaIncrement, hU.2.1 w a, hl.2.1 w a, sub_eq_add_neg, add_comm]
  · simp [SourceRGAction.betaIncrement, hU.2.2, hl.2.2]

end TiltedIsing.Impl.RG
