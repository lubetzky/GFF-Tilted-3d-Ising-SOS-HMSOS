-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.MatchedBulkFlowMatchingMap
public import TiltedIsing.Impl.RG.CriticalFlowCausalBeta
import Mathlib.Tactic

/-! # A fixed point of the matching map gives both quadratic jets, the proof of Theorem 5.29 [`thm:matched-bulk-flow`] -/

public section
open scoped ComplexConjugate
namespace TiltedIsing.Impl.RG

/-- The real physical chart retains only the plus-flavor quadratic
coefficients. Reality determines the unused entries. -/
@[expose] def criticalPlusQuadratic
    (q : CriticalNuJet (Fin 2) × CriticalVJet (Fin 2 × Fin 2)) :
    PhysicalChartParameter :=
  (q.1 0, (q.2 (0, 0), q.2 (0, 1)))

/-- Matching the plus jets suffices at the full real quadratic history. -/
theorem matchedBulkFlow_initialQuadratic_of_fixedPoint
    (H H' : SourceCriticalHistory) (hH : SourceCriticalHistoryReal H)
    (hH' : SourceCriticalHistoryReal H')
    (s₀ : ℝ) (σ : ℂ) (gradient : ℂ × ℂ) (y : PhysicalChartParameter)
    (hphysical : criticalPlusQuadratic (H.q 0) = y + matchedBulkFlowCorrection s₀ σ gradient)
    (hfixed : criticalPlusQuadratic (H'.q 0) - matchedBulkFlowCorrection s₀ σ gradient = y) :
    H.q 0 = H'.q 0 := by
  have he := hphysical.trans ((matchedBulkFlow_fixed_iff_quadratic
    y (criticalPlusQuadratic (H'.q 0)) s₀ σ gradient).mp hfixed)
  have hν := congrArg Prod.fst he
  have hv₀ := congrArg (fun q : PhysicalChartParameter => q.2.1) he
  have hv₁ := congrArg (fun q : PhysicalChartParameter => q.2.2) he
  have hex : criticalFermiExchange 0 = 1 := by decide
  have hν₁ := (hH.1 0 0).trans ((congrArg conj hν).trans (hH'.1 0 0).symm)
  have hv (a : Fin 2) (ha : (H.q 0).2 (0, a) = (H'.q 0).2 (0, a)) :
      (H.q 0).2 (1, a) = (H'.q 0).2 (1, a) := by
    have h := (hH.2 0 0 a).trans ((congrArg (fun z : ℂ => -conj z) ha).trans (hH'.2 0 0 a).symm)
    simpa only [hex] using h
  apply Prod.ext
  · funext w
    fin_cases w
    · exact hν
    · change (H.q 0).1 1 = (H'.q 0).1 1
      simpa only [hex] using hν₁
  · funext wa
    obtain ⟨w, a⟩ := wa
    have ha : (H.q 0).2 (0, a) = (H'.q 0).2 (0, a) := by
      fin_cases a
      · exact hv₀
      · exact hv₁
    fin_cases w
    · exact ha
    · exact hv a ha

end TiltedIsing.Impl.RG
