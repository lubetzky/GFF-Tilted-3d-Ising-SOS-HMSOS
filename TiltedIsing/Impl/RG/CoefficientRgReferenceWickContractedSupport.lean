-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CoefficientRgReferenceWickOrderedIntegral
import TiltedIsing.Impl.RG.JetKernelLowSymbolInterior
import Mathlib.Tactic

/-! # Exact momentum support after the signed exterior projection -/

public section

open Classical
open scoped BigOperators

namespace TiltedIsing.Impl.RG

/-- The exterior projection of a fixed signed reference contraction
has exact momentum support on the physical carrier. Each complete
ordered Wick test vanishes there at a nonzero reciprocal total
momentum, and every exterior permutation retains that same total.
All positive even retained degrees are covered
(§5.4.1 [`sec:infrared-scales`]; the proof of Lemma 5.19 [`lem:all-order-reference-sampling`]). -/
theorem JetKernel.oneStepMaskedContraction_exactMomentumSupport_of_shellControl
    (D : AdaptedInfraredCutoffData) (z : ℕ → ℂ) (j : ℕ) (hz : ‖z j‖ < 1)
    {r q n : ℕ} [Nonempty (Fin r)]
    (A : GaussianOccurrenceFamily (Fin r) (q + q + (n + 2)))
    (heven : ∀ v, Even (A.words v).length)
    (d : Fin r → ℕ) (hd : ∀ v, (A.words v).length = d v + 2)
    (K : Fin r → JetKernel D.shell.p) (mask : (v : Fin r) → (Fin (d v + 2) → Fin 4) → Prop)
    {κ ρ s c₁ cΓ : ℝ}
    (S : JetKernelTreeShellControl (sourceRGShellPairing D (criticalComplexShells D z true j))
      κ s c₁ cΓ)
    (hκ : 0 < κ) (hρ : 0 < ρ) (hK : ∀ v, (K v).FiniteAt κ ρ s)
    (hExact : ∀ v, (K v).ExactMomentumSupport (jetEnlargedSamplingRadius D j)) :
    let g := sourceRGShellPairing D (criticalComplexShells D z true j)
    let M (v : Fin r) (c : Fin (A.words v).length → JetLeg) :=
      mask v (fun i => (c (Fin.cast (hd v).symm i)).1)
    (JetKernel.oneStepMaskedContraction g A (by omega) heven M K).ExactMomentumSupport
      (jetEnlargedSamplingRadius D j) := by
  intro g M N α u hu hne
  by_cases hN : N = n + 1
  · subst N
    let pivot (v : Fin r) : Fin (A.words v).length := ⟨0, by rw [hd]; omega⟩
    have hword (v : Fin r) : 2 ≤ (A.words v).length := by rw [hd]; omega
    have hs := (coefficientRgOrderedSymbol_eq_wickExpansion_of_shellControl A pivot hword heven
      M K S hκ hρ hK α u).1
    by_contra htot
    apply hne
    rw [JetKernel.oneStepMaskedContraction_symbol_eq_of_pinned A heven M K g α u hu hs]
    suffices (∑ π : Equiv.Perm (Fin (n + 2)), (Equiv.Perm.sign π : ℂ) *
        coefficientRgOrderedSymbol
          (jetKernelOneStepNormalizedContraction A g.value (jetKernelOneStepMaskedInput A M K))
          (α ∘ π) (u ∘ π)) = 0 by rw [this, mul_zero]
    apply Finset.sum_eq_zero
    intro π _
    rw [coefficientRgReferenceOrderedSymbol_eq_routedIntegrals_of_shellControl D z j hz A heven
      (α ∘ π) (u ∘ π) d hd K mask S hκ hρ hK hExact (hu.permute π)]
    have hπ : (∑ i, infraredPhysicalMomenta D.shell.p (α ∘ π) (u ∘ π) i) ≠ 0 := by
      change (∑ i, infraredPhysicalMomenta D.shell.p α u (π i)) ≠ 0
      rwa [Equiv.sum_comp π (infraredPhysicalMomenta D.shell.p α u)]
    have hz (σ : Equiv.Perm (Fin q)) (w : Fin q → Fin 2) :
        coefficientRgReferenceWickRoutedIntegral D z j A σ w (α ∘ π) (u ∘ π)
          d hd K mask = 0 := by
      unfold coefficientRgReferenceWickRoutedIntegral
      split
      · simp only [ite_eq_right hπ, MeasureTheory.integral_zero, mul_zero]
      · rfl
    simp only [hz, Finset.sum_const_zero, mul_zero]
  · exfalso
    apply hne
    have hdegree : N + 1 ≠ n + 2 := by omega
    simp only [JetKernel.symbol, JetKernel.oneStepMaskedContraction,
      JetKernel.oneStepSector, dite_eq_right hdegree, zero_mul, tsum_zero, Finset.sum_const_zero]

end TiltedIsing.Impl.RG
