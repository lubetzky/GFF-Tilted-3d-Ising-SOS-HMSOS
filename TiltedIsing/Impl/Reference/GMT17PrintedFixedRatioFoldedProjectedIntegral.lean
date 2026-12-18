-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PrintedFixedRatioFoldedOrderedIntegral
import TiltedIsing.Impl.RG.JetKernelLowSymbolInterior
import TiltedIsing.Impl.RG.CoefficientRgReferenceWickOrderedExpansion
import Mathlib.Tactic

/-! # Exterior projection of the folded routed integral -/

public section

open Classical
open scoped BigOperators

namespace TiltedIsing.Impl.Reference.GMT17Printed

open GMT17Native TiltedIsing.Impl.RG

/-- The original folded contraction's projected symbol is the finite sum
of its signed rooted integrals, with the same exterior permutations and
factorial as the original datum (Lemma 5.23 [`lem:reference-localization-comparison`]). -/
theorem foldedTaylorMaskedContraction_symbol_eq_routedIntegrals
    (D : AdaptedInfraredCutoffData) (E : InfraredShellData) (w₀ z : ℕ → ℝ)
    (hz : z 0 = 0) {j : ℕ} (hj : 1 ≤ j) (hguard : ∀ k ≤ j, |z k| ≤ 1 / 96)
    {r q n : ℕ} [Nonempty (Fin r)]
    (A : GaussianOccurrenceFamily (Fin r) (q + q + (n + 2)))
    (heven : ∀ v, Even (A.words v).length)
    (d : Fin r → ℕ) (hd : ∀ v, (A.words v).length = d v + 2)
    (K : Fin r → JetKernel chartCellFermi) (mask : (v : Fin r) → (Fin (d v + 2) → Fin 4) → Prop)
    {κ ρ s c₁ cΓ : ℝ}
    (S : JetKernelTreeShellControl (printedFixedRatioFoldedLine E w₀ z j 1)
      κ s c₁ cΓ)
    (hκ : 0 < κ) (hρ : 0 < ρ) (hK : ∀ v, (K v).FiniteAt κ ρ s)
    (hExact : ∀ v, (K v).ExactMomentumSupport (chartCellSamplingRadius E j))
    (α : Fin (n + 2) → Fin 4) (u : Fin (n + 2) → ℝ × ℝ)
    (hu : JetPhysicalCarrier chartCellFermi (chartCellSamplingRadius E j) α u) :
    let g := printedFixedRatioFoldedLine E w₀ z j 1
    let M (v : Fin r) (a : Fin (A.words v).length → JetLeg) :=
      mask v (fun i => (a (Fin.cast (hd v).symm i)).1)
    let C := JetKernel.oneStepMaskedContraction g A (by omega) heven M K
    C.symbol (n + 1) α u = ((Nat.factorial (n + 2) : ℂ)⁻¹) *
      ∑ π : Equiv.Perm (Fin (n + 2)), (Equiv.Perm.sign π : ℂ) *
        (A.wickSign * ∑ σ : Equiv.Perm (Fin q), ∑ w : Fin q → Fin 2,
          foldedTaylorWickRoutedIntegral D z j A σ w (α ∘ π) (u ∘ π) d hd K mask) := by
  intro g M C
  let pivot (v : Fin r) : Fin (A.words v).length := ⟨0, by rw [hd]; omega⟩
  have hword (v : Fin r) : 2 ≤ (A.words v).length := by rw [hd]; omega
  have hs := (coefficientRgOrderedSymbol_eq_wickExpansion_of_shellControl A pivot hword heven
    M K S hκ hρ hK α u).1
  rw [JetKernel.oneStepMaskedContraction_symbol_eq_of_pinned A heven M K g α u hu hs]
  congr 1
  apply Finset.sum_congr rfl
  intro π _
  rw [foldedTaylorOrderedSymbol_eq_routedIntegrals_of_shellControl D E w₀ z hz hj hguard A heven
    (α ∘ π) (u ∘ π) d hd K mask S hκ hρ hK hExact (hu.permute π)]

end TiltedIsing.Impl.Reference.GMT17Printed
