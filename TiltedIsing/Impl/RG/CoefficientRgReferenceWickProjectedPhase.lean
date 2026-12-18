-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CoefficientRgReferenceWickIntegralPhase
import TiltedIsing.Impl.RG.JetKernelLowSymbolInterior
import Mathlib.Tactic

/-! # Transporting reference phases through the signed exterior projection -/

public section

open Classical
open scoped BigOperators

namespace TiltedIsing.Impl.RG

/-- A common phase of the individual signed matching integrals is
the phase of the actual exterior-projected symbol. The complete
internal flavor tuples may be reindexed while the original Wick
permutation, exterior signs, and factorial stay in place
(§5.4.1 [`sec:infrared-scales`]; the proof of Lemma 5.19 [`lem:all-order-reference-sampling`]). -/
theorem JetKernel.oneStepMaskedContraction_phase_of_routedIntegrals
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
    (hExact : ∀ v, (K v).ExactMomentumSupport (jetEnlargedSamplingRadius D j))
    (α α' : Fin (n + 2) → Fin 4) (u u' : Fin (n + 2) → ℝ × ℝ)
    (hu : JetPhysicalCarrier D.shell.p (jetEnlargedSamplingRadius D j) α u)
    (hu' : JetPhysicalCarrier D.shell.p (jetEnlargedSamplingRadius D j) α' u')
    (F : Equiv.Perm (Fin q → Fin 2)) (c : ℂ)
    (hphase : ∀ (π : Equiv.Perm (Fin (n + 2))) (σ : Equiv.Perm (Fin q)) (w : Fin q → Fin 2),
      coefficientRgReferenceWickRoutedIntegral D z j A σ (F w) (α' ∘ π) (u' ∘ π) d hd K mask =
        c * coefficientRgReferenceWickRoutedIntegral D z j A σ w (α ∘ π) (u ∘ π) d hd K mask) :
    let g := sourceRGShellPairing D (criticalComplexShells D z true j)
    let M (v : Fin r) (a : Fin (A.words v).length → JetLeg) :=
      mask v (fun i => (a (Fin.cast (hd v).symm i)).1)
    let C := JetKernel.oneStepMaskedContraction g A (by omega) heven M K
    C.symbol (n + 1) α' u' = c * C.symbol (n + 1) α u := by
  intro g M C
  let pivot (v : Fin r) : Fin (A.words v).length := ⟨0, by rw [hd]; omega⟩
  have hword (v : Fin r) : 2 ≤ (A.words v).length := by rw [hd]; omega
  let int (a : Fin (n + 2) → Fin 4) (p : Fin (n + 2) → ℝ × ℝ)
      (π : Equiv.Perm (Fin (n + 2))) (σ : Equiv.Perm (Fin q)) (w : Fin q → Fin 2) :=
    coefficientRgReferenceWickRoutedIntegral D z j A σ w (a ∘ π) (p ∘ π) d hd K mask
  have hform (a : Fin (n + 2) → Fin 4) (p : Fin (n + 2) → ℝ × ℝ)
      (hp : JetPhysicalCarrier D.shell.p (jetEnlargedSamplingRadius D j) a p) :
      C.symbol (n + 1) a p = ((Nat.factorial (n + 2) : ℂ)⁻¹) *
        ∑ π : Equiv.Perm (Fin (n + 2)), (Equiv.Perm.sign π : ℂ) *
          (A.wickSign * ∑ σ : Equiv.Perm (Fin q), ∑ w : Fin q → Fin 2, int a p π σ w) := by
    have hs := (coefficientRgOrderedSymbol_eq_wickExpansion_of_shellControl A pivot hword heven
      M K S hκ hρ hK a p).1
    rw [JetKernel.oneStepMaskedContraction_symbol_eq_of_pinned A heven M K g a p hp hs]
    congr 1
    apply Finset.sum_congr rfl
    intro π _
    rw [coefficientRgReferenceOrderedSymbol_eq_routedIntegrals_of_shellControl D z j hz A heven
      (a ∘ π) (p ∘ π) d hd K mask S hκ hρ hK hExact (hp.permute π)]
  rw [hform α' u' hu', hform α u hu]
  have hi (π : Equiv.Perm (Fin (n + 2))) (σ : Equiv.Perm (Fin q)) :
      (∑ w, int α' u' π σ w) = c * ∑ w, int α u π σ w := by
    rw [← Equiv.sum_comp F (fun w => int α' u' π σ w), Finset.mul_sum]
    exact Finset.sum_congr rfl (fun w _ => hphase π σ w)
  have hπ (π : Equiv.Perm (Fin (n + 2))) :
      (Equiv.Perm.sign π : ℂ) * (A.wickSign * ∑ σ, ∑ w, int α' u' π σ w) =
        c * ((Equiv.Perm.sign π : ℂ) * (A.wickSign * ∑ σ, ∑ w, int α u π σ w)) := by
    simp only [hi, ← Finset.mul_sum]
    ring
  simp only [hπ, ← Finset.mul_sum]
  ring

end TiltedIsing.Impl.RG
