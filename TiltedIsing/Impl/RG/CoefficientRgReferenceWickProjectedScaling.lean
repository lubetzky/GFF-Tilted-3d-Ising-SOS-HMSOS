-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CoefficientRgReferenceWickDeterminant
public import TiltedIsing.Impl.RG.CoefficientRgReferenceWickProjectedPhase
import all TiltedIsing.Impl.RG.CoefficientRgReferenceQuarticSymbolPhase
import all TiltedIsing.Impl.RG.CoefficientRgReferenceFlavorSupport
import TiltedIsing.Impl.RG.JetKernelLowSymbolInterior
import Mathlib.Tactic

/-! # The determinant factor in the signed exterior projection -/

public section

open Classical
open scoped BigOperators

namespace TiltedIsing.Impl.RG

private theorem referenceMaskedSymbol_eq_signedRoutes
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
    (α : Fin (n + 2) → Fin 4) (u : Fin (n + 2) → ℝ × ℝ)
    (hu : JetPhysicalCarrier D.shell.p (jetEnlargedSamplingRadius D j) α u) :
    let g := sourceRGShellPairing D (criticalComplexShells D z true j)
    let M (v : Fin r) (a : Fin (A.words v).length → JetLeg) :=
      mask v (fun i => (a (Fin.cast (hd v).symm i)).1)
    let C := JetKernel.oneStepMaskedContraction g A (by omega) heven M K
    C.symbol (n + 1) α u = ((Nat.factorial (n + 2) : ℂ)⁻¹) *
      ∑ π : Equiv.Perm (Fin (n + 2)), (Equiv.Perm.sign π : ℂ) *
        (A.wickSign * ∑ σ : Equiv.Perm (Fin q), ∑ w : Fin q → Fin 2,
          coefficientRgReferenceWickRoutedIntegral D z j A σ w (α ∘ π) (u ∘ π) d hd K mask) := by
  intro g M C
  let pivot (v : Fin r) : Fin (A.words v).length := ⟨0, by rw [hd]; omega⟩
  have hword (v : Fin r) : 2 ≤ (A.words v).length := by rw [hd]; omega
  have hs := (coefficientRgOrderedSymbol_eq_wickExpansion_of_shellControl A pivot hword heven
    M K S hκ hρ hK α u).1
  rw [JetKernel.oneStepMaskedContraction_symbol_eq_of_pinned A heven M K g α u hu hs]
  congr 1
  apply Finset.sum_congr rfl
  intro π _
  rw [coefficientRgReferenceOrderedSymbol_eq_routedIntegrals_of_shellControl D z j hz A heven
    (α ∘ π) (u ∘ π) d hd K mask S hκ hρ hK hExact (hu.permute π)]

/-- A common factor of the signed routed integrals multiplies the
actual masked contraction on the two charts. The Wick permutation,
the exterior antisymmetrizer and the factorial have the same weights
on both sides (§5.4.1 [`sec:infrared-scales`]; the proof of Lemma 5.19 [`lem:all-order-reference-sampling`]; the proof of Lemma 5.28 [`lem:critical-data-moving-dispersion`]). -/
theorem JetKernel.oneStepMaskedContraction_scaling_of_routedIntegrals
    (D D₀ : AdaptedInfraredCutoffData) (z : ℕ → ℂ) (j : ℕ) (hz : ‖z j‖ < 1)
    {r q n : ℕ} [Nonempty (Fin r)]
    (A : GaussianOccurrenceFamily (Fin r) (q + q + (n + 2)))
    (heven : ∀ v, Even (A.words v).length)
    (d : Fin r → ℕ) (hd : ∀ v, (A.words v).length = d v + 2)
    (K : Fin r → JetKernel D.shell.p) (K₀ : Fin r → JetKernel D₀.shell.p)
    (mask : (v : Fin r) → (Fin (d v + 2) → Fin 4) → Prop)
    {κ ρ s c₁ cΓ : ℝ}
    (S : JetKernelTreeShellControl (sourceRGShellPairing D (criticalComplexShells D z true j))
      κ s c₁ cΓ)
    (S₀ : JetKernelTreeShellControl (sourceRGShellPairing D₀ (criticalComplexShells D₀ z true j))
      κ s c₁ cΓ)
    (hκ : 0 < κ) (hρ : 0 < ρ)
    (hK : ∀ v, (K v).FiniteAt κ ρ s) (hK₀ : ∀ v, (K₀ v).FiniteAt κ ρ s)
    (hExact : ∀ v, (K v).ExactMomentumSupport (jetEnlargedSamplingRadius D j))
    (hExact₀ : ∀ v, (K₀ v).ExactMomentumSupport (jetEnlargedSamplingRadius D₀ j))
    (α : Fin (n + 2) → Fin 4) (u u₀ : Fin (n + 2) → ℝ × ℝ)
    (hu : JetPhysicalCarrier D.shell.p (jetEnlargedSamplingRadius D j) α u)
    (hu₀ : JetPhysicalCarrier D₀.shell.p (jetEnlargedSamplingRadius D₀ j) α u₀)
    (c : ℂ)
    (hscale : ∀ (π : Equiv.Perm (Fin (n + 2))) (σ : Equiv.Perm (Fin q)) (w : Fin q → Fin 2),
      coefficientRgReferenceWickRoutedIntegral D z j A σ w (α ∘ π) (u ∘ π) d hd K mask =
        c * coefficientRgReferenceWickRoutedIntegral D₀ z j A σ w (α ∘ π) (u₀ ∘ π) d hd K₀ mask) :
    let g := sourceRGShellPairing D (criticalComplexShells D z true j)
    let g₀ := sourceRGShellPairing D₀ (criticalComplexShells D₀ z true j)
    let M (v : Fin r) (a : Fin (A.words v).length → JetLeg) :=
      mask v (fun i => (a (Fin.cast (hd v).symm i)).1)
    (JetKernel.oneStepMaskedContraction g A (by omega) heven M K).symbol (n + 1) α u =
      c * (JetKernel.oneStepMaskedContraction g₀ A (by omega) heven M K₀).symbol (n + 1) α u₀ := by
  intro g g₀ M
  have h := referenceMaskedSymbol_eq_signedRoutes D z j hz A heven d hd K mask S hκ hρ hK hExact α u hu
  have h₀ := referenceMaskedSymbol_eq_signedRoutes D₀ z j hz A heven d hd K₀ mask S₀
    hκ hρ hK₀ hExact₀ α u₀ hu₀
  dsimp only at h h₀
  rw [h, h₀]
  simp only [hscale, ← Finset.mul_sum]
  conv_rhs => rw [← mul_assoc, mul_comm c, mul_assoc, Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro π _
  ring

/-- The bare local quartic scales by the coupling factor and has the
same signed symbol at every pair of physical momenta in the two
charts. Its word carries no differentiation on any occurrence. -/
theorem jetLocalQuartic_symbol_scaling
    (p p₀ : Fin 2 → ℝ × ℝ) (c l : ℂ) (α : Fin 4 → Fin 4)
    (u u₀ : Fin 4 → ℝ × ℝ) :
    (jetLocalQuartic p (c * l)).symbol 3 α u = c * (jetLocalQuartic p₀ l).symbol 3 α u₀ := by
  rw [referenceLocalQuartic_symbol_eq_value, referenceLocalQuartic_symbol_eq_value]
  simp only [jetLocalQuartic, JetKernel.onsite_value, Pi.zero_apply, forall_const,
    ite_true, mul_assoc]

private theorem bareQuartic_referenceFlavorNeutral (p : Fin 2 → ℝ × ℝ) (c : ℂ) :
    (jetLocalQuartic p c).ReferenceFlavorNeutral := by
  apply referenceFlavorNeutral_onsite
  ext w
  fin_cases w <;> decide

/-- In the bare-local quartic restart the determinant comparison has
no inherited-vertex hypothesis. Every incoming word is the actual
undifferentiated quartic, as at shell zero (the proof of Lemma 5.28 [`lem:critical-data-moving-dispersion`]). -/
theorem coefficientRgReferenceWickRoutedIntegral_detScaling_bareQuartic
    (D D₀ : AdaptedInfraredCutoffData) (hs : D.shell.dStar = D₀.shell.dStar)
    (hχ : D.shell.chi = D₀.shell.chi) (z : ℕ → ℂ) (j : ℕ)
    {r q n : ℕ} (A : GaussianOccurrenceFamily (Fin r) (q + q + (n + 1)))
    (σ : Equiv.Perm (Fin q)) (w : Fin q → Fin 2) (α : Fin (n + 1) → Fin 4)
    (u : Fin (n + 1) → ℝ × ℝ) (hα : ∑ i, referenceFlavorCharge (α i) = 0)
    (hd : ∀ v, (A.words v).length = 4) (l : ℂ)
    (mask : (v : Fin r) → (Fin 4 → Fin 4) → Prop) :
    let T := D₀.A.trans D.A.symm
    let Δ := (|LinearMap.det D.A.toLinearEquiv.toLinearMap| /
      |LinearMap.det D₀.A.toLinearEquiv.toLinearMap| : ℝ)
    coefficientRgReferenceWickRoutedIntegral D z j A σ w α (T ∘ u)
        (fun _ => 2) hd (fun _ => jetLocalQuartic D.shell.p ((Δ : ℂ) * l)) mask =
      (Δ : ℂ) ^ ((n - 1) / 2) *
        coefficientRgReferenceWickRoutedIntegral D₀ z j A σ w α u
          (fun _ => 2) hd (fun _ => jetLocalQuartic D₀.shell.p l) mask := by
  intro T Δ
  apply coefficientRgReferenceWickRoutedIntegral_detScaling_of_vertices D D₀ hs hχ z j
    A σ w α u hα (fun _ => 2) hd (fun _ => by decide) _ _ mask
    (fun _ => bareQuartic_referenceFlavorNeutral _ _) (fun _ => bareQuartic_referenceFlavorNeutral _ _)
  intro hc hq G a k t ℓ hline v hmask
  simpa only [Nat.reduceDiv, pow_one] using jetLocalQuartic_symbol_scaling D.shell.p D₀.shell.p
    (Δ : ℂ) l _ _ _

end TiltedIsing.Impl.RG
