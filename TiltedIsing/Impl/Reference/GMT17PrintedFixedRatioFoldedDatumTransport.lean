-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PrintedFixedRatioFoldedMatchingTransport
import all TiltedIsing.Impl.RG.CoefficientRgReferenceWickProjectedScaling
import TiltedIsing.Impl.RG.JetKernelLowSymbolInterior
import Mathlib.Tactic

/-! # Transport after the signed exterior projection -/

public section

open Classical
open scoped BigOperators

namespace TiltedIsing.Impl.Reference.GMT17Printed

open GMT17Native TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Packet3

/-- A fixed folded contraction has exact ordinary momentum support.
The norm hypotheses give the signed ordered Fourier expansion in every
retained degree, so there is no restriction on incoming valences. -/
theorem foldedTaylorMaskedContraction_exactMomentumSupport
    (D : AdaptedInfraredCutoffData) (E : InfraredShellData) (w₀ z : ℕ → ℝ)
    (hz : z 0 = 0) {j : ℕ} (hj : 1 ≤ j) (hguard : ∀ k ≤ j, |z k| ≤ 1 / 96)
    {r q n : ℕ} [Nonempty (Fin r)]
    (A : GaussianOccurrenceFamily (Fin r) (q + q + (n + 2)))
    (heven : ∀ v, Even (A.words v).length)
    (d : Fin r → ℕ) (hd : ∀ v, (A.words v).length = d v + 2)
    (K : Fin r → JetKernel chartCellFermi)
    (mask : (v : Fin r) → (Fin (d v + 2) → Fin 4) → Prop)
    {κ b s c₁ cΓ : ℝ}
    (S : JetKernelTreeShellControl (printedFixedRatioFoldedLine E w₀ z j 1) κ s c₁ cΓ)
    (hκ : 0 < κ) (hb : 0 < b) (hK : ∀ v, (K v).FiniteAt κ b s)
    (hExact : ∀ v, (K v).ExactMomentumSupport (chartCellSamplingRadius E j)) :
    let g := printedFixedRatioFoldedLine E w₀ z j 1
    let M (v : Fin r) (c : Fin (A.words v).length → JetLeg) :=
      mask v (fun i => (c (Fin.cast (hd v).symm i)).1)
    (JetKernel.oneStepMaskedContraction g A (by omega) heven M K).ExactMomentumSupport
      (chartCellSamplingRadius E j) := by
  intro g M N α u hu hne
  by_cases hN : N = n + 1
  · subst N
    by_contra htot
    apply hne
    rw [foldedTaylorMaskedContraction_symbol_eq_routedIntegrals D E w₀ z hz hj hguard
      A heven d hd K mask S hκ hb hK hExact α u hu]
    suffices (∑ π : Equiv.Perm (Fin (n + 2)), (Equiv.Perm.sign π : ℂ) *
        (A.wickSign * ∑ σ : Equiv.Perm (Fin q), ∑ w : Fin q → Fin 2,
          foldedTaylorWickRoutedIntegral D z j A σ w (α ∘ π) (u ∘ π) d hd K mask)) = 0 by
      rw [this, mul_zero]
    apply Finset.sum_eq_zero
    intro π _
    have hπ : (∑ i, infraredPhysicalMomenta chartCellFermi (α ∘ π) (u ∘ π) i) ≠ 0 := by
      change (∑ i, infraredPhysicalMomenta chartCellFermi α u (π i)) ≠ 0
      rwa [Equiv.sum_comp π (infraredPhysicalMomenta chartCellFermi α u)]
    have hz (σ : Equiv.Perm (Fin q)) (w : Fin q → Fin 2) :
        foldedTaylorWickRoutedIntegral D z j A σ w (α ∘ π) (u ∘ π) d hd K mask = 0 := by
      unfold foldedTaylorWickRoutedIntegral
      split
      · simp only [ite_eq_right hπ, MeasureTheory.integral_zero, mul_zero]
      · rfl
    simp only [hz, Finset.sum_const_zero, mul_zero]
  · exfalso
    apply hne
    have hdegree : N + 1 ≠ n + 2 := by omega
    simp only [JetKernel.symbol, JetKernel.oneStepMaskedContraction,
      JetKernel.oneStepSector, dite_eq_right hdegree, zero_mul, tsum_zero, Finset.sum_const_zero]

/-- Transport a complete signed datum of the folded schedule using the
same word masks in the physical chart. The projected comparison keeps
the loop and external-leg conversions inside the original comparison
and uses the original Wick and exterior factorial weights. -/
theorem foldedTaylorMaskedContraction_transport_of_childSymbols
    (D : AdaptedInfraredCutoffData) (cut : {x : ℝ // 0 < x})
    (hcut : cut.val ≤ (physicalNativeShellChart D).shell.dStar.val)
    (E : InfraredShellData) (w₀ z : ℕ → ℝ)
    (hz : z 0 = 0) {j : ℕ} (hj : 1 ≤ j) (hguard : ∀ k ≤ j, |z k| ≤ 1 / 96)
    {r q n : ℕ} [Nonempty (Fin r)]
    (A : GaussianOccurrenceFamily (Fin r) (q + q + (n + 2)))
    (heven : ∀ v, Even (A.words v).length)
    (d : Fin r → ℕ) (hd : ∀ v, (A.words v).length = d v + 2)
    (K : Fin r → JetKernel chartCellFermi)
    (mask : (v : Fin r) → (Fin (d v + 2) → Fin 4) → Prop)
    {κ b s c₁ cΓ κ' b' s' c₁' cΓ' : ℝ}
    (S : JetKernelTreeShellControl (printedFixedRatioFoldedLine E w₀ z j 1) κ s c₁ cΓ)
    (hκ : 0 < κ) (hb : 0 < b) (hK : ∀ v, (K v).FiniteAt κ b s)
    (hExact : ∀ v, (K v).ExactMomentumSupport (chartCellSamplingRadius E j))
    (hKN : ∀ v, (K v).ReferenceFlavorNeutral)
    (hκ' : 0 < κ') (hb' : 0 < b')
    (α : Fin (n + 2) → Fin 4) (u : Fin (n + 2) → Momentum)
    (hu : JetPhysicalCarrier chartCellFermi (chartCellSamplingRadius E j) α u) :
    let D' := criticalResizeCutoff (physicalNativeShellChart D) cut hcut
    let T := foldedCellToPhysicalMomentum D'
    let J := |(foldedCellToPhysicalFrequency D').toLinearEquiv.toLinearMap.det|⁻¹
    let F (a : Fin 4) (p : Momentum) := foldedTaylorWickLegFactor J (foldedTaylorPhysicalLineFactor D') a p
    let g := printedFixedRatioFoldedLine E w₀ z j 1
    let g' := sourceRGShellPairing D' (criticalComplexShells D' (fun k => (z k : ℂ)) true j)
    let M (v : Fin r) (a : Fin (A.words v).length → JetLeg) :=
      mask v (fun i => (a (Fin.cast (hd v).symm i)).1)
    ∀ P : Fin r → JetKernel D'.shell.p,
      JetKernelTreeShellControl g' κ' s' c₁' cΓ' →
      (∀ v, (P v).FiniteAt κ' b' s') →
      (∀ v, (P v).ExactMomentumSupport (jetEnlargedSamplingRadius D' j)) →
      (∀ v, (P v).ReferenceFlavorNeutral) →
      JetPhysicalCarrier D'.shell.p (jetEnlargedSamplingRadius D' j) α (T ∘ u) →
      (∀ v m (b : Fin (m + 1) → Fin 4) (p : Fin (m + 1) → Momentum),
        JetPhysicalCarrier chartCellFermi (chartCellSamplingRadius E j) b p →
        (∑ i, infraredPhysicalMomenta chartCellFermi b p i) = 0 →
        (∑ i, referenceFlavorCharge (b i)) = 0 →
        (K v).symbol m b p = ((J : ℂ) * ∏ i, F (b i) (p i)) * (P v).symbol m b (T ∘ p)) →
      (JetKernel.oneStepMaskedContraction g A (by omega) heven M K).symbol (n + 1) α u =
        ((J : ℂ) * ∏ i, F (α i) (u i)) *
          (JetKernel.oneStepMaskedContraction g' A (by omega) heven M P).symbol (n + 1) α (T ∘ u) := by
  intro D' T J F g g' M P S' hP hExact' hPN hu' hChild
  have hz' : ‖(z j : ℂ)‖ < 1 := by
    rw [Complex.norm_real, Real.norm_eq_abs]
    exact (hguard j le_rfl).trans_lt (by norm_num)
  have hζ (k : ℕ) (hk : k ≤ j) : 1 + z k ≠ 0 := by
    intro h
    linarith [(abs_le.mp (hguard k hk)).1]
  rw [foldedTaylorMaskedContraction_symbol_eq_routedIntegrals D' E w₀ z hz hj hguard
      A heven d hd K mask S hκ hb hK hExact α u hu,
    referenceMaskedSymbol_eq_signedRoutes D' (fun k => (z k : ℂ)) j hz'
      A heven d hd P mask S' hκ' hb' hP hExact' α (T ∘ u) hu']
  let Ret := (J : ℂ) * ∏ i, F (α i) (u i)
  have hπ (π : Equiv.Perm (Fin (n + 2))) (σ : Equiv.Perm (Fin q)) (w : Fin q → Fin 2) :
      foldedTaylorWickRoutedIntegral D' z j A σ w (α ∘ π) (u ∘ π) d hd K mask =
        Ret * coefficientRgReferenceWickRoutedIntegral D' (fun k => (z k : ℂ)) j
          A σ w (α ∘ π) ((T ∘ u) ∘ π) d hd P mask := by
    have h := foldedTaylorWickRoutedIntegral_transport_of_childSymbols D cut hcut E z hz hj hζ
      A σ w (α ∘ π) (u ∘ π) d hd K mask (fun i => hu.1 (π i)) P hKN hPN hChild
    change _ = ((J : ℂ) * ∏ i, (fun i => F (α i) (u i)) (π i)) * _ at h
    rw [Equiv.prod_comp π (fun i => F (α i) (u i))] at h
    exact h
  let W (π : Equiv.Perm (Fin (n + 2))) (σ : Equiv.Perm (Fin q)) (w : Fin q → Fin 2) :=
    coefficientRgReferenceWickRoutedIntegral D' (fun k => (z k : ℂ)) j
      A σ w (α ∘ π) ((T ∘ u) ∘ π) d hd P mask
  have hf (π : Equiv.Perm (Fin (n + 2))) :
      (Equiv.Perm.sign π : ℂ) *
          (A.wickSign * ∑ σ : Equiv.Perm (Fin q), ∑ w : Fin q → Fin 2,
            foldedTaylorWickRoutedIntegral D' z j A σ w (α ∘ π) (u ∘ π) d hd K mask) =
        Ret * ((Equiv.Perm.sign π : ℂ) * (A.wickSign * ∑ σ, ∑ w, W π σ w)) := by
    simp only [hπ, ← Finset.mul_sum, W]
    ring
  simp only [hf, ← Finset.mul_sum, W, Ret]
  ring

end TiltedIsing.Impl.Reference.GMT17Printed
