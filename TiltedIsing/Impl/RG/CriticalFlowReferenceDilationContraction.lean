-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CriticalFlowReferenceDilationRows
import TiltedIsing.Impl.RG.CoefficientRgReferenceWickChartScaling
import TiltedIsing.Impl.RG.CoefficientRgReferenceWickRouteCarrier
import all TiltedIsing.Impl.RG.CoefficientRgReferenceWickProjectedScaling
import TiltedIsing.Impl.RG.JetKernelLowSymbolInterior
import Mathlib.Tactic

/-! # Dyadic dilation of the exterior reference contraction -/

public section

open Classical
open scoped BigOperators

namespace TiltedIsing.Impl.RG.Packet3

/-- The same signed dyadic factor holds after summing Wick matchings and
exterior permutations. Each chart retains its own engineering scale in the
finite input and shell-control hypotheses (the proof of Lemma 5.23 [`lem:reference-localization-comparison`]). -/
theorem physicalPacketFour_referenceMaskedContraction_dyadic_of_symbols
    (D₀ : AdaptedInfraredCutoffData) (z : ℕ → ℂ) (j : ℕ) (hz : ‖z j‖ < 1)
    {r q n : ℕ} [Nonempty (Fin r)]
    (A : GaussianOccurrenceFamily (Fin r) (q + q + (n + 2)))
    (heven : ∀ v, Even (A.words v).length)
    (d : Fin r → ℕ) (hd : ∀ v, (A.words v).length = d v + 2) :
    let D := criticalHalfCutoff D₀
    ∀ (K : Fin r → JetKernel D.shell.p) (K₀ : Fin r → JetKernel D₀.shell.p)
    (mask : (v : Fin r) → (Fin (d v + 2) → Fin 4) → Prop)
    {κ ρ s s₀ c₁ cΓ : ℝ}
    (S : JetKernelTreeShellControl (sourceRGShellPairing D (criticalComplexShells D z true j))
      κ s c₁ cΓ)
    (S₀ : JetKernelTreeShellControl (sourceRGShellPairing D₀ (criticalComplexShells D₀ z true j))
      κ s₀ c₁ cΓ)
    (hκ : 0 < κ) (hρ : 0 < ρ)
    (hK : ∀ v, (K v).FiniteAt κ ρ s) (hK₀ : ∀ v, (K₀ v).FiniteAt κ ρ s₀)
    (hExact : ∀ v, (K v).ExactMomentumSupport (jetEnlargedSamplingRadius D j))
    (hExact₀ : ∀ v, (K₀ v).ExactMomentumSupport (jetEnlargedSamplingRadius D₀ j))
    (hflavor : ∀ v, (K v).ReferenceFlavorNeutral)
    (hflavor₀ : ∀ v, (K₀ v).ReferenceFlavorNeutral)
    (α : Fin (n + 2) → Fin 4) (u : Fin (n + 2) → ℝ × ℝ)
    (hα : ∑ i, referenceFlavorCharge (α i) = 0)
    (hret : ∑ i, infraredPhysicalMomenta D₀.shell.p α u i = 0)
    (hu : ∀ i, momentumNorm (D₀.A (u i)) < 2 * infraredScale D₀.shell j),
    let T : (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ) := (1 / 2 : ℝ) • LinearMap.id
    let g := sourceRGShellPairing D (criticalComplexShells D z true j)
    let g₀ := sourceRGShellPairing D₀ (criticalComplexShells D₀ z true j)
    let M (v : Fin r) (a : Fin (A.words v).length → JetLeg) :=
      mask v (fun i => (a (Fin.cast (hd v).symm i)).1)
    (∀ v (b : Fin (d v + 2) → Fin 4) (p : Fin (d v + 2) → ℝ × ℝ),
      (∀ i, momentumNorm (D₀.A (p i)) < 2 * infraredScale D₀.shell j) →
      (∑ i, infraredPhysicalMomenta D₀.shell.p b p i) = 0 →
      (K v).symbol (d v + 1) b (T ∘ p) =
        ((2 : ℂ) ^ (d v / 2) / 2) * (K₀ v).symbol (d v + 1) b p) →
    (JetKernel.oneStepMaskedContraction g A (by omega) heven M K).symbol (n + 1) α (T ∘ u) =
      ((2 : ℂ) ^ (n / 2) / 2) *
        (JetKernel.oneStepMaskedContraction g₀ A (by omega) heven M K₀).symbol (n + 1) α u := by
  intro D K K₀ mask κ ρ s s₀ c₁ cΓ S S₀ hκ hρ hK hK₀ hExact hExact₀ hflavor hflavor₀ α u hα hret hu
    T g g₀ M hsymbol
  have hzero : (∑ i, infraredPhysicalMomenta D.shell.p α (T ∘ u) i) = 0 := by
    rw [jetPhysicalMomentum_sum, referenceWordMomentum_eq_zero_of_flavorNeutral _ _ hα,
      zero_add]
    rw [jetPhysicalMomentum_sum, referenceWordMomentum_eq_zero_of_flavorNeutral _ _ hα,
      zero_add] at hret
    change (∑ i, jetLabelSign (α i) • T (u i)) = 0
    simp only [← T.map_smul]
    change (∑ i, T (jetLabelSign (α i) • u i)) = 0
    rw [← map_sum, show (∑ i, jetLabelSign (α i) • u i) = 0 from hret, map_zero]
  have hu₀ (i : Fin (n + 2)) : momentumNorm (u i) ≤ jetEnlargedSamplingRadius D₀ j :=
    (momentumNorm_lt_jetEnlargedSamplingRadius_of_adaptedNorm_lt D₀ j _ (hu i)).le
  have hu' (i : Fin (n + 2)) :
      momentumNorm ((T ∘ u) i) ≤ jetEnlargedSamplingRadius D j := by
    apply (momentumNorm_lt_jetEnlargedSamplingRadius_of_adaptedNorm_lt D j _ ?_).le
    change momentumNorm (D₀.A ((1 / 2 : ℝ) • u i)) <
      2 * infraredScale (criticalHalfCutoff D₀).shell j
    rw [map_smul, criticalHalfCutoff_scale, infraredScale_succ]
    change momentumNorm ((1 / 2 : ℝ) * (D₀.A (u i)).1, (1 / 2 : ℝ) * (D₀.A (u i)).2) < _
    rw [momentumNorm_scale _ _ (by norm_num)]
    linarith [hu i]
  have hrec (x : ℝ × ℝ) (hx : x = 0) : InfraredReciprocalMomentum x :=
    ⟨0, 0, by rw [hx]; simp only [Int.cast_zero, mul_zero]; exact Prod.ext rfl rfl⟩
  have h := referenceMaskedSymbol_eq_signedRoutes D z j hz A heven d hd K mask S
    hκ hρ hK hExact α (T ∘ u) ⟨hu', hrec _ hzero⟩
  have h₀ := referenceMaskedSymbol_eq_signedRoutes D₀ z j hz A heven d hd K₀ mask S₀
    hκ hρ hK₀ hExact₀ α u ⟨hu₀, hrec _ hret⟩
  have hRoute (π : Equiv.Perm (Fin (n + 2))) (σ : Equiv.Perm (Fin q)) (w : Fin q → Fin 2) :
      coefficientRgReferenceWickRoutedIntegral D z j A σ w (α ∘ π) ((T ∘ u) ∘ π) d hd K mask =
        ((2 : ℂ) ^ (n / 2) / 2) *
          coefficientRgReferenceWickRoutedIntegral D₀ z j A σ w (α ∘ π) (u ∘ π) d hd K₀ mask := by
    have hαπ : ∑ i, referenceFlavorCharge ((α ∘ π) i) = 0 :=
      (Equiv.sum_comp π (referenceFlavorCharge ∘ α)).trans hα
    have hdEven (v : Fin r) : Even (d v) := by
      obtain ⟨a, ha⟩ := heven v
      rw [hd v] at ha
      exact ⟨a - 1, by omega⟩
    have hMomentum : ((T ∘ u) ∘ π) = (fun p : ℝ × ℝ => (1 / 2 : ℝ) • p) ∘ (u ∘ π) := by
      funext i
      simp only [T, Function.comp_apply, LinearMap.smul_apply, LinearMap.id_apply]
    rw [hMomentum]
    simpa only [Function.comp_assoc, Nat.add_sub_cancel] using
      (physicalPacketFour_referenceWickRoutedIntegral_dyadic_of_vertexSymbols D₀ z j
        A σ w (α ∘ π) (u ∘ π) hαπ d hd hdEven K K₀ mask hflavor hflavor₀ (by
          intro hc hsum G a k t ℓ ht v _
          have hword := referenceWickWord_adaptedNorm_lt D₀ z j A σ w (u ∘ π) t d hd
            (fun i => hu (π i)) ht v
          have ht₀ (e : Fin q) : momentumNorm (t e) ≤ jetEnlargedSamplingRadius D₀ j :=
            (momentumNorm_lt_jetEnlargedSamplingRadius_of_adaptedNorm_lt D₀ j _
              (criticalComplexReferenceShell_adaptedNorm_lt D₀ z j (w e) (t e) (ht e))).le
          have hcarrier := A.wickWord_carrier_of_routeMomenta
            (A.owner (Fin.natAdd (q + q) 0)) σ hc D₀.shell.p w (α ∘ π) (u ∘ π) d hd
            hsum (fun i => hu₀ (π i)) k ht₀ v
          exact hsymbol v _ _ hword hcarrier.2))

  dsimp only at h h₀
  change (JetKernel.oneStepMaskedContraction g A (by omega) heven M K).symbol (n + 1) α (T ∘ u) =
    _ * (JetKernel.oneStepMaskedContraction g₀ A (by omega) heven M K₀).symbol (n + 1) α u
  rw [h, h₀]
  simp only [hRoute, ← Finset.mul_sum]
  let c : ℂ := (2 : ℂ) ^ (n / 2) / 2
  change _ = c * _
  conv_rhs => rw [← mul_assoc, mul_comm c, mul_assoc, Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro π _
  ring

end TiltedIsing.Impl.RG.Packet3
