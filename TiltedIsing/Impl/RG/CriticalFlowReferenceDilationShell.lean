-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CriticalFlowReferenceDilationContraction
import all TiltedIsing.Impl.RG.CoefficientRgReferenceCanonicalScaling
import TiltedIsing.Impl.RG.CoefficientRgReferenceShellSupport
import TiltedIsing.Impl.RG.ReferenceConstantHistoryS2MovingRestart
import Mathlib.Tactic

/-! # Dyadic scaling of the signed reference shell sums -/

public section

open Classical
open scoped BigOperators ENNReal

namespace TiltedIsing.Impl.RG.Packet3

/-- The symbols at scale `s/2` and momentum `q/2` scale by
`2^(n/2)/2` in degree `n+2`, with natural-number division.
The two- and four-leg factors are `1/2` and `1`. -/
@[expose] def ReferenceDyadicSymbolScalingAt (D : AdaptedInfraredCutoffData) (j : ℕ)
    (U : JetKernel (criticalHalfCutoff D).shell.p) (U₀ : JetKernel D.shell.p) : Prop :=
  let T : (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ) := (1 / 2 : ℝ) • LinearMap.id
  ∀ n (α : Fin (n + 2) → Fin 4) (u : Fin (n + 2) → ℝ × ℝ),
    (∀ i, momentumNorm (D.A (u i)) < 2 * infraredScale D.shell j) →
    (∑ i, infraredPhysicalMomenta D.shell.p α u i) = 0 →
    U.symbol (n + 1) α (T ∘ u) = ((2 : ℂ) ^ (n / 2) / 2) * U₀.symbol (n + 1) α u

private theorem referenceColorContraction_dyadic
    (D₀ : AdaptedInfraredCutoffData) (z : ℕ → ℂ) (j : ℕ) (hz : ‖z j‖ < 1)
    {r : ℕ} (d : JetKernelOneStepColorDatum r) :
    let D := criticalHalfCutoff D₀
    ∀ (K : Fin r → JetKernel D.shell.p) (K₀ : Fin r → JetKernel D₀.shell.p)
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
    (hscale : ∀ v, ReferenceDyadicSymbolScalingAt D₀ j (K v) (K₀ v)),
    ReferenceDyadicSymbolScalingAt D₀ j
      (JetKernel.oneStepColorContraction
        (sourceRGShellPairing D (criticalComplexShells D z true j)) r d K)
      (JetKernel.oneStepColorContraction
        (sourceRGShellPairing D₀ (criticalComplexShells D₀ z true j)) r d K₀) := by
  intro D K K₀ κ ρ s s₀ c₁ cΓ S S₀ hκ hρ hK hK₀ hExact hExact₀ hflavor hflavor₀ hscale
  intro n α u hu hret
  let : Nonempty (Fin r) := ⟨⟨0, d.arity_pos⟩⟩
  let g := sourceRGShellPairing D (criticalComplexShells D z true j)
  let g₀ := sourceRGShellPairing D₀ (criticalComplexShells D₀ z true j)
  let T : (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ) := (1 / 2 : ℝ) • LinearMap.id
  by_cases hα : ∑ i, referenceFlavorCharge (α i) = 0
  · by_cases hdegree : d.external = n + 2
    · let mask (v : Fin r) (b : Fin (d.degree v + 2) → Fin 4) : Prop :=
        ∀ i, (b i).val % 2 = 0 ↔ d.color v i = true
      have hmask :
          (fun (v : Fin r) (c : Fin (d.family.words v).length → JetLeg) =>
            mask v (fun i => (c (Fin.cast (d.length v).symm i)).1)) = d.mask := by
        funext v c
        apply propext
        exact (finCongr (d.length v).symm).forall_congr_left
      have hstep {e : ℕ} (A : GaussianOccurrenceFamily (Fin r) (d.pairs + d.pairs + e))
          (he : 2 ≤ e) (ht : ∀ v, (A.words v).length = d.degree v + 2)
          (heq : e = n + 2) :
          let M (v : Fin r) (c : Fin (A.words v).length → JetLeg) :=
            mask v (fun i => (c (Fin.cast (ht v).symm i)).1)
          (JetKernel.oneStepMaskedContraction g A he (fun v => (ht v).symm ▸ d.even v) M K).symbol
              (n + 1) α (T ∘ u) =
            ((2 : ℂ) ^ (n / 2) / 2) *
            (JetKernel.oneStepMaskedContraction g₀ A he (fun v => (ht v).symm ▸ d.even v) M K₀).symbol
              (n + 1) α u := by
        subst e
        exact physicalPacketFour_referenceMaskedContraction_dyadic_of_symbols D₀
          z j hz A (fun v => (ht v).symm ▸ d.even v) d.degree ht K K₀ mask
          S S₀ hκ hρ hK hK₀ hExact hExact₀ hflavor hflavor₀ α u hα hret hu
          (fun v => hscale v (d.degree v))
      unfold JetKernel.oneStepColorContraction
      rw [← hmask]
      exact hstep d.family d.nonconstant d.length hdegree
    · have hdegree' : n + 1 + 1 ≠ d.external := by omega
      unfold JetKernelOneStepColorDatum.external at hdegree'
      simp only [JetKernel.symbol, JetKernel.oneStepColorContraction, JetKernel.oneStepMaskedContraction,
        JetKernel.oneStepSector, dite_eq_right hdegree', zero_mul, tsum_zero, Finset.sum_const_zero,
        mul_zero]
  · rw [(JetKernel.oneStepColorContraction_referenceFlavorNeutral D _ d K hflavor).symbol_eq_zero _ _ hα,
      (JetKernel.oneStepColorContraction_referenceFlavorNeutral D₀ _ d K₀ hflavor₀).symbol_eq_zero _ _ hα,
      mul_zero]

/-- At two dyadically related cutoffs the canonical reference step
preserves the signed symbol scaling. The carry, unary sum and
factorial-weighted branching sum are taken in their original order.
Each chart supplies its own engineering scale for the absolute bounds. -/
theorem physicalPacketFour_referenceGaussianStep_dyadic_of_shellControl
    (D₀ : AdaptedInfraredCutoffData) (z : ℕ → ℂ) (j : ℕ) (hz : ‖z j‖ < 1) :
    let D := criticalHalfCutoff D₀
    let g := criticalComplexShells D z true
    let g₀ := criticalComplexShells D₀ z true
    ∀ {κ ρ s s₀ c₁ cΓ x : ℝ}, 0 < κ → 0 < ρ →
    (S : JetKernelTreeShellControl (sourceRGShellPairing D (g j)) κ s c₁ cΓ) →
    (S₀ : JetKernelTreeShellControl (sourceRGShellPairing D₀ (g₀ j)) κ s₀ c₁ cΓ) →
    (2 * ‖(1 : ℂ)‖) ^ (-(1 / 2 : ℝ)) + 4 * (Real.sqrt cΓ / ρ) ≤ 1 →
    ∀ (V : JetKernel D.shell.p) (V₀ : JetKernel D₀.shell.p), 0 ≤ x → c₁ / cΓ * x ≤ 1 →
    V.normAt κ ρ s ≤ ENNReal.ofReal x → V₀.normAt κ ρ s₀ ≤ ENNReal.ofReal x →
    V.ExactMomentumSupport (jetEnlargedSamplingRadius D j) →
    V₀.ExactMomentumSupport (jetEnlargedSamplingRadius D₀ j) →
    V.ReferenceFlavorNeutral → V₀.ReferenceFlavorNeutral →
    ReferenceDyadicSymbolScalingAt D₀ j V V₀ →
    ReferenceDyadicSymbolScalingAt D₀ j
      (sourceRGGaussianStep D g j V) (sourceRGGaussianStep D₀ g₀ j V₀) := by
  intro D g g₀ κ ρ s s₀ c₁ cΓ x hκ hρ S S₀ hreserve V V₀ hx hsmall hV hV₀
    hExact hExact₀ hflavor hflavor₀ hscale
  obtain ⟨hF,hA,hB⟩ := referenceGaussianStep_seriesNormBounds D z j hκ.le hρ S hreserve
    V hx hsmall hV
  obtain ⟨hF₀,hA₀,hB₀⟩ := referenceGaussianStep_seriesNormBounds D₀ z j hκ.le hρ S₀ hreserve
    V₀ hx hsmall hV₀
  have hDatum {r : ℕ} (d : JetKernelOneStepColorDatum r) :
      ReferenceDyadicSymbolScalingAt D₀ j
        (JetKernel.oneStepColorContraction (sourceRGShellPairing D (g j)) r d (fun _ => V))
        (JetKernel.oneStepColorContraction (sourceRGShellPairing D₀ (g₀ j)) r d (fun _ => V₀)) :=
    referenceColorContraction_dyadic D₀ z j hz d _ _ S S₀ hκ hρ
      (fun _ => hV.trans_lt ENNReal.ofReal_lt_top) (fun _ => hV₀.trans_lt ENNReal.ofReal_lt_top)
      (fun _ => hExact) (fun _ => hExact₀) (fun _ => hflavor) (fun _ => hflavor₀) (fun _ => hscale)
  intro n α u hu hret
  exact jetCanonicalIntegration_symbol_transport_of_data
    (fun k => sourceRGShellPairing D (g k)) (fun k => sourceRGShellPairing D₀ (g₀ k)) j V V₀ n α
    _ u _ (hscale n α u hu hret)
    (fun a => hDatum a.datum n α u hu hret)
    (fun _ a => hDatum a n α u hu hret)
    hκ.le hκ.le hρ hρ (half_pos S.scale_pos) (half_pos S₀.scale_pos)
    hF hF₀ hA hA₀ hB hB₀

end TiltedIsing.Impl.RG.Packet3
