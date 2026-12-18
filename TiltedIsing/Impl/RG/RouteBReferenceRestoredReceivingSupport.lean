-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBReferenceReceivingMarginals
public import TiltedIsing.Impl.RG.RouteBReferenceReceivingSupport
import TiltedIsing.Impl.RG.RouteBReferenceRestoredReceivingBilinear
import TiltedIsing.Impl.RG.RouteBReferenceRestoredTranslation
import TiltedIsing.Impl.RG.RouteBReferenceOrientedPairing
import TiltedIsing.Impl.RG.RouteBReferenceRestoredSingleton
import TiltedIsing.Impl.Reference.W4MarkedExactSupport
import TiltedIsing.Impl.RG.CoefficientRgReferenceMomentumTrim
import TiltedIsing.Impl.RG.JetKernelPairingEquivalence

/-! # Exact momentum support under sampled singleton reception -/

public section

open scoped BigOperators ENNReal

namespace TiltedIsing.Impl.RG.Packet3

open TiltedIsing.Impl.Reference TiltedIsing.Impl.Reference.Packet7R1 TiltedIsing.Impl.Transfer
open Weak51.FiniteWindow.TwoRun

private theorem receivingRadius_le (D : AdaptedInfraredCutoffData) (j : ℕ) :
    jetEnlargedSamplingRadius D (j+1) ≤ jetEnlargedSamplingRadius D j := by
  unfold jetEnlargedSamplingRadius
  rw [infraredScale_succ]
  have hs : 0 ≤ infraredScale D.shell j := div_nonneg D.shell.dStar.property.le (by positivity)
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (half_le_self hs) (by norm_num))
    (zero_le_one.trans (le_max_left ..))

/-- The actual receiving marginal preserves neutrality and exact
conservation on the next plateau. -/
theorem routeBRestoredInitialOrdinaryQuartic_receivingSupport_and_symbol_of_discMass
    (A : AdaptedInfraredCutoffData) (b g : ℝ) (c : Fin 3 → Fin 2 → ℂ)
    (F : RouteBReferenceOrders) (hfin) (j : ℕ) (e : Fin 3) :
    let D := physicalNativeShellChart A
    let X := (routeBRestoreInitialOrdinaryQuartic A g
      (routeBOrientedTaylorRun A b g c F hfin)).toPrimitive
    let s := infraredScale D.shell j
    let z := nativeStepRatio D g
    let pair := sourceRGShellPairing D (criticalComplexShells D z true j)
    (∀ f m hf χ (α : Fin f → Bool × Bool) ω,
      (∑ l, if (α l).1 = ω then (if (α l).2 then (1 : ℤ) else -1) else 0) ≠ 0 →
      ∀ r, F f m hf χ α r = 0) →
    (∀ k, 1 + routeBReferenceIncoming D g k ≠ 0) →
    ‖z j‖ < 1 → s ≤ 1 →
    ∀ {κ ρ c₁ cΓ : ℝ}, JetKernelTreeShellControl pair κ s c₁ cΓ →
    0 < κ → 0 < ρ → Real.sqrt (1/2 : ℝ) + 4 * (Real.sqrt cΓ / ρ) ≤ 1 →
    ∀ (B J K Jnext : JetKernel D.shell.p), X.sourcePrepared j [] = B.value →
    B.FiniteAt κ ρ s → J.FiniteAt κ ρ s → (c₁ / cΓ) * (B.normAt κ ρ s).toReal ≤ 1/2 →
    B.ExactMomentumSupport (jetEnlargedSamplingRadius D j) →
    J.ExactMomentumSupport (jetEnlargedSamplingRadius D j) →
    (Summable fun z : HmsosSampledSourceCoefficient =>
      hmsosSampledSourceDiscWeight κ ρ s 0 z * ‖X.sourcePrepared j [(0,e)] z.1 z.2.1 z.2.2‖) →
    (∀ n α x, HasSum (fun t : Pt => X.sourcePrepared j [(selectedPatchFourierCoord t,e)]
      n α x) (J.value n α x)) →
    (∀ n α x, HasSum (fun t : Pt => X.sourcePrepared (j+1) [(selectedPatchFourierCoord t,e)]
      n α x) (Jnext.value n α x)) →
    (∀ n α x, HasSum (fun t : Pt => sourceRGRawNormalize (1 + (X.history (j+1)).2)
      (orderedField (X.paired j) (X.sourcePrepared j) [(selectedPatchFourierCoord t,e)]) n α x)
      (K.value n α x)) →
    let L := J.add (JetKernel.tsum (markedTerm (sourceRGIntegration D (criticalComplexShells D z true)) j B J))
    Jnext.ReferenceFlavorNeutral ∧ Jnext.ExactMomentumSupport (jetEnlargedSamplingRadius D (j+1)) ∧
      ∀ n α q, K.symbol n α q = (L.normalize (1 + (X.history (j+1)).2)).symbol n α q := by
  intro D X s z pair hF hRatio hz hs κ ρ c₁ cΓ G hκ hρ hR B J K Jnext hOrd hB hJ hSmall
    hBExact hJExact hDisc hJRead hNext hRaw L
  have hPair (k : ℕ) : X.paired k =
      sourceRGShellPairing D (criticalComplexShells D z true k) :=
    (routeBOrientedTaylorRun_paired_eq_nativeShell A b g c F hfin k (hRatio k)).1
  have hG : JetKernelTreeShellControl (X.paired j) κ s c₁ cΓ := (hPair j).symm ▸ G
  have hCharge (l m) (h : (X.paired j).value l m ≠ 0) :
      referenceFlavorCharge l.1.1 + referenceFlavorCharge m.1.1 = 0 := by
    rw [hPair] at h
    exact sourceRGShellPairing_referenceFlavorCharge D _ _ _ h
  have hCov := routeBRestoredInitialOrdinaryQuartic_prepared_covariant_of_orderSupport
    A b g c F hfin hF hRatio
  have hNeutral := routeBRestoredInitialOrdinaryQuartic_prepared_neutral_of_orderSupport A b g c F hfin hF hRatio
  have hNextNeutral := routeBRestoredInitialOrdinaryQuartic_zeroTransfer_neutral_of_marginal
    A b g c F hfin hF hRatio (j+1) e Jnext hNext
  have hπ : jetEnlargedSamplingRadius D (j+1) < Real.pi := by
    linarith [(jetEnlargedSamplingRadius_valid_of_adaptedCutoff D (j+1)).2, Real.pi_pos]
  have heq : (2 * ‖(1 : ℂ)‖) ^ (-(1/2 : ℝ)) = Real.sqrt (1/2 : ℝ) := by
    rw [norm_one, mul_one, Real.sqrt_eq_rpow, Real.rpow_neg (by norm_num : 0 ≤ (2 : ℝ)),
      one_div, Real.inv_rpow (by norm_num : 0 ≤ (2 : ℝ))]
  have hR' : (2 * ‖(1 : ℂ)‖) ^ (-(1/2 : ℝ)) + 4 * (Real.sqrt cΓ / ρ) ≤ 1 := by
    rwa [heq]
  have hL : L.ExactMomentumSupport (jetEnlargedSamplingRadius D (j+1)) :=
    (markedStep_exactMomentumSupport_of_shellControl D z j hz hκ hρ G hR' B J
      ENNReal.toReal_nonneg ENNReal.toReal_nonneg (hSmall.trans (by norm_num))
      (ENNReal.ofReal_toReal hB.ne).ge (ENNReal.ofReal_toReal hJ.ne).ge hBExact hJExact).mono
      (receivingRadius_le D j)
  have hIntegration : jetKernelCanonicalIntegration X.paired = sourceRGIntegration D (criticalComplexShells D z true) :=
    congrArg jetKernelCanonicalIntegration (funext hPair)
  have hSymbol (k : ℕ) (α : Fin (2*k+2) → Fin 4) (q : Fin (2*k+2) → ℝ × ℝ) :
      K.symbol (2*k+1) α q = (1 + (X.history (j+1)).2)⁻¹ ^ (k+1) * L.symbol (2*k+1) α q := by
    have h := X.zeroTransfer_untrimmed_symbol_eq_canonical_of_discMass j e hG hκ hs hρ hR
      J B K hJ hOrd hB hSmall (hCov j) hDisc hCharge (hNeutral j) hJRead hRaw k α q
    rw [hIntegration] at h
    exact h
  refine ⟨hNextNeutral, X.zeroTransfer_succ_exactMomentumSupport_of_canonical j e Jnext K L hπ
    hNextNeutral hL hNext hRaw hSymbol, ?_⟩
  intro n α q
  by_cases he : Even (n+1)
  · obtain ⟨r, hr⟩ := he
    have hn : n = 2*(r-1)+1 := by omega
    subst n
    rw [JetKernel.symbol_normalize, show (2*(r-1)+1+1)/2 = (r-1)+1 by omega]
    exact hSymbol (r-1) α q
  · rw [K.symbol_eq_zero_of_not_supported n α q (fun h => he h.2.1),
      JetKernel.symbol_eq_zero_of_not_supported _ n α q (fun h => he h.2.1)]

end TiltedIsing.Impl.RG.Packet3
