-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.DensityShortLagBirthSampledSymbol
public import TiltedIsing.Impl.RG.DensityShortLagBirthNeutral
import TiltedIsing.Impl.RG.RouteBReferenceReceivingSupport
import all TiltedIsing.Impl.RG.RouteBReferencePrefixNeutral
import TiltedIsing.Impl.RG.CoefficientRgReferenceMomentumTrim
import TiltedIsing.Impl.Reference.W4MarkedExactSupport
import TiltedIsing.Impl.RG.JetKernelClassOperations
import Mathlib.Tactic

public section

open scoped ENNReal

namespace TiltedIsing.Impl.RG.Packet3.Item5PrimitivePrefix

open TiltedIsing.Impl.Reference TiltedIsing.Impl.Reference.Packet7R1

/-- The translated birth's actual prepared receiving marginal retains
exact momentum support, and both marginals preserve flavor neutrality. -/
theorem shortLag_translatedBirth_receivingSupport_of_matchedMarginals
    (A : AdaptedInfraredCutoffData)
    (B : Item5PrimitivePrefix (physicalKernelChart A false))
    (g : ℂ) (k j : ℕ) (e : Fin 3) (v : Fin 2) :
    let D := physicalNativeShellChart A
    let X := B.withTranslatedDiagonalBirth k e v
    let z := nativeStepRatio D g
    let pair := sourceRGShellPairing D (criticalComplexShells D z true j)
    let σ := infraredScale D.shell j
    let ζ := 1 + (X.history (j+1)).2
    (∀ l, B.paired l = sourceRGShellPairing D (criticalComplexShells D z true l)) →
    (∀ l n (a : Fin n → JetLeg) x,
      (∑ m, referenceFlavorCharge (a m).1) ≠ 0 → B.sourcePrepared l [] n a x = 0) →
    ‖z j‖ < 1 → σ ≤ 1 →
    ∀ {κ ρ c₁ cΓ : ℝ}, JetKernelTreeShellControl pair κ σ c₁ cΓ →
      0 < κ → 0 < ρ → Real.sqrt (1/2 : ℝ) + 4 * (Real.sqrt cΓ / ρ) ≤ 1 →
      ∀ (O J K Jnext : JetKernel D.shell.p),
        X.sourcePrepared j [] = O.value → O.FiniteAt κ ρ σ → J.FiniteAt κ ρ σ →
        c₁ / cΓ * (O.normAt κ ρ σ).toReal ≤ 1/2 →
        O.ExactMomentumSupport (jetEnlargedSamplingRadius D j) →
        J.ExactMomentumSupport (jetEnlargedSamplingRadius D j) →
        (Summable fun a : HmsosSampledSourceCoefficient =>
          hmsosSampledSourceDiscWeight κ ρ σ 0 a * ‖X.sourcePrepared j [(0,e)] a.1 a.2.1 a.2.2‖) →
        (∀ n a x, HasSum (fun t : Pt => X.sourcePrepared j [(selectedPatchFourierCoord t,e)] n a x)
          ((J.smul (-1)).value n a x)) →
        (∀ n a x, HasSum (fun t : Pt => X.sourcePrepared (j+1) [(selectedPatchFourierCoord t,e)] n a x)
          (Jnext.value n a x)) →
        (∀ n a x, HasSum (fun t : Pt => sourceRGRawNormalize ζ
          (orderedField (X.paired j) (X.sourcePrepared j) [(selectedPatchFourierCoord t,e)]) n a x)
          (K.value n a x)) →
        let N := J.add (JetKernel.tsum (markedTerm
          (sourceRGIntegration D (criticalComplexShells D z true)) j O J))
        Jnext.ReferenceFlavorNeutral ∧ K.ReferenceFlavorNeutral ∧
          Jnext.ExactMomentumSupport (jetEnlargedSamplingRadius D (j+1)) ∧
          ∀ l (a : Fin (2*l+2) → Fin 4) (q : Fin (2*l+2) → ℝ × ℝ),
            K.symbol (2*l+1) a q = ((N.smul (-1)).normalize ζ).symbol (2*l+1) a q := by
  intro D X z pair σ ζ hPair hOrd hz hσ κ ρ c₁ cΓ G hκ hρ hReserve
    O J K Jnext hO hOF hJF hSmall hOS hJS hDisc hJM hNext hRaw N
  have hCharge l a b (hab : (B.paired l).value a b ≠ 0) :
      referenceFlavorCharge a.1.1 + referenceFlavorCharge b.1.1 = 0 := by
    rw [hPair l] at hab
    exact sourceRGShellPairing_referenceFlavorCharge D _ _ _ hab
  have hPrep := B.shortLag_translatedBirth_prepared_neutral_of_ordinary k e v hOrd hCharge
  have hNextNeutral : Jnext.ReferenceFlavorNeutral := by
    intro n a x ha
    exact (hNext n a x).unique (hasSum_zero.congr_fun fun t =>
      hPrep (j+1) _ n a x ha)
  have hRawNeutral : K.ReferenceFlavorNeutral := by
    intro n a x ha
    refine (hRaw n a x).unique (hasSum_zero.congr_fun fun t => ?_)
    change ζ⁻¹ ^ (n / 2) * orderedField (B.paired j) (X.sourcePrepared j)
      [(selectedPatchFourierCoord t,e)] n a x = 0
    exact mul_eq_zero.mpr (Or.inr (orderedField_flavorVanishing _ (hCharge j) _
      (hPrep j) _ n a x ha))
  have hG : JetKernelTreeShellControl (X.paired j) κ σ c₁ cΓ := (hPair j).symm ▸ G
  have hSymbol l a q :
      K.symbol (2*l+1) a q = ((N.smul (-1)).normalize ζ).symbol (2*l+1) a q :=
    X.shortLag_untrimmedSymbol_eq_signedCanonical_of_marginals j e hG hκ hσ hρ hReserve
      J O K hJF hO hOF hSmall (B.withTranslatedDiagonalBirth_sourcePrepared_covariant k e v j)
      hDisc (hCharge j) (hPrep j) hJM hRaw
      (fun l => sourceRGShellPairing D (criticalComplexShells D z true l)) (hPair j) l a q
  have hReserve' : (2 * ‖(1 : ℂ)‖) ^ (-(1/2 : ℝ)) + 4 * (Real.sqrt cΓ / ρ) ≤ 1 := by
    have hEq : (2 * ‖(1 : ℂ)‖) ^ (-(1/2 : ℝ)) = Real.sqrt (1/2 : ℝ) := by
      rw [norm_one, mul_one, Real.sqrt_eq_rpow, Real.rpow_neg (by norm_num),
        one_div, Real.inv_rpow (by norm_num : 0 ≤ (2 : ℝ))]
    rwa [hEq]
  have hStep : N.ExactMomentumSupport (jetEnlargedSamplingRadius D j) :=
    markedStep_exactMomentumSupport_of_shellControl D z j hz hκ hρ G hReserve' O J
      ENNReal.toReal_nonneg ENNReal.toReal_nonneg (hSmall.trans (by norm_num))
      (ENNReal.ofReal_toReal hOF.ne).ge (ENNReal.ofReal_toReal hJF.ne).ge hOS hJS
  have hRadius : jetEnlargedSamplingRadius D (j+1) ≤ jetEnlargedSamplingRadius D j := by
    unfold jetEnlargedSamplingRadius
    rw [infraredScale_succ]
    have hp : 0 ≤ infraredScale D.shell j := div_nonneg D.shell.dStar.property.le (by positivity)
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (half_le_self hp) (by norm_num))
      (zero_le_one.trans (le_max_left ..))
  have hπ : jetEnlargedSamplingRadius D (j+1) < Real.pi := by
    linarith [(jetEnlargedSamplingRadius_valid_of_adaptedCutoff D (j+1)).2, Real.pi_pos]
  refine ⟨hNextNeutral, hRawNeutral, ?_, hSymbol⟩
  apply X.zeroTransfer_succ_exactMomentumSupport_of_canonical j e Jnext K (N.smul (-1))
    hπ hNextNeutral ((hStep.mono hRadius).smul _) hNext hRaw
  intro l a q
  change K.symbol (2*l+1) a q = ζ⁻¹ ^ (l+1) * (N.smul (-1)).symbol (2*l+1) a q
  simpa only [JetKernel.symbol_normalize, show (2*l+1+1)/2 = l+1 by omega] using
    hSymbol l a q

end TiltedIsing.Impl.RG.Packet3.Item5PrimitivePrefix
