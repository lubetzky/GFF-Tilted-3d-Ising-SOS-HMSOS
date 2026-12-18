-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.DensityShortLagBirthMarginalPair
public import TiltedIsing.Impl.RG.DensityShortLagBirthReceivingSupport
public import TiltedIsing.Impl.RG.DensityShortLagBirthSeedSupport
public import TiltedIsing.Impl.RG.DensityShortLagBirthReceivingStep
public import TiltedIsing.Impl.RG.DensityShortLagBirthTrimSmallerRate
import TiltedIsing.Impl.RG.DensityShortLagBirthNeutral
import all TiltedIsing.Impl.RG.DensityShortLagTranslatedUnit
import Mathlib.Tactic

public section

open scoped ENNReal

namespace TiltedIsing.Impl.RG.Packet3.Item5PrimitivePrefix

open TiltedIsing.Impl.Reference TiltedIsing.Impl.Reference.Packet7R1

/-- At one positive birth shell, the actual two sampled marginals satisfy
the signed canonical untrimmed formula and the centered receiving formula. -/
theorem shortLag_translatedBirth_sampledStep_of_preparedBounds
    : ∃ cap > (0 : ℝ), ∀ (A : AdaptedInfraredCutoffData) (B : Item5PrimitivePrefix (physicalKernelChart A false)) (g : ℂ),
      let D := physicalNativeShellChart A
      let z := nativeStepRatio D g
      (B.history 0).2 = 0 →
      (∀ j, B.paired j = sourceRGShellPairing D (criticalComplexShells D z true j)) →
      ∀ {κ ρ c₁ cΓ : ℝ}, 0 < κ → κ ≤ cap → 0 < ρ → 50 * Real.sqrt cΓ ≤ ρ →
      ∀ (O : ℕ → JetKernel D.shell.p),
        (∀ j, let σ := infraredScale D.shell j
          Nonempty (JetKernelTreeShellControl (B.paired j) κ σ c₁ cΓ) ∧
          B.sourcePrepared j [] = (O j).value ∧ (B.history (j+1)).2 = B.outgoing j ∧
          ‖(1 + B.outgoing j)⁻¹‖ ≤ 17/16 ∧ (O j).FiniteAt κ ρ σ ∧
          (c₁ / cΓ) * ((O j).normAt κ ρ σ).toReal ≤ 1/2) →
        (∀ j, (O j).ReferenceFlavorNeutral ∧ (O j).ExactMomentumSupport (jetEnlargedSamplingRadius D j)) →
        ∀ (e : Fin 3) (i : Fin 2) {k j : ℕ}, 0 < k → k ≤ j →
          ‖z j‖ < 1 → infraredScale D.shell j ≤ 1 →
          let X := B.withTranslatedDiagonalBirth k e i
          let ζ := 1 + (X.history (j+1)).2
          let U := fun l => sourceRGRawNormalize ζ (orderedField (X.paired j) (X.sourcePrepared j) l)
          ∀ J : JetKernel D.shell.p, J.FiniteAt κ ρ (infraredScale D.shell j) →
            J.ExactMomentumSupport (jetEnlargedSamplingRadius D j) →
            (∀ f a x, HasSum (fun t : Pt => X.sourcePrepared j [(selectedPatchFourierCoord t,e)] f a x)
              ((J.smul (-1)).value f a x)) →
            let N := J.add (JetKernel.tsum (markedTerm
              (sourceRGIntegration D (criticalComplexShells D z true)) j (O j) J))
            ∃ Jnext K : JetKernel D.shell.p,
              (Jnext.smul (-1)).FiniteAt κ ρ (infraredScale D.shell (j+1)) ∧
              (Jnext.smul (-1)).ExactMomentumSupport (jetEnlargedSamplingRadius D (j+1)) ∧
              Jnext.ReferenceFlavorNeutral ∧ K.ReferenceFlavorNeutral ∧
              (Summable fun a : HmsosSampledSourceCoefficient =>
                hmsosSampledSourceDiscWeight κ ρ (infraredScale D.shell (j+1)) 0 a *
                  ‖U [(0,e)] a.1 a.2.1 a.2.2‖) ∧
              (∀ f a x, HasSum (fun t : Pt => X.sourcePrepared (j+1) [(selectedPatchFourierCoord t,e)] f a x)
                (Jnext.value f a x)) ∧
              (∀ f a x, HasSum (fun t : Pt => U [(selectedPatchFourierCoord t,e)] f a x) (K.value f a x)) ∧
              (∀ l (a : Fin (2*l+2) → Fin 4) (q : Fin (2*l+2) → ℝ × ℝ),
                K.symbol (2*l+1) a q = ((N.smul (-1)).normalize ζ).symbol (2*l+1) a q) ∧
              ∀ (v : Fin 2) (q : Fin 2 → ℝ × ℝ),
                (∀ l, momentumNorm (q l) ≤ jetEnlargedSamplingRadius D (j+1)) →
                jetQuasiMomentum (jetQuadraticLabels v) q = 0 →
                Jnext.symbol 1 (jetQuadraticLabels v) q =
                  K.symbol 1 (jetQuadraticLabels v) q - K.symbol 1 (jetQuadraticLabels v) 0 := by
  obtain ⟨capM, hCapM, hMarg⟩ := shortLag_translatedBirth_marginalPair_of_preparedBounds
  obtain ⟨capD, hCapD, hDisc⟩ := unitDiscMass_of_preparedBounds
  refine ⟨min capM capD, lt_min hCapM hCapD, ?_⟩
  intro A B g D z hz hPair κ ρ c₁ cΓ hκ hCap hρ hGram O hBounds hON e i k j hk hj
    hzj hσ X ζ U J hJF hJS hJM N
  obtain ⟨hMass, hNextDisc, hRawDisc, Jnext, K, hNextF, _, hNext, hRaw⟩ :=
    hMarg A B hz hκ (hCap.trans (min_le_left ..)) hρ hGram O hBounds e i hk hj
  have hIncoming := (hDisc A B hz hκ (hCap.trans (min_le_right ..))
    hρ hGram O hBounds (0,e) (item5SourceAt_anchor 0 e) i i hj).2
  have hDiscX : Summable fun a : HmsosSampledSourceCoefficient =>
      hmsosSampledSourceDiscWeight κ ρ (infraredScale D.shell j) 0 a *
        ‖X.sourcePrepared j [(0,e)] a.1 a.2.1 a.2.2‖ := by
    simpa only [X, withTranslatedDiagonalBirth_sourcePrepared_singleton B hk (0,e) i j] using hIncoming
  have hOrd l n (a : Fin n → JetLeg) x (ha : (∑ m, referenceFlavorCharge (a m).1) ≠ 0) :
      B.sourcePrepared l [] n a x = 0 := by
    rw [(hBounds l).2.1]
    exact (hON l).1 n a x ha
  obtain ⟨⟨G⟩, hO, _, _, hOF, hSmall⟩ := hBounds j
  have hG : JetKernelTreeShellControl
      (sourceRGShellPairing D (criticalComplexShells D z true j)) κ (infraredScale D.shell j) c₁ cΓ :=
    (hPair j) ▸ G
  have hOX : X.sourcePrepared j [] = (O j).value := by
    rw [← hO]
    simp only [sourcePrepared, KernelChart.sourceInput, state, X, translatedBirth_ordinaryPrefix]
    rfl
  have hGram' : Real.sqrt cΓ / ρ ≤ 1/50 := (div_le_iff₀ hρ).2 (by linarith)
  have hSqrt : Real.sqrt (1/2 : ℝ) ≤ 3/4 :=
    Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
  have hReserve : Real.sqrt (1/2 : ℝ) + 4 * (Real.sqrt cΓ / ρ) ≤ 1 := by linarith
  obtain ⟨hNextN, hKN, hNextS, hSymbol⟩ :=
    shortLag_translatedBirth_receivingSupport_of_matchedMarginals A B g k j e i hPair hOrd
      hzj hσ hG hκ hρ hReserve (O j) J K Jnext hOX hOF hJF hSmall (hON j).2 hJS
      hDiscX hJM hNext hRaw
  refine ⟨Jnext, K, hNextF.smul _, hNextS.smul _, hNextN, hKN, hRawDisc, hNext, hRaw, hSymbol, ?_⟩
  intro v q hq hCons
  exact shortLag_translatedBirth_centered_diagonal_of_marginals_at_any_rate A κ hκ
    B k j hj e i v q hMass hq hCons Jnext K hρ
    (div_pos D.shell.dStar.property (by positivity)) hNextDisc hRawDisc
    (fun m x => hNext 2 (fun l => (jetQuadraticLabels v l,m l)) x)
    (fun m x => hRaw 2 (fun l => (jetQuadraticLabels v l,m l)) x)

end TiltedIsing.Impl.RG.Packet3.Item5PrimitivePrefix
