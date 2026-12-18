-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.DensityShortLagBirthLaw
public import TiltedIsing.Impl.RG.RouteBReferenceReceivingMarginal
public import TiltedIsing.Impl.RG.RouteBReferenceReceivingSymbol
import all TiltedIsing.Impl.RG.RouteBReferenceReceivingMarginal
import TiltedIsing.Impl.RG.CoefficientRgReferenceFlavorSupport
import Mathlib.Tactic

/-! # The conserving trim of a translated birth column -/

public section

namespace TiltedIsing.Impl.RG.Packet3.Item5PrimitivePrefix

/-- The post-birth local schedule is zero. On the conserving quadratic test
 removes the zero mode of the actual normalized untrimmed marginal. -/
theorem shortLag_translatedBirth_centered_diagonal_of_marginals
    (A : AdaptedInfraredCutoffData) :
    ∃ cap > (0 : ℝ), ∀ κ, 0 < κ → κ ≤ cap →
      ∀ (B : Item5PrimitivePrefix (physicalKernelChart A false)) (k j : ℕ) (hk : k ≤ j)
        (e : Fin 3) (v i : Fin 2) (q : Fin 2 → ℝ × ℝ),
      let D := physicalNativeShellChart A
      let X := B.withTranslatedDiagonalBirth k e v
      let ζ := 1 + (X.history (j+1)).2
      let W := orderedField (X.paired j) (X.sourcePrepared j)
      let U (l : SourceWord) := sourceRGRawNormalize ζ (W l)
      let α := jetQuadraticLabels i
      sourceBilinearMass κ (infraredScale D.shell j) (bilinear (0,e) (W [(0,e)])) < ⊤ →
      (∀ l, momentumNorm (q l) ≤ jetEnlargedSamplingRadius D (j+1)) →
      jetQuasiMomentum α q = 0 →
      ∀ (J K : JetKernel D.shell.p) {ρ σ : ℝ}, 0 < ρ → 0 < σ →
        (Summable fun z : HmsosSampledSourceCoefficient => hmsosSampledSourceDiscWeight κ ρ σ 0 z *
          ‖X.sourcePrepared (j+1) [(0,e)] z.1 z.2.1 z.2.2‖) →
        (Summable fun z : HmsosSampledSourceCoefficient => hmsosSampledSourceDiscWeight κ ρ σ 0 z *
          ‖U [(0,e)] z.1 z.2.1 z.2.2‖) →
        (∀ (m : Fin 2 → JetMultiIndex) (x : Fin 2 → Pt), HasSum (fun t : Pt => X.sourcePrepared (j+1) [(selectedPatchFourierCoord t,e)]
          2 (fun l => (α l,m l)) x) (J.value 2 (fun l => (α l,m l)) x)) →
        (∀ (m : Fin 2 → JetMultiIndex) (x : Fin 2 → Pt), HasSum (fun t : Pt => U [(selectedPatchFourierCoord t,e)] 2 (fun l => (α l,m l)) x)
          (K.value 2 (fun l => (α l,m l)) x)) →
        J.symbol 1 α q = K.symbol 1 α q - K.symbol 1 α 0 := by
  obtain ⟨cap, hCap, hF54⟩ := Item5PrimitivePrefix.routeB_singleton_symbol_of_mass A
  refine ⟨cap, hCap, ?_⟩
  intro κ hκ hκCap B k j hk e v i q D X ζ W U α hMass hq hCons
    J K ρ σ hρ hσ hDiscJ hDiscK hJ hK
  have hCov := B.withTranslatedDiagonalBirth_sourcePrepared_covariant k e v j
  have hCovJ := B.withTranslatedDiagonalBirth_sourcePrepared_covariant k e v (j+1)
  have hCovK : PhysicalT2SourceCovariant D.shell.p U := by
    intro t l n a x
    have h := (hCov.orderedField (X.paired j)) t l n a x
    change W (l.map (physicalT2ShiftEdge t)) n a (fun i => x i + t) =
      W l n a x * renormalizedLatticeCharacter (jetWordMomentum D.shell.p a) t at h
    change ζ⁻¹^(n/2) * W (l.map (physicalT2ShiftEdge t)) n a (fun i => x i + t) =
      (ζ⁻¹^(n/2) * W l n a x) * renormalizedLatticeCharacter (jetWordMomentum D.shell.p a) t
    rw [h, mul_assoc]
  have hNeutral (m : Fin 2 → JetMultiIndex) : jetWordMomentum D.shell.p (fun l => (α l,m l)) = 0 := by
    apply referenceWordMomentum_eq_zero_of_flavorNeutral
    dsimp only [α]
    fin_cases i <;> decide
  have hJS := routeB_zeroTransferKernel_symbol_eq_bilinearSymbol_of_mass _ J e hCovJ α q hCons hNeutral
    (originBilinear_summable_of_discMass _ e hκ.le hρ hσ hDiscJ α) hJ
  have hKS := routeB_zeroTransferKernel_symbol_eq_bilinearSymbol_of_mass U K e hCovK α q hCons hNeutral
    (originBilinear_summable_of_discMass _ e hκ.le hρ hσ hDiscK α) hK
  have hK₀ := X.zeroTransfer_untrimmed_diagonal_symbol j e i K hCov hκ.le hρ hσ hDiscK hK
  have hAlt := shortLag_translatedBirth_ordered_bilinear_alternating A B k e v j (0,e)
  have hTrim := hF54 κ hκ hκCap X j (0,e) i i q hAlt hMass hq
  have hNext : X.source (j+1) (0,e) i i = 0 := by
    simp [X, withTranslatedDiagonalBirth, Nat.ne_of_gt (Nat.lt_succ_of_le hk)]
  change K.symbol 1 α 0 = ζ⁻¹ * X.bilinearRead j (0,e) i i at hK₀
  rw [hJS, hKS, hK₀]
  change _ = sourceBilinearSymbol α
    (bilinear (0,e) (sourceRGRawNormalize ζ (W [(0,e)])) α) q - _
  rw [sourceBilinearSymbol_normalize]
  rw [hNext, zero_sub] at hTrim
  simpa only [α, jetQuadraticLabels, ζ, W, X, sub_eq_add_neg] using hTrim

end TiltedIsing.Impl.RG.Packet3.Item5PrimitivePrefix
