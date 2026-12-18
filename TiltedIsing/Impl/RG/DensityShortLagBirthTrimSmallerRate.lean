-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.DensityShortLagBirthTrim
import TiltedIsing.Impl.RG.CoefficientRgPhysicalSourceAnchoredSpatial
import TiltedIsing.Impl.Transfer.HmsosSampledOneSourceInitialEnvelope
import Mathlib.Tactic

public section

open scoped ENNReal

namespace TiltedIsing.Impl.RG.Packet3.Item5PrimitivePrefix

private theorem shortLag_bilinearMass_le_of_rate_le {κ κ' s : ℝ}
    (hκ : κ' ≤ κ) (hs : 0 < s) (H : SourceBilinearKernel) :
    sourceBilinearMass κ' s H ≤ sourceBilinearMass κ s H := by
  unfold sourceBilinearMass
  refine ENNReal.tsum_le_tsum fun x => mul_le_mul' (ENNReal.ofReal_le_ofReal ?_) le_rfl
  refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg hs.le _)
  unfold jetPositionWeight
  exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hκ (Real.sqrt_nonneg _))

private theorem shortLag_discMass_of_rate_le {κ κ' ρ s : ℝ}
    (hκ : κ' ≤ κ) (hρ : 0 < ρ) (hs : 0 < s) (U : Raw)
    (h : Summable fun z : HmsosSampledSourceCoefficient =>
      hmsosSampledSourceDiscWeight κ ρ s 0 z * ‖U z.1 z.2.1 z.2.2‖) :
    Summable fun z : HmsosSampledSourceCoefficient =>
      hmsosSampledSourceDiscWeight κ' ρ s 0 z * ‖U z.1 z.2.1 z.2.2‖ := by
  refine Summable.of_nonneg_of_le (fun z => ?_) (fun z => ?_) h
  · unfold hmsosSampledSourceDiscWeight sourceAnchoredAreaWeight jetPositionWeight
    positivity
  · apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    unfold hmsosSampledSourceDiscWeight sourceAnchoredAreaWeight
    gcongr
    unfold jetPositionWeight
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hκ (Real.sqrt_nonneg _))

/-- Centering can use a smaller spatial rate than the sampled bounds.
The actual marginal and its symbol are unchanged when applying. -/
theorem shortLag_translatedBirth_centered_diagonal_of_marginals_at_any_rate
    (A : AdaptedInfraredCutoffData) (κ : ℝ) (hκ : 0 < κ)
    (B : Item5PrimitivePrefix (physicalKernelChart A false)) (k j : ℕ) (hk : k ≤ j)
    (e : Fin 3) (v i : Fin 2) (q : Fin 2 → ℝ × ℝ) :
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
      (∀ (m : Fin 2 → JetMultiIndex) (x : Fin 2 → Pt), HasSum (fun t : Pt =>
        X.sourcePrepared (j+1) [(selectedPatchFourierCoord t,e)] 2 (fun l => (α l,m l)) x)
          (J.value 2 (fun l => (α l,m l)) x)) →
      (∀ (m : Fin 2 → JetMultiIndex) (x : Fin 2 → Pt), HasSum (fun t : Pt =>
        U [(selectedPatchFourierCoord t,e)] 2 (fun l => (α l,m l)) x)
          (K.value 2 (fun l => (α l,m l)) x)) →
      J.symbol 1 α q = K.symbol 1 α q - K.symbol 1 α 0 := by
  intro D X ζ W U α hMass hq hCons J K ρ σ hρ hσ hDiscJ hDiscK hJ hK
  obtain ⟨cap, hCap, hTrim⟩ := shortLag_translatedBirth_centered_diagonal_of_marginals A
  let κ' := min κ cap
  have hκ' : 0 < κ' := lt_min hκ hCap
  have hLe : κ' ≤ κ := min_le_left ..
  have hMass' := (shortLag_bilinearMass_le_of_rate_le hLe
    (div_pos D.shell.dStar.property (by positivity)) (bilinear (0,e) (W [(0,e)]))).trans_lt hMass
  exact hTrim κ' hκ' (min_le_right ..) B k j hk e v i q hMass' hq hCons J K hρ hσ
    (shortLag_discMass_of_rate_le hLe hρ hσ _ hDiscJ)
    (shortLag_discMass_of_rate_le hLe hρ hσ _ hDiscK) hJ hK

end TiltedIsing.Impl.RG.Packet3.Item5PrimitivePrefix
