-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBReferenceReceivingConserving
public import TiltedIsing.Impl.RG.RouteBReferenceRestoredSingleton
import TiltedIsing.Impl.RG.RouteBReferenceOrientedPairing
import TiltedIsing.Impl.RG.RouteBReferenceRestoredTranslation
import all TiltedIsing.Impl.RG.RouteBReferencePrefixNeutral
import TiltedIsing.Impl.RG.CoefficientRgReferenceFlavorHistory
import TiltedIsing.Impl.RG.CoefficientRgReferenceWickExactSupport
import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5PinnedAllocation
import TiltedIsing.Impl.RG.DensitySelectedUnitDiscInduction
import TiltedIsing.Impl.RG.DensityInitialContractions

/-! # Propagating the one-source plane tests through and restoration -/

public section

open MeasureTheory
open scoped BigOperators ENNReal

namespace TiltedIsing.Impl.RG.Packet3

open TiltedIsing.Impl.Reference TiltedIsing.Impl.Reference.Packet7R1 Weak51.FiniteWindow.TwoRun

private theorem untrimmedMarginal_flavorNeutral
    {D : KernelChart} (X : Item5PrimitivePrefix D) (j : ℕ) (e : Fin 3) (K : JetKernel D.p)
    (hPair : ∀ l m, (X.paired j).value l m ≠ 0 →
      referenceFlavorCharge l.1.1 + referenceFlavorCharge m.1.1 = 0)
    (hPrep : ∀ l n (a : Fin n → JetLeg) x, (∑ i, referenceFlavorCharge (a i).1) ≠ 0 →
      X.sourcePrepared j l n a x = 0)
    (hK : ∀ n a x, HasSum (fun t : Pt => sourceRGRawNormalize (1 + (X.history (j+1)).2)
      (orderedField (X.paired j) (X.sourcePrepared j) [(selectedPatchFourierCoord t,e)]) n a x)
      (K.value n a x)) :
    K.ReferenceFlavorNeutral := by
  intro n a x ha
  refine (hK n a x).unique (hasSum_zero.congr_fun fun t => ?_)
  change (1 + (X.history (j+1)).2)⁻¹^(n/2) *
    orderedField (X.paired j) (X.sourcePrepared j) [(selectedPatchFourierCoord t,e)] n a x = 0
  rw [orderedField_flavorVanishing _ hPair _ hPrep _ n a x ha, mul_zero]

private theorem receiving_sourceBilinearMass_mono {κ κ' s : ℝ} (hκ : κ' ≤ κ)
    (hs : 0 < s) (B : SourceBilinearKernel) :
    sourceBilinearMass κ' s B ≤ sourceBilinearMass κ s B := by
  unfold sourceBilinearMass
  refine ENNReal.tsum_le_tsum fun u =>
    mul_le_mul' (ENNReal.ofReal_le_ofReal ?_) le_rfl
  refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg hs.le _)
  unfold jetPositionWeight
  exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hκ (Real.sqrt_nonneg _))

private theorem orderedSingleton_bilinearMass_of_discMass
    {D : KernelChart} (X : Item5PrimitivePrefix D) (j : ℕ) (e : Fin 3)
    {κ ρ σ c₁ cΓ : ℝ} (G : JetKernelTreeShellControl (X.paired j) κ σ c₁ cΓ)
    (hρ : 0 < ρ) (hGram : 50 * Real.sqrt cΓ ≤ ρ)
    (B : JetKernel D.p) (hOrd : X.sourcePrepared j [] = B.value)
    (hB : B.FiniteAt κ ρ σ) (hSmall : (c₁ / cΓ) * (B.normAt κ ρ σ).toReal ≤ 1/2)
    (hDisc : Summable fun z : HmsosSampledSourceCoefficient =>
      hmsosSampledSourceDiscWeight κ ρ σ 0 z * ‖X.sourcePrepared j [(0,e)] z.1 z.2.1 z.2.2‖) :
    sourceBilinearMass κ σ (bilinear (0,e) (orderedField (X.paired j) (X.sourcePrepared j) [(0,e)])) < ⊤ := by
  have hRoot : Real.sqrt (1 / 2 : ℝ) ≤ 3 / 4 :=
    Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
  have hFrac : Real.sqrt cΓ / ρ ≤ 1 / 50 := (div_le_iff₀ hρ).mpr (by linarith)
  have hSelf : Real.sqrt (‖(1 : ℂ)⁻¹‖ / 2) + Real.sqrt cΓ / ρ ≤ 4 / 5 := by
    simp only [inv_one, norm_one]
    linarith
  have hBranch : Real.sqrt (‖(1 : ℂ)⁻¹‖ / 2) + 4 * (Real.sqrt cΓ / ρ) ≤ 1 := by
    simp only [inv_one, norm_one]
    linarith
  have hNorm (U : Raw) : sourceRGRawNormalize 1 U = U := by
    funext n a x
    simp only [sourceRGRawNormalize, inv_one, one_pow, one_mul]
  rw [orderedField_singleton_eq_carry_add_marked, hOrd]
  simpa only [ite_false, hNorm] using sourceBilinearMass_of_incomingContraction G hρ 1 hSelf hBranch
    B hB hSmall (X.sourcePrepared j [(0,e)]) hDisc (0,e) rfl False

/-- On the restored run, the previous diagonal and the two disc masses
identify every conserving receiving symbol with its normalized untrimmed
value. Thus a plane identification before the step suffices. -/
theorem routeBRestoredInitialOrdinaryQuartic_receivingInvariant_of_untrimmed
    (A : AdaptedInfraredCutoffData) :
    let D := physicalNativeShellChart A
    ∀ κ, 0 < κ →
      ∀ (b g : ℝ) (c : Fin 3 → Fin 2 → ℂ) (F : RouteBReferenceOrders) (hfin)
        (j : ℕ) (e : Fin 3) (J K : JetKernel D.shell.p),
        let X := (routeBRestoreInitialOrdinaryQuartic A g
          (routeBOrientedTaylorRun A b g c F hfin)).toPrimitive
        let σ := infraredScale D.shell j
        let ζ := 1 + (X.history (j+1)).2
        (∀ f m hf χ (α : Fin f → Bool × Bool) ω,
          (∑ l, if (α l).1 = ω then (if (α l).2 then (1 : ℤ) else -1) else 0) ≠ 0 →
          ∀ r, F f m hf χ α r = 0) →
        (∀ k, 1 + routeBReferenceIncoming D g k ≠ 0) →
        (∀ i, X.bilinearRead j (0,e) i i = c e i * (nativeDivisor D g (j+1) *
          packet7C3Density D g (j+1) (packet7C3Chirality (referenceLatticeOrientedFlavor D i)))) →
        ∀ {ρ c₁ cΓ : ℝ}, JetKernelTreeShellControl (X.paired j) κ σ c₁ cΓ →
        0 < ρ → 50 * Real.sqrt cΓ ≤ ρ →
        ∀ B : JetKernel D.shell.p, X.sourcePrepared j [] = B.value →
        B.FiniteAt κ ρ σ → (c₁ / cΓ) * (B.normAt κ ρ σ).toReal ≤ 1/2 →
        (Summable fun z : HmsosSampledSourceCoefficient =>
          hmsosSampledSourceDiscWeight κ ρ σ 0 z * ‖X.sourcePrepared j [(0,e)] z.1 z.2.1 z.2.2‖) →
        (Summable fun z : HmsosSampledSourceCoefficient => hmsosSampledSourceDiscWeight κ ρ
          (σ/2) 0 z * ‖X.sourcePrepared (j+1) [(0,e)] z.1 z.2.1 z.2.2‖) →
        (Summable fun z : HmsosSampledSourceCoefficient => hmsosSampledSourceDiscWeight κ ρ
          (σ/2) 0 z * ‖sourceRGRawNormalize ζ (orderedField (X.paired j)
            (X.sourcePrepared j) [(0,e)]) z.1 z.2.1 z.2.2‖) →
        (∀ n a x, HasSum (fun t : Pt => X.sourcePrepared (j+1) [(selectedPatchFourierCoord t,e)]
          n a x) (J.value n a x)) →
        (∀ n a x, HasSum (fun t : Pt => sourceRGRawNormalize ζ
          (orderedField (X.paired j) (X.sourcePrepared j) [(selectedPatchFourierCoord t,e)]) n a x)
          (K.value n a x)) →
        ∀ {I : Type*} (deg : I → ℕ) (col : ∀ l, Fin (deg l) → Bool × Bool)
          (dirs : ∀ l, Fin (deg l) → List (Fin 2))
          (U : ∀ l, VectorMeasure ((Fin (deg l) ⊕ Fin 0) → ℝ × ℝ) ℂ) (d : ℕ → ℂ),
        PlaneLeafSymbolInv D deg col dirs U (j+1) d K →
        PlaneLeafSymbolInv D deg col dirs U (j+1) d J := by
  intro D
  obtain ⟨κ₀, hκ₀, hReceive⟩ :=
    routeBRestoredInitialOrdinaryQuartic_sourcePrepared_succ_symbol_of_diagonalRead_and_mass A
  intro κ hκ b g c F hfin j e J K X σ ζ hF hRatio hDiag ρ c₁ cΓ G
    hρ hGram B hOrd hB hSmall hDisc hNext hRaw hJ hK I deg col dirs U d hInv
  let κ' := min κ κ₀
  have hκ' : 0 < κ' := lt_min hκ hκ₀
  have hMass := (receiving_sourceBilinearMass_mono (min_le_left κ κ₀) G.scale_pos _).trans_lt
    (orderedSingleton_bilinearMass_of_discMass X j e G hρ hGram B hOrd hB hSmall hDisc)
  have hCov := routeBRestoredInitialOrdinaryQuartic_prepared_covariant_of_orderSupport
    A b g c F hfin hF hRatio
  have hJNeu := routeBRestoredInitialOrdinaryQuartic_zeroTransfer_neutral_of_marginal
    A b g c F hfin hF hRatio (j+1) e J hJ
  have hPair (l m) (hl : (X.paired j).value l m ≠ 0) :
      referenceFlavorCharge l.1.1 + referenceFlavorCharge m.1.1 = 0 := by
    change ((routeBOrientedTaylorRun A b g c F hfin).toPrimitive.paired j).value l m ≠ 0 at hl
    rw [(routeBOrientedTaylorRun_paired_eq_nativeShell A b g c F hfin j (hRatio j)).1] at hl
    exact sourceRGShellPairing_referenceFlavorCharge D _ _ _ hl
  have hKNeu := untrimmedMarginal_flavorNeutral X j e K hPair
    (routeBRestoredInitialOrdinaryQuartic_prepared_neutral_of_orderSupport A b g c F hfin hF hRatio j)
    hK
  refine routeB_receiving_planeLeafSymbolInv_of_untrimmed D deg col dirs U (j+1) d J K
    (fun n hn a x => X.zeroTransfer_succ_value_eq_untrimmed_of_degree_ne_two j e J K
      hn a x (hJ n a x) (hK n a x)) ?_ hInv
  intro a q hq hCons
  refine routeB_receiving_quadratic_symbol_eq_of_diagonals J K hJNeu hKNeu ?_ a q
    (fun l => (momentumNorm_lt_jetEnlargedSamplingRadius_of_adaptedNorm_lt D (j+1) _ (hq l)).le) hCons
  intro i u hu hZero
  have hCharge : (∑ l, referenceFlavorCharge (jetQuadraticLabels i l)) = 0 := by
    fin_cases i <;> decide
  exact routeB_zeroTransfer_receiving_symbol_eq_of_bilinear X j e J K (jetQuadraticLabels i) u
    hZero (fun m => referenceWordMomentum_eq_zero_of_flavorNeutral _ (fun l => (jetQuadraticLabels i l,m l)) hCharge)
    (hCov j) (hCov (j+1)) (fun m x => hJ 2 _ x) (fun m x => hK 2 _ x)
    hκ.le hρ (half_pos G.scale_pos) hNext hRaw
    (hReceive κ' hκ' (min_le_right κ κ₀) b g c F hfin j (0,e) i i u hF hRatio
      (fun _ => hDiag i) hMass hu)

end TiltedIsing.Impl.RG.Packet3
