-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.DensityShortLagBirthTrim
public import TiltedIsing.Impl.RG.DensitySelectedUnitDiscInduction
import all TiltedIsing.Impl.RG.DensityShortLagTranslatedUnit
import TiltedIsing.Impl.RG.RouteBReferenceSingletonDiscPropagation
import Mathlib.Tactic

/-! # Finite sampled marginals of the translated unit -/

public section

open scoped ENNReal

namespace TiltedIsing.Impl.RG.Packet3.Item5PrimitivePrefix

/-- The ordinary shell bounds supply both actual marginals at the receiving
scale, with the disc masses and the incoming quadratic mass. -/
theorem shortLag_translatedBirth_marginalPair_of_preparedBounds :
    ∃ cap > (0 : ℝ), ∀ (A : AdaptedInfraredCutoffData)
      (B : Item5PrimitivePrefix (physicalKernelChart A false)),
      let D := physicalNativeShellChart A
      (B.history 0).2 = 0 →
      ∀ {κ ρ c₁ cΓ : ℝ}, 0 < κ → κ ≤ cap → 0 < ρ → 50 * Real.sqrt cΓ ≤ ρ →
      ∀ (O : ℕ → JetKernel D.shell.p),
        (∀ j, let σ := infraredScale D.shell j
          Nonempty (JetKernelTreeShellControl (B.paired j) κ σ c₁ cΓ) ∧
          B.sourcePrepared j [] = (O j).value ∧ (B.history (j+1)).2 = B.outgoing j ∧
          ‖(1 + B.outgoing j)⁻¹‖ ≤ 17/16 ∧ (O j).FiniteAt κ ρ σ ∧
          (c₁ / cΓ) * ((O j).normAt κ ρ σ).toReal ≤ 1/2) →
        ∀ (e : Fin 3) (i : Fin 2) {k j : ℕ}, 0 < k → k ≤ j →
          let X := B.withTranslatedDiagonalBirth k e i
          let ζ := 1 + (X.history (j+1)).2
          let σ := infraredScale D.shell (j+1)
          let W := orderedField (X.paired j) (X.sourcePrepared j)
          let U (l : SourceWord) := sourceRGRawNormalize ζ (W l)
          let disc (R : Raw) := Summable fun z : HmsosSampledSourceCoefficient =>
            hmsosSampledSourceDiscWeight κ ρ σ 0 z * ‖R z.1 z.2.1 z.2.2‖
          sourceBilinearMass κ (infraredScale D.shell j) (bilinear (0,e) (W [(0,e)])) < ⊤ ∧
          disc (X.sourcePrepared (j+1) [(0,e)]) ∧ disc (U [(0,e)]) ∧
          ∃ J K : JetKernel D.shell.p, J.FiniteAt κ ρ σ ∧ K.FiniteAt κ ρ σ ∧
            (∀ f a x, HasSum (fun t : Pt => X.sourcePrepared (j+1) [(selectedPatchFourierCoord t,e)] f a x)
              (J.value f a x)) ∧
            (∀ f a x, HasSum (fun t : Pt => U [(selectedPatchFourierCoord t,e)] f a x) (K.value f a x)) := by
  obtain ⟨cap, hCap, hDisc⟩ := unitDiscMass_of_preparedBounds
  refine ⟨cap, hCap, ?_⟩
  intro A B D hz κ ρ c₁ cΓ hκ hκCap hρ hGram O hBounds e i k j hk hkj X ζ σ W U disc
  have hAt (l : ℕ) (hl : k ≤ l) := (hDisc A B hz hκ hκCap hρ hGram O hBounds (0,e)
    (item5SourceAt_anchor 0 e) i i hl).2
  have hX (l : ℕ) (hl : k ≤ l) :
      Summable fun z : HmsosSampledSourceCoefficient =>
        hmsosSampledSourceDiscWeight κ ρ (infraredScale D.shell l) 0 z *
          ‖X.sourcePrepared l [(0,e)] z.1 z.2.1 z.2.2‖ := by
    simpa only [X, withTranslatedDiagonalBirth_sourcePrepared_singleton B hk (0,e) i l] using hAt l hl
  obtain ⟨⟨G⟩, hOrd, hHist, hInv, hO, hSmall⟩ := hBounds j
  have hOrdX : X.sourcePrepared j [] = (O j).value := by
    rw [← hOrd]
    simp only [sourcePrepared, KernelChart.sourceInput, state, X, translatedBirth_ordinaryPrefix]
    rfl
  have hζ : ‖ζ⁻¹‖ ≤ 17/16 := by
    change ‖(1 + (B.history (j+1)).2)⁻¹‖ ≤ 17/16
    rwa [hHist]
  have hGram' : Real.sqrt cΓ / ρ ≤ 1/50 := (div_le_iff₀ hρ).2 (by linarith)
  have hSqrt : Real.sqrt (‖ζ⁻¹‖ / 2) ≤ 3/4 :=
    Real.sqrt_le_iff.mpr ⟨by norm_num, by linarith only [hζ]⟩
  have hSelf : Real.sqrt (‖ζ⁻¹‖ / 2) + Real.sqrt cΓ / ρ ≤ 4/5 := by linarith
  have hBranch : Real.sqrt (‖ζ⁻¹‖ / 2) + 4 * (Real.sqrt cΓ / ρ) ≤ 1 := by linarith
  have hσ : 0 < σ := div_pos D.shell.dStar.property (by positivity)
  have hHalf : infraredScale D.shell j / 2 = σ := (infraredScale_succ D.shell j).symm
  have hCov := B.withTranslatedDiagonalBirth_sourcePrepared_covariant k e i
  have hLaw := shortLag_translatedBirth_singleton_law A B k e i
  have hζ₂ := hζ.trans (by norm_num : (17 : ℝ)/16 ≤ 2)
  have hSqrt₁ : Real.sqrt (1/2 : ℝ) ≤ 3/4 :=
    Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
  have hSelf₁ : Real.sqrt (‖(1 : ℂ)⁻¹‖ / 2) + Real.sqrt cΓ / ρ ≤ 4/5 := by
    simp only [inv_one, norm_one]
    linarith
  have hBranch₁ : Real.sqrt (‖(1 : ℂ)⁻¹‖ / 2) + 4 * (Real.sqrt cΓ / ρ) ≤ 1 := by
    simp only [inv_one, norm_one]
    linarith
  have hMass := sourceBilinearMass_of_incomingContraction G hρ 1 hSelf₁ hBranch₁
    (O j) hO hSmall _ (hX j hkj) (0,e) (item5SourceAt_anchor 0 e) False
  have hMass' : sourceBilinearMass κ (infraredScale D.shell j) (bilinear (0,e) (W [(0,e)])) < ⊤ := by
    change sourceBilinearMass κ (infraredScale D.shell j) (bilinear (0,e)
      (orderedField (X.paired j) (X.sourcePrepared j) [(0,e)])) < ⊤
    rw [orderedField_singleton_eq_carry_add_marked, hOrdX, show X.paired j = B.paired j from rfl]
    have hNorm (U : Raw) : sourceRGRawNormalize 1 U = U := by
      funext n a x
      simp [sourceRGRawNormalize]
    simpa only [ite_false, hNorm] using hMass
  have hRaw := X.orderedField_singleton_halfDiscMass_of_discMass j e G hκ hρ ζ hζ₂ hSelf hBranch
    (O j) hOrdX hO hSmall (hX j hkj)
  obtain ⟨K, hK, hKM⟩ := X.zeroTransfer_untrimmedKernel_exists_of_discMass
    j e G hκ hρ ζ hζ₂ hSelf hBranch (hCov j) (hLaw j) (O j) hOrdX hO hSmall (hX j hkj)
  have hPrev := hX (j+1) (Nat.le_succ_of_le hkj)
  obtain ⟨J, hJ, hJM⟩ := routeB_zeroTransferKernel_exists_of_discMass
    (X.sourcePrepared (j+1)) e (hCov (j+1)) (hLaw (j+1)) hκ.le hρ hσ hPrev
  rw [hHalf] at hRaw hK
  exact ⟨hMass', hPrev, hRaw, J, K, hJ, hK, hJM, hKM⟩

end TiltedIsing.Impl.RG.Packet3.Item5PrimitivePrefix
