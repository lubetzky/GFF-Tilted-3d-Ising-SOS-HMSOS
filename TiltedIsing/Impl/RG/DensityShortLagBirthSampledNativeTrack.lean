-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.DensityShortLagBirthSampledTrack
public import TiltedIsing.Impl.RG.DensityShortLagBirthReceiving
public import TiltedIsing.Impl.RG.DensityShortLagOrdinaryUVScaleCap
public import TiltedIsing.Impl.RG.DensityShortLagRestoredHistory
import TiltedIsing.Impl.RG.DensityWardEarlierJoinBirthRadius
import TiltedIsing.Impl.RG.JetKernelSharpReserve
import all TiltedIsing.Impl.RG.RouteBReferenceCompactDiagonal
import Mathlib.Tactic

public section

namespace TiltedIsing.Impl.Reference.Packet7R1

open Filter TiltedIsing.Impl.RG Packet3 Weak51 Weak51.FiniteWindow.TwoRun
open scoped ENNReal Topology

/-- Read the two diagonal outputs of the positive birth from the common
ordinary words and the weighted native marked words of a selected chart. -/
theorem shortLag_birthDiagonalReads_of_nativeTrackMass
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b) :
    ∃ θ Γ capPlane capSample : ℝ, 0 < θ ∧ 1 ≤ Γ ∧ 0 < capPlane ∧ 0 < capSample ∧
    ∀ (i : W.weights × DressedSourceParameter s.val b) (g : ℂ),
    let A := movingNativeChart (P.O i.1 i.2)
    let D := physicalNativeShellChart A
    let z := nativeStepRatio D g
    let seed := selectedOrdinaryUVSeedWords P i g
    ∀ (Q : Item5PrimitivePrefix (physicalKernelChart A false)),
    (Q.history 0).2 = 0 →
    (∀ j, Q.paired j = sourceRGShellPairing D (criticalComplexShells D z true j)) →
    (∀ j, 1 + Q.outgoing j = nativeDivisor D g (j+1)) →
    (∀ j, nativeDivisor D g j ≠ 0) →
    ∀ {κ ρ c₁ cΓ : ℝ}, 0 < κ → κ ≤ capSample → 0 < ρ → 50 * Real.sqrt cΓ ≤ ρ →
    ∀ (O : ℕ → JetKernel D.shell.p),
    (∀ j, let σ := infraredScale D.shell j
      Nonempty (JetKernelTreeShellControl (Q.paired j) κ σ c₁ cΓ) ∧
      Q.sourcePrepared j [] = (O j).value ∧ (Q.history (j+1)).2 = Q.outgoing j ∧
      ‖(1 + Q.outgoing j)⁻¹‖ ≤ 17/16 ∧ (O j).FiniteAt κ ρ σ ∧
      (c₁ / cΓ) * ((O j).normAt κ ρ σ).toReal ≤ 1/2) →
    (∀ j, (O j).ReferenceFlavorNeutral ∧ (O j).ExactMomentumSupport (jetEnlargedSamplingRadius D j)) →
    (∀ j, ‖z j‖ ≤ 1/201 ∧ infraredScale D.shell j ≤ 1) →
    ∀ {η a width p B : ℝ}, 0 < η → η ≤ capPlane → 1 ≤ a → 0 < width →
    a + 4 * Real.sqrt Γ ≤ width → a + width/4 ≤ width →
    Γ ≤ (width/4)^2 → 2 * width ≤ p → ENNReal.ofReal θ * ENNReal.ofReal (B * ‖g‖) ≤ 1/2 →
    4 * planeRhoFloor support ≤ a →
    ∀ U : ℝ → NativePositionWords nativePositionOrdinaryTrackSeedLabels.2,
    (∀ j, routeB_nativeOrdinaryTrackAt D g η p B U seed j) →
    (∀ j, let base := nativePositionOrdinaryTrackSeedLabels
      let L := (nativePositionTrackLabels base j).2
      PlaneLeafSymbolInv D (L.degree 0) (L.colors 0) (L.directions 0)
        (nativePositionPlaneTrack base D g 1 0 seed j 0) j
        (fun f => (packet7C3SeedPhysicalFactor D f : ℂ)) (O j)) →
    ∀ (e : Fin 3) (v : Fin 2) (k : ℕ), 0 < k →
    let w := packet7C3Chirality (referenceLatticeOrientedFlavor D v)
    let L n := (nativePositionPlaneBirthLabels (decide (w = 1)) k n).2
    let V := nativePositionPlaneBirthTrack D g w k seed
    (∀ n, PlaneRowsNeutral D (L n) (V n)) →
    (∀ n m l q, ((L n).directions m l q).length ≤ 2) →
    (∀ n, let R := ((2 : ℝ)^(k+n))⁻¹
      nativeJetPlaneFamilyMass ((L n).degree 1) η p R R ((L n).directions 1) (V n 1) < ⊤) →
    (∀ n u, u ≠ w → nativePositionPlaneMarkedTaylorContact (L n) D g (k+n) (V n)
      (nativePositionLocalPairColors (decide (u = 1))) = 0) →
    (∀ n, Tendsto (fun l : ℝ => nativeBirthColumn D g w l (k+n) k) atTop
      (𝓝 (nativePositionPlaneMarkedTaylorContact (L n) D g (k+n) (V n)
        (nativePositionLocalPairColors (decide (w = 1))) / nativeSourceUnitAtomAmplitude D g (k+n+1) -
          if n = 0 then nativeCarry D k g else 0))) →
    ∀ n (u : Fin 2), Tendsto (fun l : ℝ => if u = v then nativeBirthColumn D g w l (k+n) k else 0)
      atTop (𝓝 (Q.unitMatrix (k+n) k (0,e) (u,u) (v,v))) := by
  obtain ⟨θ, Γ, capPlane, hθ, hΓ, hPlaneCap, hNative⟩ := shortLag_birthUntrimmedSymbol_of_trackMass P
  obtain ⟨capSample, hSampleCap, hSample⟩ := Item5PrimitivePrefix.shortLag_birthDiagonalReads_of_sampledTrack
  refine ⟨θ, Γ, capPlane, capSample, hθ, hΓ, hPlaneCap, hSampleCap, ?_⟩
  intro i g A D z seed Q hZero hPair hOut hDiv κ ρ c₁ cΓ hκ hκCap hρ hGram O hBounds hON hSmall
    η a width p B hη hηCap ha hw hA hA4 hΓ4 hp hAct hTrimFloor U hOrd hSymbol
    e v k hk w L V hNeutral hDirs hMass hPassive hLim
  have hGap : Real.sqrt cΓ / ρ ≤ 1/50 := (div_le_iff₀ hρ).mpr (by linarith)
  have hR : (2 * ‖(1 : ℂ)‖) ^ (-(1/2 : ℝ)) + 4 * (Real.sqrt cΓ / ρ) ≤ 1 := by
    have hRoot := jetSharp_normalization_reserve (1 : ℂ) (by norm_num)
    linarith only [hRoot, hGap]
  let C := 2 * max 1 (planeSlotConst D * (2 * D.shell.dStar.val))
  have hC : 1 ≤ C := (compactTrack_trimPrice P i 0).1
  have hCdeg : C ^ 2 ≤ a := (compactTrack_trimPrice P i 0).2.2.trans hTrimFloor
  have hTrim (j : ℕ) : planeSlotConst D * (2 * infraredScale D.shell j) ≤
      C * ((2 : ℝ)^(j+1))⁻¹ := by
    rw [PlaneContract.wardEarlierJoinBirth_successorRadius]
    exact (compactTrack_trimPrice P i j).2.1
  refine hSample A Q g hZero hPair hOut hDiv hκ hκCap hρ hGram O hBounds hON
    (fun j => ⟨(hSmall j).1.trans_lt (by norm_num), (hSmall j).2⟩)
    e v k hk seed hη (zero_lt_one.trans_le ha) hC hCdeg
    (fun n => by
      simpa only [PlaneContract.wardEarlierJoinBirth_successorRadius] using hTrim (k+n))
    hNeutral ?_ (fun n u hu => hPassive n _ (shortLag_nativeChirality_ne_of_flavor_ne D hu)) hLim
  intro n J j hJF hJS hJN hInv
  obtain ⟨hOSymbol, hOMass⟩ := shortLag_birthOrdinaryInputs_of_ordinaryTrack
    D g w η p B U seed O hOrd hSymbol k n
  have hCtrl : JetKernelTreeShellControl
      (sourceRGShellPairing D (criticalComplexShells D z true j)) κ (infraredScale D.shell j) c₁ cΓ :=
    (hPair j) ▸ (hBounds j).1.some
  exact hNative i g w k n seed (hSmall j).1 η a width p B hη.le hηCap ha hw hA hA4 hΓ4 hp hAct
    (hDirs n) (hNeutral n) hOMass (hMass n) hκ hρ hCtrl hR (O j) J
    (hBounds j).2.2.2.2.1 hJF ((hBounds j).2.2.2.2.2.trans (by norm_num))
    (hON j).2 hJS (hON j).1 hJN hOSymbol hInv

end TiltedIsing.Impl.Reference.Packet7R1
