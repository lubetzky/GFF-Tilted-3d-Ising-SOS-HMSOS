-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBReferenceReceivingWickHistory
import TiltedIsing.Impl.RG.RouteBReferenceReceivingNativeMass
import TiltedIsing.Impl.RG.RouteBReferenceReceivingSizes
import TiltedIsing.Impl.Reference.W4MarkedSymmetry

/-! # Match the complete untrimmed receiving symbol -/

public section

open MeasureTheory

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Weak51

/-- Match the complete carried and contracted marked plane words to the
canonical untrimmed kernel at a supplied receiving shell. The marked
weights are already present in the incoming words. -/
theorem routeB_receivingUntrimmedSymbol_of_matchedRows
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b) :
    ∃ cap > 0, ∀ (i : W.weights × DressedSourceParameter s.val b) (g : ℂ) (j : ℕ),
      let D := packet7C3SelectedChart P i
      let z := nativeStepRatio D g
      let σ := infraredScale D.shell j
      let R := ((2 : ℝ)^j)⁻¹
      ‖z j‖ ≤ 1/2 → ∀ κ a : ℝ, 0 ≤ κ → κ ≤ cap → 1 ≤ a →
      ∀ {I : Fin 2 → Type} [∀ m, Countable (I m)]
        (L : NativePositionWordLabels I) (U : NativePositionWords L),
        let deg := nativePositionMarkedUntrimmedDegree L
        let col := nativePositionMarkedUntrimmedColors L
        let dirs := nativePositionMarkedUntrimmedDirections L
        let M := nativePositionMarkedUntrimmedRows L D g j U
        let c (f : ℕ) := (packet7C3SeedPhysicalFactor D f : ℂ)
        (∀ m l k, (L.directions m l k).length ≤ 2) →
        (∀ m l, (∫⁻ y, referencePlanar_steinerWeight κ (R • y) ∂(U m l).variation) < ⊤) →
        PlaneRowsNeutral D L U → (∀ l, PlaneFlavourNeutral D (col l) ∨ M l = 0) →
        nativeJetPlaneFamilyMass (L.degree 0) κ a R R (L.directions 0) (U 0) < ⊤ →
        nativeJetPlaneFamilyMass deg κ a R R dirs M < ⊤ →
        ∀ {η ρ c₁ cΓ x m : ℝ}, 0 < η → 0 < ρ → 0 ≤ x → 0 ≤ m → c₁ / cΓ * x ≤ 1 →
        JetKernelTreeShellControl
          (sourceRGShellPairing D (criticalComplexShells D z true j)) η σ c₁ cΓ →
        (2 * ‖(1 : ℂ)‖) ^ (-(1/2 : ℝ)) + 4 * (Real.sqrt cΓ / ρ) ≤ 1 →
        ∀ (B J : JetKernel D.shell.p),
          B.normAt η ρ σ ≤ ENNReal.ofReal x → J.normAt η ρ σ ≤ ENNReal.ofReal m →
          B.ExactMomentumSupport (jetEnlargedSamplingRadius D j) →
          J.ExactMomentumSupport (jetEnlargedSamplingRadius D j) →
          B.ReferenceFlavorNeutral → J.ReferenceFlavorNeutral →
          PlaneLeafSymbolInv D (L.degree 0) (L.colors 0) (L.directions 0) (U 0) j c B →
          PlaneLeafSymbolInv D (L.degree 1) (L.colors 1) (L.directions 1)
            (fun l => markedPush deg M (.inl l)) j c J →
          PlaneLeafSymbolInv D deg col dirs (markedPush deg M) j c
            (J.add (JetKernel.tsum (markedTerm (sourceRGIntegration D
              (criticalComplexShells D z true)) j B J))) := by
  obtain ⟨cap, hcap, hH⟩ := routeB_receivingWickHistory_of_spatialMass P
  refine ⟨cap, hcap, ?_⟩
  intro i g j D z σ R hz κ a hκ hc ha I hI L U deg col dirs M c hDirs hWin hNeu hNeu' hOrd hMass
    η ρ c₁ cΓ x m hη hρ hx hm hSmall S hReserve B J hB hJ hBS hJS hBN hJN hBInv hJInv
  let _ : JetSamplingKernel := jetF54SamplingKernel D
  let _ : ∀ m l, IsFiniteMeasure (U m l).variation :=
    fun _ _ => complexMeasure_isFiniteMeasure_variation _
  let F := fun l => (1 : ℂ) • M l
  have hF : F = M := funext fun l => one_smul _ _
  have hR : 0 < R := inv_pos.mpr (pow_pos zero_lt_two _)
  have hσ : 0 ≤ 2 * σ := mul_nonneg (by norm_num) S.scale_pos.le
  have hSizeB := routeB_ordinaryReceivingSize_of_mass D (L.degree 0) (L.directions 0) (U 0)
    hκ ha hR hσ (L.positive 0) (hDirs 0) hOrd
  have hSize := routeB_markedReceivingSize_of_mass D deg dirs F hκ ha hR hσ
    (routeB_markedUntrimmed_directions_length_le_two L hDirs) (hF.symm ▸ hMass)
  obtain ⟨hHist, hHint⟩ := hH i g j hz κ hκ hc L U 1 hDirs hWin
  have hJN' : PlaneLeafSymbolInv D (L.degree 1) (L.colors 1) (L.directions 1)
      (fun l => markedPush deg F (.inl l)) j c J := hF.symm ▸ hJInv
  have hFlav (m : Fin 2) (l : I m) : PlaneFlavourNeutral D (L.colors m l) ∨
      markedPlaneBlocks L U (fun l => markedPush deg F (.inl l)) m l = 0 := by
    fin_cases m
    · exact hNeu 0 l
    · rcases hNeu' (.inl l) with h | h
      · exact Or.inl h
      · right
        change (F (.inl l)).map _ = 0
        rw [hF, h, VectorMeasure.map_zero]
  have h := routeB_untrimmed_planeLeafSymbolInv_of_wick D g z j L U 1 B J hη hρ S hReserve
    hx hm hSmall hB hJ hJN'
  refine hF ▸ h ?_
  intro n β p hp hcons
  have hs := summable_markedTerm_symbol_of_shellControl D z j hη hρ S hReserve B J
    hx hm hSmall hB hJ n β p
  exact routeB_hasSum_markedWick_untrimmed_at P i z g j hz rfl L U 1 J B S hη hρ
    (hJ.trans_lt ENNReal.ofReal_lt_top) (hB.trans_lt ENNReal.ofReal_lt_top) hJS hBS hJN hBN
    hJN' hBInv hSizeB hSize hHist β p hp hcons (hHint n) hFlav hs

end TiltedIsing.Impl.Reference.Packet7R1
