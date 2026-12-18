-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.SelectedFiniteWindowStagedCap
import TiltedIsing.Impl.RG.SelectedFiniteWindowGroupedUntrimmedSymbol
import TiltedIsing.Impl.RG.SelectedFiniteWindowStagedWindingInput
import TiltedIsing.Impl.RG.ReferenceUVTorusHigherSourceAnalytic
import TiltedIsing.Impl.Reference.FreeRun
import TiltedIsing.Impl.Reference.PlaneSlotConstSelected

/-! # The untrimmed grouped symbol from the pure staged table -/

public section

open MeasureTheory
open scoped ENNReal

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract

open TiltedIsing.Impl.Reference Packet7R1 GMT20Parameters TwoBlock

/-- A guarded pure staged table gives the conserving symbol of the actual
grouped cuts. The ordinary table's mass pays the incoming scalar-word
subfamily used in the integration theorem. -/
theorem selectedStagedPure_groupedCutSymbol_of_mass
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b) :
    ∃ θ Γ κ₀ ε : ℝ, 0 < θ ∧ 1 ≤ Γ ∧ 0 < κ₀ ∧ 0 < ε ∧
    ∀ (i : W.weights × DressedSourceParameter s.val b) (j : ℕ) (q z : ℕ → ℂ)
      (v : ∀ p : SectorWord 0, VM p.1 0) (κ a ρ : ℝ) (x : ℝ≥0∞),
      let D := packet7C3SelectedChart P i
      let U := finiteWindowOrdinaryAsPlaneWords v
      let I := Σ r, FiniteWindowGroupedCutIndex r
      let K (p : I) := finiteWindowGroupedCut p.2.1 p.2.2
      let dirs (p : I) := (K p).directions (fun k => selectedPlaneDirections ∘ (p.2.1 k).2)
      let Y (p : I) := finiteWindowGroupedOrdinaryCutAt
        (nativePositionShellGeometryPAtRatio D j (z j)) U p.2
      (∀ k ≤ j, ‖q k‖ ≤ ε) → (∀ k ≤ j, ‖z k‖ ≤ 1/96) →
      0 < κ → κ ≤ κ₀ → 0 < ρ → planeRhoFloor support ≤ a →
      a + 4 * Real.sqrt Γ ≤ ρ → a + ρ/4 ≤ ρ → Γ ≤ (ρ/4)^2 →
      x < ⊤ → ENNReal.ofReal θ*x ≤ 1/2 →
      nativeJetPlaneFamilyMass (fun p : SectorWord 0 => p.1) κ ρ (stagedScale j) (stagedScale j)
        (fun p => selectedPlaneDirections ∘ p.2.1) v ≤ x →
      StagedOrdinaryPurePlaneData D q z j v →
      PlaneLeafSymbolInv D (fun p => (K p).degree) (fun p => (K p).colors) dirs Y j
        (fun n => (packet7C3SeedPhysicalFactor D n : ℂ))
        (criticalComplexCanonicalUnrescaled D (criticalComplexPureHistory q)
          (JetKernel.zero D.shell.p) z true j) := by
  obtain ⟨θ,Γ,κ₀,ε,hθ,hΓ,hκ₀,hε,H⟩ := selectedPrescribedPure_untrimmedSymbol_of_activity P
  refine ⟨θ,Γ,κ₀,ε,hθ,hΓ,hκ₀,hε,?_⟩
  intro i j q z v κ a ρ x D U I K dirs Y hq hz hκ hCap hρ ha hDegree hDegree' hGram
    hx hSmall hMass hData
  obtain ⟨hSymbol,_,hNeutral⟩ := hData
  let e (p : SelectedScalarInputWord) : SectorWord 0 := ⟨p.1.val,p.2,Fin.elim0⟩
  have he : Function.Injective e := by
    rintro ⟨⟨n,hn⟩,p⟩ ⟨⟨m,hm⟩,q⟩ h
    have hnm : n = m := congrArg Sigma.fst h
    subst m
    have hpq : p = q := congrArg Prod.fst (Sigma.mk.inj_iff.mp h).2.eq
    subst q
    rfl
  let R := stagedScale j
  have hRows : nativeJetPlaneFamilyMass (fun p : SelectedScalarInputWord => p.1.val)
      κ ρ R R (fun p => selectedPlaneDirections ∘ p.2) (fun p => v (e p)) ≤ x :=
    (ENNReal.tsum_comp_le_tsum_of_injective he
      (fun p : SectorWord 0 => nativePositionPlaneLabelMass κ ρ R
        (selectedPlaneDirections ∘ p.2.1) (v p))).trans hMass
  obtain ⟨hWords,_⟩ := ordinaryPlaneWordMass_activity_le κ ρ hρ j v x hx hMass
  have hFin (p : SelectedScalarInputWord) : IsFiniteMeasure (U p.1.val 0 p.2 Fin.elim0).variation := by
    let : Nonempty (Slots p.1.val 0) := ⟨.inl ⟨0,p.1.property.2⟩⟩
    constructor
    rw [← lintegral_one]
    exact (lintegral_mono (fun t => referencePlanar_steinerWeight_one_le κ hκ.le (R • t))).trans_lt
      (hWords ⟨p.1.val,0,p.2,Fin.elim0⟩)
  have hNative : ‖nativeStepRatio D 0 j‖ ≤ 1/4 := by
    have h : 1 + nativeStepRatio D 0 j = 1 := nativeDivisor_zero_coupling D j
    rw [add_eq_left] at h
    rw [h,norm_zero]
    norm_num
  have hRaw := H i 0 q z j finiteWindowSelectedOrdinaryWordLabels
    (finiteWindowSelectedOrdinaryWordRows U) hNative hq hz (fun _ _ => selectedPlaneDirections_length_le_two _)
    hNeutral hSymbol κ a ρ hκ hCap ha hDegree hDegree' hGram
    (hRows.trans_lt hx) ((mul_le_mul' le_rfl hRows).trans hSmall)
  exact planeLeafSymbolInv_groupedOrdinaryCuts_of_untrimmed D (z j) j U hFin hNeutral
    (fun n => (packet7C3SeedPhysicalFactor D n : ℂ)) _ hRaw

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract
