-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumFirstChangeSplitRegularFatness
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumFirstChangePatchSlots
public import TiltedIsing.Impl.RG.TorusFirstStepImageCanonicalBudget
import TiltedIsing.Impl.RG.CoefficientRgUniformSliceFatEnvelope
import Mathlib.Tactic

/-! # The pressure gain on the projected patch of a regular reference -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Dimers Filter Lozenge Transfer
open scoped Classical Topology

/-- Select the projected fat-patch determinants and incomplete-slot
caps before the torus and the twist. The cap applies to the actual
regular reference lift of every active fat torus endpoint. -/
theorem vacuumRegularProjectedFatPatchGain_eventually_of_externalInputs
    {Ξ ι : Type} [TopologicalSpace Ξ] (F : TemperatureIndexedFamily Ξ)
    (hexistence : FreeLiquidLawExistenceInput) (hparity : HoneycombTorusParitySignInput)
    (weight : ι → LiquidHoneycombWeights) {η : ℝ} (hη : 0 < η) :
    ∃ (L : ℕ+) (M : ι → Dimers.PlaneHoneycombMatching),
      ∀ᶠ β : ℝ in atTop, let D := F.slice β
        ∀ (hβ : β ∈ D.betaRange) (ξ : Ξ) (hξ : ξ ∈ D.parameterRange)
          (Q : RGCoefficientSplitCertificate D β hβ ξ hξ)
          {T : RGTorusShape} (hT : T ∈ D.tori)
          (t : RGTorusPattern T) (P : RGPlanarPattern)
          (hi : Set.InjOn (quotientHex (rgPeriodLattice T.basis)) (rgPlanarPatternSupportFinset P : Set HexVertex)),
        torusFirstTrees_projectPlanarPattern T P hi = t →
        (rgPlanarPatternSize P : ℝ) < (18*D.shapeConstant)⁻¹ * (T.scale : ℝ) →
        (rgTorusPatternSize t : ℝ) < D.cstar*(T.scale : ℝ) →
        Q.torusFatPart T hT t ≠ 0 →
        ∀ (i : ι) (y : Fin 3 → ℂ), y 0 = 1 → ‖y 1‖ = 1 → ‖y 2‖ = 1 →
          let patch := vacuumPlanarInputPatch L (M i) true (.inl P)
          let proj := vacuumFirstChange_projectPatch T L (M i) true (.inl P) hi
          let det := (rgTorusPatchMatrix proj (torusEntropyPatches_actualBerezinPatchKernel T (weight i) y)).det
          (Fintype.card patch.2.2.Residual : ℝ) ≤ η*(rgPlanarPatternSize P : ℝ) ∧
          Real.exp ((freeDimerPressure (weight i)-η)*(rgPlanarPatternSize P : ℝ)) ≤ ‖det‖ ∧ det ≠ 0 := by
  obtain ⟨ε,R,L,hgain⟩ := firstIntegrationAnchoredFatGain_uniform_of_externalInputs
    hexistence (freeLiquidEntropyPressure_discharge_of_paritySignInput hparity) η hη
  choose M hM using fun i => hgain (weight i)
  have hε := (tendsto_order.1 F.epsilon_tendsto_zero).2 ε.val ε.property
  have hR := (tendsto_atTop.1 F.fatRadius_tendsto_top) (2*R.val)
  refine ⟨L,M,?_⟩
  filter_upwards [hε,hR] with β hε hR
  intro D hβ ξ hξ Q T hT t P hi hproj hs hc hfat i y hy₀ hy₁ hy₂ patch proj det
  have hf := vacuumRegularProjectedPattern_isFat_of_torusFatPart Q hT t P hi hproj hs hc hfat
    ε R hε.le (by linarith)
  obtain ⟨n,t',S,heq,_,_,_,hd,hc',_⟩ := hM i (firstNodePattern P) hf
  rw [firstNodePattern_card] at hd hc'
  let gain (G : Σ n t, SelectedPatchSupport n t) : Prop :=
    (Fintype.card G.2.2.Residual : ℝ) ≤ η*(rgPlanarPatternSize P : ℝ) ∧
    Real.exp ((freeDimerPressure (weight i)-η)*(rgPlanarPatternSize P : ℝ)) ≤
      ‖(selectedPatchMatrix G.2.2 (weight i)).det‖
  have hpack : gain patch := (congrArg gain heq).mp ⟨hc',hd⟩
  have he : ‖det‖ = ‖(selectedPatchMatrix patch.2.2 (weight i)).det‖ :=
    torusFirstStep_projectedCanonicalPatch_det_norm_eq D T hT L (M i) (P,true) hi hs
      (weight i) y hy₀ hy₁ hy₂
  have hdet := hpack.2.trans_eq he.symm
  exact ⟨hpack.1,hdet, norm_pos_iff.mp ((Real.exp_pos _).trans_le hdet)⟩

end TiltedIsing.Impl.RG.Packet3

