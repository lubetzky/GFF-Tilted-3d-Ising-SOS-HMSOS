-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

import TiltedIsing.Impl.Reference.PositionPlaneSubsetRatio
import TiltedIsing.Impl.Reference.PositionPlaneTrimRatio

public import TiltedIsing.Impl.Reference.PositionSubsetVariation
public import TiltedIsing.Impl.Reference.PositionTrimVariation
import TiltedIsing.Impl.Reference.PositionPlaneSubsetMass
import TiltedIsing.Impl.Reference.PositionTorusWickTupleReadout
import Mathlib.Tactic

/-! # Ratio comparison of each trimmed Wick row on fixed plane words -/

public section

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Packet3 TiltedIsing.Impl.RG.Weak51

/-- A trimmed Wick row of a frozen tuple varies continuously in its guarded incoming
ratio and bounded reciprocal outgoing divisor in the plane Steiner mass. -/
theorem selectedPositionRetainedSubset_planeTrimmedVariation_tendsto_of_ratio_sub
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b) :
    ∃ κ₀ > 0, ∀ (i : W.weights × DressedSourceParameter s.val b) (j : ℕ)
      {r m : ℕ} {f src : Fin (r+1) → ℕ} {β : ∀ i, Fin (f i) → Bool × Bool}
      (K : NativePositionRetainedSubset f β) (root : Fin (r+1))
      (dirs : ∀ i, Fin (f i) → List (Fin 2)) (hDirs : ∀ i a, (dirs i a).length ≤ 2)
      (keepSource : Fin m → Σ i, Fin (src i)) (hSlots : ∀ i, Nonempty (Fin (f i) ⊕ Fin (src i)))
      (hm : m ≤ 1)
      (U : ∀ i, VectorMeasure ((Fin (f i) ⊕ Fin (src i)) → ℝ × ℝ) ℂ)
      [∀ i, IsFiniteMeasure (U i).variation] (inputScale : Fin (r+1) → ℂ)
      (orderFactor : ℂ) (branch : (K.trim dirs hm).Branch),
      let D := packet7C3SelectedChart P i
      let R : ℝ := ((2 : ℝ)^j)⁻¹
      ∀ κ, 0 < κ → κ ≤ κ₀ →
        (∀ i, (∫⁻ y, referencePlanar_steinerWeight κ (R • y) ∂(U i).variation) < ⊤) →
        ∀ {ι : Type} {l : Filter ι} [l.IsCountablyGenerated] [l.NeBot] (g g' ζ ζ' : ι → ℂ),
        (∀ a, ‖nativeStepRatio D (g a) j‖ ≤ 1/2) →
        (∀ a, ‖nativeStepRatio D (g' a) j‖ ≤ 1/2) →
        (∀ a, ‖(ζ a)⁻¹‖ ≤ 2) → (∀ a, ‖(ζ' a)⁻¹‖ ≤ 2) →
        Tendsto (fun a => ‖nativeStepRatio D (g a) j - nativeStepRatio D (g' a) j‖) l (𝓝 0) →
        Tendsto (fun a => ‖(ζ a)⁻¹ - (ζ' a)⁻¹‖) l (𝓝 0) →
        Tendsto (fun a : ι =>
          ∫⁻ z, referencePlanar_steinerWeight κ ((R/2) • z)
            ∂(K.trimmedCoefficient (nativePositionShellGeometryP D (g a) j) nativePositionTrimGeometryP
                  root dirs keepSource hm U inputScale orderFactor (ζ a) branch -
                K.trimmedCoefficient (nativePositionShellGeometryP D (g' a) j) nativePositionTrimGeometryP
                  root dirs keepSource hm U inputScale orderFactor (ζ' a) branch).variation)
          l (𝓝 0) := by
  obtain ⟨κ₁, hκ₁, hVariation⟩ :=
    selectedPositionRetainedSubset_planeWeightedVariation_tendsto_of_ratio_sub P
  obtain ⟨B, κ₂, _, hκ₂, hPlane⟩ := selectedPositionPlaneRetainedSubset_weightedMass_of_inputMass P
  refine ⟨min κ₁ κ₂, lt_min hκ₁ hκ₂, ?_⟩
  intro i j r m f src β K root dirs hDirs keepSource hSlots hm U _ inputScale
    orderFactor branch D R κ hκ hCap hInput ι l _ _ g g' ζ ζ' hz hz' hζ hζ' hRatio hDiv
  let A (a : ι) := K.coefficient (nativePositionShellGeometryP D (g a) j) root dirs keepSource
    U inputScale orderFactor
  let V (a : ι) := K.coefficient (nativePositionShellGeometryP D (g' a) j) root dirs keepSource
    U inputScale orderFactor
  have hP (a : ℂ) (ha : ‖nativeStepRatio D a j‖ ≤ 1/2) :=
    hPlane i a j ha κ hκ.le (hCap.trans (min_le_right _ _)) K root dirs hDirs hSlots
      keepSource U inputScale orderFactor hInput
  letI : ∀ a, IsFiniteMeasure (A a).variation := fun a => (hP (g a) (hz a)).1
  letI : ∀ a, IsFiniteMeasure (V a).variation := fun a => (hP (g' a) (hz' a)).1
  have hMass : (∏ k, ∫⁻ x, referencePlanar_steinerWeight κ (R • x) ∂(U k).variation) < ⊤ :=
    ENNReal.prod_lt_top fun k _ => hInput k
  exact (K.trim dirs hm).planeMeasure_sub_tendsto_of_comparison branch K.degree_pos
    R κ (inv_pos.mpr (pow_pos zero_lt_two _)) hκ A V
    (Eventually.of_forall fun a => (hP (g a) (hz a)).2.trans_lt (by finiteness))
    _ (by finiteness) (Eventually.of_forall fun a => (hP (g' a) (hz' a)).2)
    (hVariation i j K root dirs hDirs keepSource hSlots U inputScale orderFactor
      κ hκ.le (hCap.trans (min_le_left _ _)) hInput g g' hz hz' hRatio)
    (fun a => (ζ a)⁻¹) (fun a => (ζ' a)⁻¹) hζ hζ' hDiv

end TiltedIsing.Impl.Reference.Packet7R1
