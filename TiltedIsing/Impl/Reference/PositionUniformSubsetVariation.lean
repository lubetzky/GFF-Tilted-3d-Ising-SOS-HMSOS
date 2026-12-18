-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

import TiltedIsing.Impl.Reference.PositionUniformHistoryVariation

public import TiltedIsing.Impl.Reference.PositionPlacedHistoryVariation
public import TiltedIsing.Impl.Reference.PositionShellSubsets

/-! # Weighted period comparison of a retained subset coefficient -/

public section

open Filter MeasureTheory
open scoped ENNReal Topology BigOperators

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG TiltedIsing.Impl.Grassmann
open TiltedIsing.Impl.RG.Packet3 TiltedIsing.Impl.RG.Weak51

open scoped Classical in
/-- The fixed frozen tuple comparison remains valid when the guarded shell
coupling varies along the filter of large periods. -/
theorem selectedPositionRetainedSubset_weightedVariation_tendsto_of_varyingCoupling
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b) :
    ∃ κ₀ > 0, ∀ (i : W.weights × DressedSourceParameter s.val b) (j : ℕ)
      {r m : ℕ} {f src : Fin (r+1) → ℕ} {β : ∀ i, Fin (f i) → Bool × Bool}
      (K : NativePositionRetainedSubset f β) (root : Fin (r+1))
      (dirs : ∀ i, Fin (f i) → List (Fin 2)) (hDirs : ∀ i a, (dirs i a).length ≤ 2)
      (keepSource : Fin m → Σ i, Fin (src i)) (hSlots : ∀ i, Nonempty (Fin (f i) ⊕ Fin (src i)))
      (U : ∀ i, VectorMeasure ((Fin (f i) ⊕ Fin (src i)) → ℝ × ℝ) ℂ)
      [∀ i, IsFiniteMeasure (U i).variation] (inputScale : Fin (r+1) → ℂ) (orderFactor : ℂ),
      let D := packet7C3SelectedChart P i
      let R : ℝ := ((2 : ℝ)^j)⁻¹
      ∀ κ, 0 ≤ κ → κ ≤ κ₀ →
        (∀ i, (∫⁻ y, referencePlanar_steinerWeight κ (R • y) ∂(U i).variation) < ⊤) →
        ∀ {ι : Type} {l : Filter ι} [l.IsCountablyGenerated] [l.NeBot]
          (side : ι → {L : ℝ // 0 < L}) (g : ι → ℂ),
        Tendsto (fun a => (side a).val) l atTop →
        (∀ a, ‖nativeStepRatio D (g a) j‖ ≤ 1/2) →
        Tendsto (fun L : ι =>
          haveI : Fact (0 < packet7InitialRadius D / 2 * (side L).val) :=
            ⟨mul_pos (packet7InitialRadius_half_pos D) (side L).property⟩
          haveI : Fact (0 < R * (packet7InitialRadius D / 2 * (side L).val)) :=
            ⟨mul_pos (inv_pos.mpr (pow_pos zero_lt_two _))
              (mul_pos (packet7InitialRadius_half_pos D) (side L).property)⟩
          ∫⁻ z, referenceUV_torusSteinerWeight (R * (packet7InitialRadius D / 2 * (side L).val)) κ (R • z)
            ∂(K.coefficient (nativePositionShellGeometryT D (g L) j (side L).val) root dirs keepSource
                  U inputScale orderFactor -
                K.coefficient (nativePositionShellGeometryP D (g L) j) root dirs keepSource
                  U inputScale orderFactor).variation)
          l (𝓝 0) := by
  obtain ⟨κ₀, hκ₀, hHist⟩ := selectedPositionPlacedHistory_weightedVariation_tendsto_of_varyingCoupling P
  refine ⟨κ₀, hκ₀, ?_⟩
  intro i j r m f src β K root dirs hDirs keepSource hSlots U _ inputScale orderFactor
    D R κ hκ hcap hWin ι l _ _ side g hSide hz
  let A := K.occurrences
  let Hist := JetKernelOneStepWickHistories A.blackVertex A.whiteVertex
  let χ (a : Fin K.pairs) := (β (K.pick (.inl a)).1 (K.pick (.inl a)).2).1
  let ψ (a : Fin K.pairs) := (β (K.pick (.inr (.inl a))).1 (K.pick (.inr (.inl a))).2).1
  let anchor : Fin K.degree ⊕ Fin m := .inl ⟨0, K.degree_pos⟩
  let factor := orderFactor * (r.factorial : ℂ)⁻¹ * ∏ i, inputScale i ^ (f i / 2)
  let W (L : ι) (z : (Fin K.degree ⊕ Fin m) → ℝ × ℝ) :=
    haveI : Fact (0 < R * (packet7InitialRadius D / 2 * (side L).val)) :=
      ⟨mul_pos (inv_pos.mpr (pow_pos zero_lt_two _))
        (mul_pos (packet7InitialRadius_half_pos D) (side L).property)⟩
    referenceUV_torusSteinerWeight (R * (packet7InitialRadius D / 2 * (side L).val)) κ (R • z)
  let rowT (L : ι) (H : Hist) :=
    haveI : Fact (0 < packet7InitialRadius D / 2 * (side L).val) :=
      ⟨mul_pos (packet7InitialRadius_half_pos D) (side L).property⟩
    nativePositionPlacedHistoryRow (nativePositionShellGeometryT D (g L) j (side L).val)
      A K.pick H root χ ψ dirs keepSource anchor U factor
  let rowP (L : ι) (H : Hist) := nativePositionPlacedHistoryRow (nativePositionShellGeometryP D (g L) j)
    A K.pick H root χ ψ dirs keepSource anchor U factor
  let row (L : ι) (H : Hist) := rowT L H - rowP L H
  have hRow (H : Hist) : Tendsto (fun L => ∫⁻ z, W L z ∂(row L H).variation)
      l (𝓝 0) :=
    hHist i j A K.pick rfl rfl H root χ ψ dirs hDirs keepSource anchor hSlots U factor
      κ hκ hcap hWin side g hSide hz
  have hSum : Tendsto (fun L => ∑ H : Hist, ∫⁻ z, W L z ∂(row L H).variation)
      l (𝓝 0) := by
    simpa only [Finset.sum_const_zero] using tendsto_finsetSum Finset.univ (fun H _ => hRow H)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hSum
    (Eventually.of_forall fun _ => zero_le) (Eventually.of_forall fun L => ?_)
  change (∫⁻ z, W L z ∂((∑ H : Hist, rowT L H) - ∑ H : Hist, rowP L H).variation) ≤ _
  rw [← Finset.sum_sub_distrib]
  exact (lintegral_mono' (VectorMeasure.variation_finsetSum_le _ (row L)) le_rfl).trans_eq
    (lintegral_finsetSum_measure _ _ _)

end TiltedIsing.Impl.Reference.Packet7R1
