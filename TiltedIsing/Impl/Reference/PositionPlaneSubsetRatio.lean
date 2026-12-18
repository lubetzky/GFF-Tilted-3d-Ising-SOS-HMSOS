-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

import TiltedIsing.Impl.Reference.PositionPlaneHistoryRatio

public import TiltedIsing.Impl.Reference.PositionPlacedHistoryVariation
public import TiltedIsing.Impl.Reference.PositionShellSubsets

/-! # Weighted plane comparison of a retained subset under a ratio change -/

public section

open Filter MeasureTheory
open scoped ENNReal Topology BigOperators

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG TiltedIsing.Impl.Grassmann
open TiltedIsing.Impl.RG.Packet3 TiltedIsing.Impl.RG.Weak51

open scoped Classical in
/-- The retained plane coefficient varies continuously in the incoming ratio
in weighted variation, with a fixed tuple of plane words. -/
theorem selectedPositionRetainedSubset_planeWeightedVariation_tendsto_of_ratio_sub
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
        ∀ {ι : Type} {l : Filter ι} [l.IsCountablyGenerated] [l.NeBot] (g g' : ι → ℂ),
        (∀ a, ‖nativeStepRatio D (g a) j‖ ≤ 1/2) →
        (∀ a, ‖nativeStepRatio D (g' a) j‖ ≤ 1/2) →
        Tendsto (fun a => ‖nativeStepRatio D (g a) j - nativeStepRatio D (g' a) j‖) l (𝓝 0) →
        Tendsto (fun L : ι =>
          ∫⁻ z, referencePlanar_steinerWeight κ (R • z)
            ∂(K.coefficient (nativePositionShellGeometryP D (g L) j) root dirs keepSource
                  U inputScale orderFactor -
                K.coefficient (nativePositionShellGeometryP D (g' L) j) root dirs keepSource
                  U inputScale orderFactor).variation) l (𝓝 0) := by
  obtain ⟨κ₀, hκ₀, hHist⟩ := selectedPositionPlacedHistory_planeWeightedVariation_tendsto_of_ratio_sub P
  refine ⟨κ₀, hκ₀, ?_⟩
  intro i j r m f src β K root dirs hDirs keepSource hSlots U _ inputScale orderFactor
    D R κ hκ hcap hWin ι l _ _ g g' hz hz' hRatio
  let A := K.occurrences
  let Hist := JetKernelOneStepWickHistories A.blackVertex A.whiteVertex
  let χ (a : Fin K.pairs) := (β (K.pick (.inl a)).1 (K.pick (.inl a)).2).1
  let ψ (a : Fin K.pairs) := (β (K.pick (.inr (.inl a))).1 (K.pick (.inr (.inl a))).2).1
  let anchor : Fin K.degree ⊕ Fin m := .inl ⟨0, K.degree_pos⟩
  let factor := orderFactor * (r.factorial : ℂ)⁻¹ * ∏ i, inputScale i ^ (f i / 2)
  let W (z : (Fin K.degree ⊕ Fin m) → ℝ × ℝ) := referencePlanar_steinerWeight κ (R • z)
  let row₁ (L : ι) (H : Hist) := nativePositionPlacedHistoryRow (nativePositionShellGeometryP D (g L) j)
    A K.pick H root χ ψ dirs keepSource anchor U factor
  let row₂ (L : ι) (H : Hist) := nativePositionPlacedHistoryRow (nativePositionShellGeometryP D (g' L) j)
    A K.pick H root χ ψ dirs keepSource anchor U factor
  let row (L : ι) (H : Hist) := row₁ L H - row₂ L H
  have hRow (H : Hist) : Tendsto (fun L => ∫⁻ z, W z ∂(row L H).variation)
      l (𝓝 0) :=
    hHist i j A K.pick rfl rfl H root χ ψ dirs hDirs keepSource anchor hSlots U factor
      κ hκ hcap hWin g g' hz hz' hRatio
  have hSum : Tendsto (fun L => ∑ H : Hist, ∫⁻ z, W z ∂(row L H).variation)
      l (𝓝 0) := by
    simpa only [Finset.sum_const_zero] using tendsto_finsetSum Finset.univ (fun H _ => hRow H)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hSum
    (Eventually.of_forall fun _ => zero_le) (Eventually.of_forall fun L => ?_)
  change (∫⁻ z, W z ∂((∑ H : Hist, row₁ L H) - ∑ H : Hist, row₂ L H).variation) ≤ _
  rw [← Finset.sum_sub_distrib]
  exact (lintegral_mono' (VectorMeasure.variation_finsetSum_le _ (row L)) le_rfl).trans_eq
    (lintegral_finsetSum_measure _ _ _)

end TiltedIsing.Impl.Reference.Packet7R1
