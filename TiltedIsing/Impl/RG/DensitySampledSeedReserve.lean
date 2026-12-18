-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.W4SelectedUVFamilyTransfer
import TiltedIsing.Impl.Reference.C3QuarticCompactSampledSeed
import TiltedIsing.Impl.Reference.W4UniformFirstShell

/-! # Spatial reserve of the selected C.3 ordinary seed -/

public section

namespace TiltedIsing.Impl.Reference.Packet7R1

open Set MeasureTheory TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Packet3
open TiltedIsing.Impl.RG.Weak51 TiltedIsing.Impl.Grassmann GMT20Parameters TwoBlock
open scoped ENNReal

/-- The selected ordinary seed reserves a spatial weight before the degree
weight, on the same pinned coefficient family as the native UV endpoint. -/
theorem packet8Density_selectedOrdinarySeed_withSpatialReserve
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b) :
    ∃ η > 0, ∀ ρ : ℝ, 0 < ρ → ∃ R C : ℝ, 0 < R ∧ 0 < C ∧
      ∀ (i : W.weights × DressedSourceParameter s.val b) (g ζ : ℂ),
        ‖g‖ ≤ R → ‖ζ - 1‖ ≤ 1 / 2 →
        let D := packet7C3SelectedChart P i
        (packet7C3SampledOrdinarySeed D (selectedOrdinaryUVEndpoint P i g) ζ).normAt η ρ
          (infraredScale D.shell 0) ≤ ENNReal.ofReal (C * ‖g‖) := by
  classical
  let lo := s.val / (4 * (1 + b * s.val))
  let K := Icc lo (1 / 2)
  have hlo : 0 < lo := div_pos s.property
    (mul_pos (by norm_num) (add_pos_of_pos_of_nonneg zero_lt_one
      (mul_nonneg P.hb.le s.property.le)))
  have hpos : K ⊆ Ioi 0 := fun _ hw => hlo.trans_le hw.1
  obtain ⟨η, hη, H⟩ := packet7C3SampledOrdinarySeed_withSpatialReserve_on_compact K
    isCompact_Icc hpos (s.val / 2) (max 1 (4 * support)) (s.val ^ 2)
    (half_pos s.property) (le_max_left ..) (pow_pos s.property 2)
  refine ⟨η, hη, fun ρ hρ => ?_⟩
  obtain ⟨R, C, hR, hC, V, hV, hNorm⟩ := H ρ hρ
  refine ⟨R, C, hR, hC, ?_⟩
  intro i g ζ hg hζ D
  have hScale := packet7W4_selectedChart_infraredScale_zero P i
  have hw : packet7InitialRadius D / 2 ∈ K :=
    (packet7C3SelectedChart_gaussianWidth_mem_compact P i).2
  let w : K := ⟨_, hw⟩
  obtain ⟨hfin, hBound⟩ := hNorm D hScale
    ((packet7W4_selectedChart_position_norm_le P i).trans (le_max_right ..))
    (packet7W4_selectedChart_discriminant_ge P i) hw g ζ hg hζ
  have hOrders (f : ℕ) (hf : 2 ≤ f) (α : Fin f → Bool × Bool) (r : ℕ) :
      selectedOrdinaryUVOrders P i f hf α r = V f hf α w r :=
    selectedOrdinaryUVOrders_eq_of_geometricLimits P i hpos V (fun f hf α => by
      obtain ⟨U, A, δ, hA, hδ, hCut, hVol, _⟩ := hV f hf α
      exact ⟨U, A, δ, hA, hδ, hCut, hVol⟩) w rfl f hf α r
  let u := g / ((packet7C3Parameters D).discriminant : ℂ)
  let Q (f : ℕ) (α : Fin f → Bool × Bool) (r : ℕ) :=
    if hf : 2 ≤ f then V f hf α w r else 0
  let ν (f : ℕ) (α : Fin f → Bool × Bool) :=
    (packet7C3SeedPhysicalFactor D f : ℂ) •
      referenceUV_sumCoefficients (fun r : ℕ => u^(r+1) • Q f α (r+1)) (hfin f α)
  have hEnd : selectedOrdinaryUVEndpoint P i g = ν := by
    funext f α
    by_cases hf : 2 ≤ f
    · have hh := hfin f α
      simp only [hf, dite_true] at hh
      simp only [selectedOrdinaryUVEndpoint, hf, dite_true, hOrders, ν, Q]
      rw [dite_eq_left hh]
    · have hz : referenceUV_sumCoefficients (fun r : ℕ => u^(r+1) • Q f α (r+1))
          (hfin f α) = 0 := by
        ext E _
        simp [referenceUV_sumCoefficients, Q, hf]
      simp [selectedOrdinaryUVEndpoint, hf, ν, hz]
  rw [hEnd, hScale]
  exact hBound.2

end TiltedIsing.Impl.Reference.Packet7R1
