-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.W4SelectedUVFamilyTransfer
import Mathlib.Tactic

/-! # Finiteness and quartic data of the selected ordinary UV endpoint on small members

A sibling of `selectedOrdinaryUVSeed_exactMomentumSupport` that also exports the finiteness of the
order series (`hfinite` of `packet7C3Selected_sampledOrdinarySeed_exactMomentumSupport`,
transported to `selectedOrdinaryUVOrders` by `selectedOrdinaryUVOrders_eq_of_geometricLimits`), and
the combined data premises of `packet7W4_B1_of_kinetic`: the order series, the finite pinned marks,
the finiteness of the normalized pretrim endpoint and of the sampled seed, and the quartic
readout, on small members and small couplings. -/

public section

namespace TiltedIsing.Impl.Reference.Packet7R1

open Filter MeasureTheory Set TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Packet3
open TiltedIsing.Impl.RG.Weak51 TiltedIsing.Impl.Grassmann GMT20Parameters TwoBlock
open scoped ENNReal Topology

variable {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ}
  {s : {v : ℝ // 0 < v}}

/-- The order series of the selected ordinary UV endpoint has finite total variation at every
degree and colour word, on the small members of the selected C.3 restart and small couplings. -/
theorem selectedOrdinaryUVOrders_seriesFinite
    (support ρ : ℝ) (hsupport : 0 < support) (hρ : 0 < ρ) :
    ∃ S : ℝ, 0 < S ∧ ∀ (W : CoefficientRgCompactLiquidWeightSet) (s : {x : ℝ // 0 < x}) (b : ℝ)
      (P : VacuumPacketOneMember W support s b), s.val ≤ S →
      ∃ R : ℝ, 0 < R ∧
        ∀ i : W.weights × DressedSourceParameter s.val b, ∀ g : ℂ, ‖g‖ ≤ R →
          ∀ f (hf : 2 ≤ f) β,
            (∑' r : ℕ, ((g / ((packet7C3Parameters (packet7C3SelectedChart P i)).discriminant :
              ℂ)) ^ (r + 1) • selectedOrdinaryUVOrders P i f hf β (r + 1)).variation
                Set.univ) ≠ ⊤ := by
  obtain ⟨S, d, D, hS, hd, hD, H⟩ :=
    packet7C3Selected_sampledOrdinarySeed_exactMomentumSupport support ρ hsupport hρ
  refine ⟨S, hS, ?_⟩
  intro W s b P hs
  obtain ⟨η, R, C, hη, hR, hC, V, hV, hSeed⟩ := H W s b P hs
  refine ⟨R, hR, ?_⟩
  intro i g hg f hf β
  obtain ⟨hmem, hG⟩ := hSeed i
  obtain ⟨hfinite, _⟩ := hG g hg
  have hpos : Icc (s.val / 2 / Real.sqrt D) (s.val / 2 / Real.sqrt d) ⊆ Ioi 0 := fun _ h =>
    (div_pos (half_pos s.property) (Real.sqrt_pos.mpr hD)).trans_le h.1
  have hOrd := fun f hf α r => selectedOrdinaryUVOrders_eq_of_geometricLimits P i hpos V
    (fun f hf α => hV f hf α) ⟨_, hmem⟩ rfl f hf α r
  have h := hfinite f β
  simp only [hf, dite_true] at h
  simpa only [hOrd] using h

/-- The data premises of `packet7W4_B1_of_kinetic` hold on the small members of the selected C.3
restart, for small couplings: the order series (`hfin`), the finite pinned marks (`hmarks`), the
finiteness of the normalized pretrim endpoint (`hK`) and of the sampled seed (`hI`) at the
infrared scale of the first shell, and the quartic readout (`hQ`). -/
theorem selectedOrdinaryUVSeed_b1Data
    (support ρ : ℝ) (hsupport : 0 < support) (hρ : 0 < ρ) :
    ∃ S : ℝ, 0 < S ∧ ∀ (W : CoefficientRgCompactLiquidWeightSet) (s : {x : ℝ // 0 < x}) (b : ℝ)
      (P : VacuumPacketOneMember W support s b), s.val ≤ S →
      ∃ η R : ℝ, 0 < η ∧ 0 < R ∧
        ∀ i : W.weights × DressedSourceParameter s.val b, ∀ g : ℂ, ‖g‖ ≤ R →
          (∀ f (hf : 2 ≤ f) β,
            (∑' r : ℕ, ((g / ((packet7C3Parameters (packet7C3SelectedChart P i)).discriminant :
              ℂ)) ^ (r + 1) • selectedOrdinaryUVOrders P i f hf β (r + 1)).variation
                Set.univ) ≠ ⊤) ∧
          (∀ n b', IsFiniteMeasure (referencePlanar_endpointMarks
              (packet7C3OrdinaryPhysicalCoefficients (packet7C3SelectedChart P i)
                (selectedOrdinaryUVEndpoint P i g)) n b').variation ∧
            ∀ᵐ x ∂(referencePlanar_endpointMarks (packet7C3OrdinaryPhysicalCoefficients
              (packet7C3SelectedChart P i) (selectedOrdinaryUVEndpoint P i g)) n b').variation,
                x 0 = 0) ∧
          (((o4PretrimEndpoint (packet7C3SelectedChart P i)
              (packet7C3OrdinaryPhysicalCoefficients (packet7C3SelectedChart P i)
                (selectedOrdinaryUVEndpoint P i g))).normalize
            (1 + packet7C3SelectedNativeRatios (packet7C3SelectedChart P i) g 0)).FiniteAt η ρ
              (infraredScale (packet7C3SelectedChart P i).shell 0)) ∧
          ((packet7C3SampledOrdinarySeed (packet7C3SelectedChart P i)
              (selectedOrdinaryUVEndpoint P i g)
              (1 + packet7C3SelectedNativeRatios (packet7C3SelectedChart P i) g 0)).FiniteAt η ρ
                (infraredScale (packet7C3SelectedChart P i).shell 0)) ∧
          (packet7C3ComplexQuartic (packet7C3SelectedChart P i) 0 g =
            (((o4PretrimEndpoint (packet7C3SelectedChart P i)
              (packet7C3OrdinaryPhysicalCoefficients (packet7C3SelectedChart P i)
                (selectedOrdinaryUVEndpoint P i g))).normalize
              (1 + packet7C3SelectedNativeRatios (packet7C3SelectedChart P i) g 0)).localReadout
                (infraredScale (packet7C3SelectedChart P i).shell 0)).quartic) := by
  obtain ⟨S₁, hS₁, H₁⟩ := selectedOrdinaryUVOrders_seriesFinite support ρ hsupport hρ
  obtain ⟨S₂, hS₂, H₂⟩ := selectedOrdinaryUVSeed_exactMomentumSupport support ρ hsupport hρ
  obtain ⟨S₃, hS₃, H₃⟩ := selectedOrdinaryUVSeed_withKineticAndQuartic support ρ hsupport hρ
  refine ⟨min S₁ (min S₂ S₃), lt_min hS₁ (lt_min hS₂ hS₃), ?_⟩
  intro W s b P hs
  obtain ⟨R₁, hR₁, h₁⟩ := H₁ W s b P (hs.trans (min_le_left _ _))
  obtain ⟨η, R₂, C₂, hη, hR₂, hC₂, h₂⟩ :=
    H₂ W s b P (hs.trans ((min_le_right _ _).trans (min_le_left _ _)))
  obtain ⟨η₃, R₃, C₃, hη₃, hR₃, hC₃, h₃⟩ :=
    H₃ W s b P (hs.trans ((min_le_right _ _).trans (min_le_right _ _)))
  refine ⟨η, min R₁ (min R₂ R₃), hη, lt_min hR₁ (lt_min hR₂ hR₃), ?_⟩
  intro i g hg
  have hg₁ : ‖g‖ ≤ R₁ := hg.trans (min_le_left _ _)
  have hg₂ : ‖g‖ ≤ R₂ := hg.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hg₃ : ‖g‖ ≤ R₃ := hg.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hscale : infraredScale (packet7C3SelectedChart P i).shell 0 = s.val / 2 := by
    have h : (packet7C3SelectedChart P i).shell.dStar = movingNativeScale s :=
      congrArg movingNativeScale
        (show (P.O i.1 i.2).shell.dStar = s from (P.chart i.1 i.2).1)
    rw [infraredScale, h]
    simp only [pow_zero, div_one, movingNativeScale]
  obtain ⟨hK, hmarks, _, hIrr, hI⟩ := h₂ i g hg₂
  obtain ⟨_, _, hQ, _⟩ := h₃ i g hg₃
  refine ⟨h₁ i g hg₁, hmarks, hK, ?_, hQ.symm⟩
  show _ < ⊤
  rw [hscale]
  exact hI.trans_lt ENNReal.ofReal_lt_top

end TiltedIsing.Impl.Reference.Packet7R1
