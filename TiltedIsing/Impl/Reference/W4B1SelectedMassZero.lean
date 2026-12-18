-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.W4SelectedUVFiniteness
public import TiltedIsing.Impl.Reference.C3SeedSelectedMass
public import TiltedIsing.Impl.Reference.C3SelectedSeedKinetic
import TiltedIsing.Impl.Reference.C3SeedVolumeUniqueness
import Mathlib.Tactic

/-! # Zero mass of the normalized pretrim endpoint of the selected seed

A selected-level wrapper of `packet7C3Pretrim_normalizedNu_eq_zero_of_seedVolume_on_compact`
(`C3SeedSelectedMass`): on the small members and small couplings, both normalized masses of
the local readout of the normalized pretrim endpoint of `selectedOrdinaryUVEndpoint` vanish.  The
proof follows `packet7C3Selected_sampledOrdinarySeed_withAllKineticSlopesAndQuartic` and
`selectedOrdinaryUVSeed_withKineticAndQuartic`. -/

public section

namespace TiltedIsing.Impl.Reference.Packet7R1

open Filter MeasureTheory Set TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Packet3
open TiltedIsing.Impl.RG.Weak51 TiltedIsing.Impl.Grassmann GMT20Parameters TwoBlock
open TiltedIsing.Impl.Reference
open scoped ENNReal Topology

/-- Both normalized masses of the local readout of the normalized pretrim endpoint of the selected
ordinary UV endpoint vanish, on the small members and small couplings. -/
theorem selectedOrdinaryUVSeed_localReadout_nu_eq_zero
    (support ρ : ℝ) (hsupport : 0 < support) (hρ : 0 < ρ) :
    ∃ S : ℝ, 0 < S ∧ ∀ (W : CoefficientRgCompactLiquidWeightSet) (s : {x : ℝ // 0 < x}) (b : ℝ)
      (P : VacuumPacketOneMember W support s b), s.val ≤ S →
      ∃ R : ℝ, 0 < R ∧
        ∀ i : W.weights × DressedSourceParameter s.val b, ∀ g : ℂ, ‖g‖ ≤ R →
          ∀ a : Fin 2, (((o4PretrimEndpoint (packet7C3SelectedChart P i)
            (packet7C3OrdinaryPhysicalCoefficients (packet7C3SelectedChart P i)
              (selectedOrdinaryUVEndpoint P i g))).normalize
            (1 + packet7C3SelectedNativeRatios (packet7C3SelectedChart P i) g 0)).localReadout
              (infraredScale (packet7C3SelectedChart P i).shell 0)).nu a = 0 := by
  obtain ⟨S, d, D, hS, hd, hD, H⟩ :=
    packet7C3Selected_sampledOrdinarySeed_withQuartic support ρ hsupport hρ
  obtain ⟨S', d', _, hS', hd', _, HDet⟩ := packet7C3Selected_restartGeometry support hsupport
  refine ⟨min S S', lt_min hS hS', ?_⟩
  intro W s b P hs
  obtain ⟨η, R, C, hη, hR, hC, V, hV, hSeed⟩ := H W s b P (hs.trans (min_le_left _ _))
  have hpos : Icc (s.val / 2 / Real.sqrt D) (s.val / 2 / Real.sqrt d) ⊆ Ioi 0 := fun _ h =>
    (div_pos (half_pos s.property) (Real.sqrt_pos.mpr hD)).trans_le h.1
  obtain ⟨γ, hγ, HMass⟩ := packet7C3Pretrim_normalizedNu_eq_zero_of_seedVolume_on_compact
    (Icc (s.val / 2 / Real.sqrt D) (s.val / 2 / Real.sqrt d)) isCompact_Icc hpos
  have hOrders := fun β : Fin 2 → Bool × Bool => hV 2 (by decide) β
  dsimp only at hOrders
  choose U B δ hB hδ hCut hVol using hOrders
  refine ⟨min R (γ * d' / 2), lt_min hR (half_pos (mul_pos hγ hd')), ?_⟩
  intro i g hg a
  obtain ⟨hmem, hG⟩ := hSeed i
  obtain ⟨hfinite, -⟩ := hG g (hg.trans (min_le_left _ _))
  have hOrd := fun f hf α r => selectedOrdinaryUVOrders_eq_of_geometricLimits P i hpos V
    (fun f hf α => hV f hf α) ⟨_, hmem⟩ rfl f hf α r
  have hν := selectedOrdinaryUVEndpoint_eq_of_orders P i g V ⟨_, hmem⟩ hOrd (by
    intro f α
    simpa only using hfinite f α)
  have hDet : d' ≤ (packet7C3Parameters (packet7C3SelectedChart P i)).discriminant :=
    (HDet W s b P (hs.trans (min_le_right _ _)) i).1
  have hQ : 0 < (packet7C3Parameters (packet7C3SelectedChart P i)).discriminant :=
    hd'.trans_le hDet
  have hu : ‖g / ((packet7C3Parameters (packet7C3SelectedChart P i)).discriminant : ℂ)‖ < γ := by
    rw [norm_div, Complex.norm_of_nonneg hQ.le, div_lt_iff₀ hQ]
    calc ‖g‖ ≤ γ * d' / 2 := hg.trans (min_le_right _ _)
      _ < γ * d' := half_lt_self (mul_pos hγ hd')
      _ ≤ γ * (packet7C3Parameters (packet7C3SelectedChart P i)).discriminant :=
        mul_le_mul_of_nonneg_left hDet hγ.le
  have hMass β : (∑' r : ℕ, (((g / ((packet7C3Parameters (packet7C3SelectedChart P i)).discriminant :
      ℂ)) ^ (r + 1)) • V 2 (by decide) β ⟨_, hmem⟩ (r + 1)).variation univ) ≠ ⊤ := by
    simpa only [dite_eq_left (by decide : 2 ≤ (2 : ℕ))] using hfinite 2 β
  rw [hν, packet7C3SelectedNativeRatios_zero]
  exact HMass (packet7C3SelectedChart P i) hmem U (fun β a r => V 2 (by decide) β a r) B δ hB hδ
    hCut hVol g hu _ hMass (fun β => by
      simp only [dite_eq_left (by decide : 2 ≤ (2 : ℕ))]) a

end TiltedIsing.Impl.Reference.Packet7R1
