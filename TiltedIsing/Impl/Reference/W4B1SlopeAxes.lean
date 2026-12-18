-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.W4SelectedUVFamilyTransfer
public import TiltedIsing.Impl.Reference.C3SelectedSeedKineticAxes
import Mathlib.Tactic

/-! # Chart-axis kinetic slopes of the pretrim symbol of the selected endpoint

The transfer of `packet7C3Selected_sampledOrdinarySeed_withAllKineticSlopesAndQuartic` from the
sampled seed to `selectedOrdinaryUVEndpoint`, for both flavours and both axes of the physical chart:
a copy of the proof of `selectedOrdinaryUVSeed_withKineticAndQuartic`, which treats only the
second axis of the positive flavour. -/

public section

namespace TiltedIsing.Impl.Reference.Packet7R1

open Filter MeasureTheory Set TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Packet3
open TiltedIsing.Impl.RG.Weak51 TiltedIsing.Impl.Grassmann GMT20Parameters TwoBlock
open scoped ENNReal Topology

/-- On the small members of the selected C.3 restart and for small couplings, the pretrim symbol
of the selected ordinary UV endpoint has, along each axis of the physical chart and for each flavour,
the derivative `-grad` of the native local values in the oriented chirality of the flavour. -/
theorem selectedOrdinaryUVSeed_withAllKineticSlopes
    (support ρ : ℝ) (hsupport : 0 < support) (hρ : 0 < ρ) :
    ∃ S : ℝ, 0 < S ∧ ∀ (W : CoefficientRgCompactLiquidWeightSet) (s : {x : ℝ // 0 < x}) (b : ℝ)
      (P : VacuumPacketOneMember W support s b), s.val ≤ S →
      ∃ R : ℝ, 0 < R ∧
        ∀ i : W.weights × DressedSourceParameter s.val b, ∀ g : ℂ, ‖g‖ ≤ R →
          let G := packet7C3SelectedChart P i
          let Q := packet7C3Parameters G
          let c := packet7InitialRadius G
          let N := packet7C3OrdinaryPhysicalCoefficients G (selectedOrdinaryUVEndpoint P i g)
          ∀ (a : Fin 2) (first : Bool),
            let ω := packet7C3Chirality (referenceLatticeOrientedFlavor G a)
            let grad := (limitLocalValues c (gmt20NativeUVRestart
              Q packet7C3UVProfile c packet7Gaussian g)).grad ω
            HasDerivAt (fun t : ℝ => (o4PretrimEndpoint G N).symbol 1 (jetQuadraticLabels a)
              (fun _ => Q.chart (if first then (t,0) else (0,t))))
              (-(if first then grad.1 else grad.2)) 0 := by
  obtain ⟨S, d, D, hS, hd, hD, H⟩ :=
    packet7C3Selected_sampledOrdinarySeed_withAllKineticSlopesAndQuartic support ρ hsupport hρ
  refine ⟨S, hS, ?_⟩
  intro W s b P hs
  obtain ⟨η, R, C, hη, hR, hC, V, hV, hSeed⟩ := H W s b P hs
  refine ⟨R, hR, ?_⟩
  intro i g hg G Q c N a first ω grad
  obtain ⟨hmem, hG⟩ := hSeed i
  obtain ⟨hfinite, hmain⟩ := hG g hg
  have hpos : Icc (s.val / 2 / Real.sqrt D) (s.val / 2 / Real.sqrt d) ⊆ Ioi 0 := fun _ h =>
    (div_pos (half_pos s.property) (Real.sqrt_pos.mpr hD)).trans_le h.1
  have hOrd := fun f hf α r => selectedOrdinaryUVOrders_eq_of_geometricLimits P i hpos V
    (fun f hf α => hV f hf α) ⟨_, hmem⟩ rfl f hf α r
  have hν := selectedOrdinaryUVEndpoint_eq_of_orders P i g V ⟨_, hmem⟩ hOrd (by
    intro f α
    simpa only using hfinite f α)
  dsimp only at hmain
  have h := hmain.2.2.2 a first
  dsimp only [N, ω, grad, Q, c, G] at h ⊢
  rw [hν]
  exact h

end TiltedIsing.Impl.Reference.Packet7R1
