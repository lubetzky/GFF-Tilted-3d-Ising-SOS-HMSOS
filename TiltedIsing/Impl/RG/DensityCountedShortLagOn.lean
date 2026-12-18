-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.AtomicDensityDefectFromShortLag
public import TiltedIsing.Impl.RG.DensitySelectedCountedPhysicalFlow
import all TiltedIsing.Impl.RG.HeightCovarianceStoppedOn

/-! # The signed short-lag comparison on the counted stopped flow -/

public section

namespace TiltedIsing.Impl.RG.Weak51

open Dimers Filter Finset Lozenge Packet3 Weak51.FiniteWindow.TwoRun
open TiltedIsing.Impl.Reference TiltedIsing.Impl.Reference.Packet7R1

local notation "X" => SourceRGRawSourceSpace

set_option backward.isDefEq.respectTransparency false in
/-- The exact primitive entry identity transports the signed comparison
to the physical memory on the same traced stopped run. -/
theorem packet8_atomicPhysicalShortLagOn_of_countedFlow_and_primitiveComparison
    {F : Family} {hF : Admissible F} (P : Packet10SectorLawStoppedProducerInputsForP8On F hF)
    {κ ρ B Q E : ℝ}
    (hFlow : P188.Along P.hRun.selection fun d T => ∀ r : Fin 3,
      ∃ (κFlow ρFlow : ℝ) (O : CoefficientRgSampledMatchedBulkFlowOutput T.native κFlow ρFlow)
        (S : SourceFlowBlocks (Fin 2 → Fin 2 → ℂ) X) (state free : ℕ → X),
        O.FlowIsCausal ∧ O.initialInteraction = T.compensated ∧
        T.history = O.flow.history ∧ O.dBeta = d ∧
        CoefficientRgPhysicalSourceFlowInputsAt T.native O.toProduction
          (T.sourceField (E := {(0, r)})) (fun _ => 1) κ ρ B Q (19 / 32) S state free ∧
        CoefficientRgPhysicalSourceReadoutInputs T.native O.normalizedShells O.prescribedHistory
          O.initialInteraction T.sourceField (F := {(0, r)}) (fun _ => 1) ∧
        ∀ (e : CoefficientRgEdge), anchor e = 0 → ∀ (a b : Fin 2) {j k : ℕ}, k ≤ j →
          ∀ u v, S.memory j k (fun i l => if (i, l) = (a, b) then 1 else 0) u v =
            (packet8NativeRunYPhysical T).toPrimitive.unitMatrix j k e (u, v) (a, b))
    (hComparison : Packet8AtomicEventuallyOn P (fun {β x y} {_ hx} A J =>
      let T := A.trajectory
      let g := J.inverse T.quarticLimit
      let d := P.nativeScale β ⟨(x, y), hx⟩
      ∀ (r : Fin 3) j k, k ≤ j → 4 * (j - k) < j →
        ∀ (ω : Fin 2) (b : Fin 2 × Fin 2),
        let w := packet7C3Chirality (referenceLatticeOrientedFlavor T.native ω)
        let path := ∑ t ∈ Finset.range (j+1), decay (1 / 4)^(j-t) * decay (1 / 8)^t
        ∀ᶠ L : ℝ in atTop,
          ‖(packet8NativeRunYPhysical T).toPrimitive.unitMatrix j k (0, r) (ω, ω) b -
            (if b = (ω, ω) then nativeBirthColumn T.native g w L j k else 0)‖ ≤
            E * d * path * decay (1 / 4)^(j-k))) :
    Packet8AtomicPhysicalShortLagOn P B Q (19 / 32) E := by
  obtain ⟨cut, hAt⟩ := along_stopped P.hRun hFlow
  unfold Packet8AtomicPhysicalShortLagOn
  unfold Packet8AtomicEventuallyOn at hComparison ⊢
  filter_upwards [eventually_ge_atTop cut, hComparison] with β₀ hCut hComparison
  intro hbase β hβ hb x y hx
  dsimp only
  intro r
  obtain ⟨κFlow, ρFlow, O, S, state, free, hCausal, hInitial, hHistory, hd, hBlocks,
    hReadout, hMemory⟩ := hAt β₀ hCut β hβ hb x y hx r
  refine ⟨κFlow, ρFlow, κ, ρ, O, S, state, free, hCausal, hInitial, hHistory, hd.le, hBlocks,
    hReadout, fun j k hk hlag ω b => ?_⟩
  have hAnchor : anchor ((0, r) : CoefficientRgEdge) = 0 := by
    simp [anchor, firstTreePlanarOccurrence, blackVertex, selectedPatchFourierCoord]
  rw [hMemory (0, r) hAnchor b.1 b.2 hk ω ω]
  exact hComparison hbase β hβ hb x y hx r j k hk hlag ω b

end TiltedIsing.Impl.RG.Weak51
