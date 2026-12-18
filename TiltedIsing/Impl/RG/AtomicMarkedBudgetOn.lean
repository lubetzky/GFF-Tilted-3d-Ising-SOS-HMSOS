-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.AtomicBandRowsOn
public import TiltedIsing.Impl.RG.AtomicMarkedWeakBudget

/-! # Weighted marked budget on the compact stopped trace -/

@[expose] public section

open Filter MeasureTheory TiltedIsing.Impl.Height TiltedIsing.Impl.Reference
open TiltedIsing.Impl.Reference.Packet7R1 TiltedIsing.Impl.Transfer
open scoped NNReal ContDiff SchwartzMap Topology

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun

local notation "E" => ReferenceSamplingPlane
local notation "Z" => ℤ × ℤ

/-- The ordered lattice and plane expansions at the selected density on the compact
stopped trace, with the `2^{-j/128}` weighted budget of §5.7.1 [`sec:sharp-source-flow`]. -/
def Packet8AtomicMarkedBudgetOn {F : Family} {hF : Admissible F}
    (P : Packet10SectorLawStoppedProducerInputsForP8On F hF) (C r : ℝ) : Prop :=
  Packet8AtomicEventuallyOn P fun A J =>
    ∀ hd : Nonempty (Packet8NativeSelectedDensityAt A.matched
      (packet7C3ReferenceDensityHistory A.trajectory.native J.inverse _
        (packet8_stoppedReference_of_packet5On P).radius_pos J.field_pos) C),
    ∃ (a : ℝ) (B : ℝ≥0) (L : ℕ → Packet9ScalarGroups 1 Z) (V : ℕ → Packet9ScalarGroups 1 E)
      (U : ℕ → Fin 3 → Fin 3 → ℝ × ℝ → ℂ) (Q : ℕ → Fin 3 → Fin 3 → E → ℂ),
      0 < a ∧
      selectedLatticeMarkedExpansion A.trajectory r L Q ∧
      selectedPlaneMarkedExpansion A.trajectory (J.inverse A.trajectory.quarticLimit) r
        (packet9ChiralityTransport A.trajectory.native (Classical.choice hd).c) U V Q ∧
      Packet8MarkedWeightedBudget A.trajectory.native.shell a B L V

/-- The marked expansions with the weighted budget give the band-restricted rows. -/
theorem packet8AtomicBandRowsOn_of_markedBudget {F : Family} {hF : Admissible F}
    {P : Packet10SectorLawStoppedProducerInputsForP8On F hF} {C r : ℝ}
    (hr : 0 < r) (hLattice : Packet8AtomicLatticeOn P)
    (h : Packet8AtomicMarkedBudgetOn P C r) : Packet8AtomicBandRowsOn P C r := by
  filter_upwards [hLattice, h] with β₀ hL₀ h₀ hbase β hβ hb x y hx hd
  obtain ⟨a, B, L, V, U, Q, ha, hLe, hVe, hmark⟩ := h₀ hbase β hβ hb x y hx hd
  exact packet8BandGroups_of_markedBudget hr ha (hL₀ hbase β hβ hb x y hx).2.1 hLe hVe B hmark

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun
