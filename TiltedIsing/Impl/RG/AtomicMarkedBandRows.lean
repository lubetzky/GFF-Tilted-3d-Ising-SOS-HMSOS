-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.AtomicBandRows

/-! # The open producer of the band-restricted atomic rows, stated exactly 

`Packet8AtomicBandRows` is reduced to the selected occurrence expansions on one common
pure-term row `Q` together with the all-shell weighted marked budget of §5.7.1 [`sec:sharp-source-flow`].
Both are bundled as a single witness-carrying statement, since the mass is a property of the
particular rows `L, V` that carry the expansions. -/

@[expose] public section

open Filter MeasureTheory TiltedIsing.Impl.Height TiltedIsing.Impl.Reference
open TiltedIsing.Impl.Reference.Packet7R1 TiltedIsing.Impl.Transfer
open scoped NNReal ContDiff SchwartzMap Topology

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun

local notation "E" => ReferenceSamplingPlane
local notation "Z" => ℤ × ℤ

/-- The producer still owed on the selected density: for every selected density the ordered
lattice and plane marked expansions on a common pure-term row, and the weighted mass of the two
row families with the exact mark-scale convolution budget. Owner of the expansions: 
(`selectedLatticeMarkedExpansion`, `selectedPlaneMarkedExpansion`); owner of the weighted
budget: open, §5.7.1 [`sec:sharp-source-flow`]. -/
def Packet8AtomicMarkedExpansions {F : Family} {hF : Admissible F}
    (P : Packet10SectorLawStoppedProducerInputsForP8 F hF) (C r : ℝ) : Prop :=
  Packet8AtomicEventually P fun A J =>
    ∀ hd : Nonempty (Packet8NativeSelectedDensityAt A.matched
      (packet7C3ReferenceDensityHistory A.trajectory.native J.inverse _
        (packet8_stoppedReference_of_packet5 P).radius_pos J.field_pos) C),
    ∃ (a : ℝ) (K : ℝ≥0) (L : ℕ → Packet9ScalarGroups 1 Z) (V : ℕ → Packet9ScalarGroups 1 E)
      (U : ℕ → Fin 3 → Fin 3 → ℝ × ℝ → ℂ) (Q : ℕ → Fin 3 → Fin 3 → E → ℂ),
      0 < a ∧
      selectedLatticeMarkedExpansion A.trajectory r L Q ∧
      selectedPlaneMarkedExpansion A.trajectory (J.inverse A.trajectory.quarticLimit) r
        (packet9ChiralityTransport A.trajectory.native (Classical.choice hd).c) U V Q ∧
      ∀ j, let s := infraredScale A.trajectory.native.shell j
        (L j).mass a s + (V j).mass a s ≤ ENNReal.ofReal ((K : ℝ) *
          (decay (1/4)^j + ∑ l ∈ Finset.range (j+1), decay (1/4)^(j-l) * decay (1/32)^l))

/-- The marked expansions with their weighted budget give the band-restricted rows. -/
theorem packet8AtomicBandRows_of_markedExpansions {F : Family} {hF : Admissible F}
    {P : Packet10SectorLawStoppedProducerInputsForP8 F hF} {C r : ℝ}
    (hr : 0 < r) (hLattice : Packet8AtomicLattice P)
    (h : Packet8AtomicMarkedExpansions P C r) : Packet8AtomicBandRows P C r := by
  filter_upwards [hLattice, h] with β₀ hL₀ h₀ hbase β hβ hb x y hx hd
  obtain ⟨a, K, L, V, U, Q, ha, hLe, hVe, hmark⟩ := h₀ hbase β hβ hb x y hx hd
  exact packet8BandGroups_of_markedExpansions hr ha (hL₀ hbase β hβ hb x y hx).2.1 hLe hVe K hmark

/-- The corrected atomic conclusion from the tested shell regularity, the lattice reconstruction
and the marked expansions with their weighted budget. -/
theorem packet8AtomicP4_of_markedExpansions {F : Family} {hF : Admissible F}
    {P : Packet10SectorLawStoppedProducerInputsForP8 F hF} {C r : ℝ}
    (hr : 0 < r) (hLattice : Packet8AtomicLattice P) (hShell : Packet8AtomicShell P r)
    (h : Packet8AtomicMarkedExpansions P C r) : Packet8AtomicP4 P C r :=
  packet8AtomicP4_of_bandRows hShell (packet8AtomicBandRows_of_markedExpansions hr hLattice h)

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun

end
