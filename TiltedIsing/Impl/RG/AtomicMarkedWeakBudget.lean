-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.AtomicMarkedBandRows
public import TiltedIsing.Impl.RG.MarkedWeightedBudget

/-! # The marked-expansion producer with the weighted budget of the source 
-/

@[expose] public section

open Filter MeasureTheory TiltedIsing.Impl.Height TiltedIsing.Impl.Reference
open TiltedIsing.Impl.Reference.Packet7R1 TiltedIsing.Impl.Transfer
open scoped NNReal ContDiff SchwartzMap Topology

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun

local notation "E" => ReferenceSamplingPlane
local notation "Z" => ℤ × ℤ

/-- The producer still owed on the selected density, with the `2^{-j/128}` weighted budget of
§5.7.1 [`sec:sharp-source-flow`] in place of the convolution form. -/
def Packet8AtomicMarkedBudget {F : Family} {hF : Admissible F}
    (P : Packet10SectorLawStoppedProducerInputsForP8 F hF) (C r : ℝ) : Prop :=
  Packet8AtomicEventually P fun A J =>
    ∀ hd : Nonempty (Packet8NativeSelectedDensityAt A.matched
      (packet7C3ReferenceDensityHistory A.trajectory.native J.inverse _
        (packet8_stoppedReference_of_packet5 P).radius_pos J.field_pos) C),
    ∃ (a : ℝ) (B : ℝ≥0) (L : ℕ → Packet9ScalarGroups 1 Z) (V : ℕ → Packet9ScalarGroups 1 E)
      (U : ℕ → Fin 3 → Fin 3 → ℝ × ℝ → ℂ) (Q : ℕ → Fin 3 → Fin 3 → E → ℂ),
      0 < a ∧
      selectedLatticeMarkedExpansion A.trajectory r L Q ∧
      selectedPlaneMarkedExpansion A.trajectory (J.inverse A.trajectory.quarticLimit) r
        (packet9ChiralityTransport A.trajectory.native (Classical.choice hd).c) U V Q ∧
      Packet8MarkedWeightedBudget A.trajectory.native.shell a B L V

/-- The expansions with the weighted budget give the band-restricted groups. -/
theorem packet8BandGroups_of_markedBudget
    {F : Family} {β x y : ℝ} {hb : β ∈ (F.D.slice β).betaRange}
    {hx : (x, y) ∈ F.K} {w : LiquidHoneycombWeights} {d : ℝ}
    {T : Packet8NativeTrajectoryAt hb hx w d} {r g a : ℝ} {c : Fin 3 → Bool → ℂ}
    {L : ℕ → Packet9ScalarGroups 1 Z} {V : ℕ → Packet9ScalarGroups 1 E}
    {U : ℕ → Fin 3 → Fin 3 → ℝ × ℝ → ℂ} {Q : ℕ → Fin 3 → Fin 3 → E → ℂ}
    (hr : 0 < r) (ha : 0 < a) (hlat : T.ShellPointwise)
    (hL : selectedLatticeMarkedExpansion T r L Q)
    (hV : selectedPlaneMarkedExpansion T g r c U V Q)
    (B : ℝ≥0) (hmark : Packet8MarkedWeightedBudget T.native.shell a B L V) :
    Packet8BandGroups T r g c := by
  obtain ⟨hsum, hpos, hbase, hid⟩ :=
    selectedPairRowSums_of_markedExpansions T g r c U L V Q hL hV
  exact ⟨a, B, L, V, U, Q, ha, hr, hlat.summable, hsum,
    fun j => ⟨hpos j, hid j, hbase j, hmark j⟩⟩

/-- The convolution-form producer implies the weighted-budget producer. -/
theorem packet8AtomicMarkedBudget_of_markedExpansions {F : Family} {hF : Admissible F}
    {P : Packet10SectorLawStoppedProducerInputsForP8 F hF} {C r : ℝ}
    (h : Packet8AtomicMarkedExpansions P C r) : Packet8AtomicMarkedBudget P C r := by
  filter_upwards [h] with β₀ h₀ hbase β hβ hb x y hx hd
  obtain ⟨a, K, L, V, U, Q, ha, hLe, hVe, hmark⟩ := h₀ hbase β hβ hb x y hx hd
  obtain ⟨B, hB⟩ := Packet8MarkedConvolutionBudget.weighted (L := L) (V := V) (a := a) (K := K)
    (fun j => hmark j)
  exact ⟨a, B, L, V, U, Q, ha, hLe, hVe, hB⟩

/-- The marked expansions with the weighted budget give the band-restricted rows. -/
theorem packet8AtomicBandRows_of_markedBudget {F : Family} {hF : Admissible F}
    {P : Packet10SectorLawStoppedProducerInputsForP8 F hF} {C r : ℝ}
    (hr : 0 < r) (hLattice : Packet8AtomicLattice P)
    (h : Packet8AtomicMarkedBudget P C r) : Packet8AtomicBandRows P C r := by
  filter_upwards [hLattice, h] with β₀ hL₀ h₀ hbase β hβ hb x y hx hd
  obtain ⟨a, B, L, V, U, Q, ha, hLe, hVe, hmark⟩ := h₀ hbase β hβ hb x y hx hd
  exact packet8BandGroups_of_markedBudget hr ha (hL₀ hbase β hβ hb x y hx).2.1 hLe hVe B hmark

/-- The corrected atomic conclusion from the tested shell regularity, the lattice reconstruction
and the marked expansions with the weighted budget. -/
theorem packet8AtomicP4_of_markedBudget {F : Family} {hF : Admissible F}
    {P : Packet10SectorLawStoppedProducerInputsForP8 F hF} {C r : ℝ}
    (hr : 0 < r) (hLattice : Packet8AtomicLattice P) (hShell : Packet8AtomicShell P r)
    (h : Packet8AtomicMarkedBudget P C r) : Packet8AtomicP4 P C r :=
  packet8AtomicP4_of_bandRows hShell (packet8AtomicBandRows_of_markedBudget hr hLattice h)

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun

end
