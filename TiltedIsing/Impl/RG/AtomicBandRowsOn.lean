-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.AtomicCovarianceOnBandRestricted
public import TiltedIsing.Impl.RG.AtomicMarkedBandRows

/-! # Band-restricted rows on the compact stopped trace -/

@[expose] public section

open Filter MeasureTheory TiltedIsing.Impl.Height TiltedIsing.Impl.Reference
open TiltedIsing.Impl.Reference.Packet7R1 TiltedIsing.Impl.Transfer
open scoped NNReal ContDiff SchwartzMap Topology

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun

local notation "E" => ReferenceSamplingPlane
local notation "Z" => ℤ × ℤ

/-- Band-restricted rows on the compact stopped trace and selected density. -/
def Packet8AtomicBandRowsOn {F : Family} {hF : Admissible F}
    (P : Packet10SectorLawStoppedProducerInputsForP8On F hF) (C r : ℝ) : Prop :=
  Packet8AtomicEventuallyOn P fun A J =>
    ∀ hd : Nonempty (Packet8NativeSelectedDensityAt A.matched
      (packet7C3ReferenceDensityHistory A.trajectory.native J.inverse _
        (packet8_stoppedReference_of_packet5On P).radius_pos J.field_pos) C),
    Packet8BandGroups A.trajectory r (J.inverse A.trajectory.quarticLimit)
      (packet9ChiralityTransport A.trajectory.native (Classical.choice hd).c)

/-- Identify the band rows with the anchored plane multiplier on the compact stopped trace. -/
theorem packet8AtomicP4On_of_bandRows {F : Family} {hF : Admissible F}
    {P : Packet10SectorLawStoppedProducerInputsForP8On F hF} {C r : ℝ}
    (hS : Packet8AtomicShellOn P r) (hG : Packet8AtomicBandRowsOn P C r) :
    Packet8AtomicP4On P C r := by
  filter_upwards [hS, hG] with β₀ hS₀ hG₀
  intro hbase densityAt planeAt β hβ hβr x y hx
  let A := packet10_sectorLawSelection_traced_stoppedTrajectory_provenanceOn F hF
    P.toPacket10SectorLawStoppedProducerInputsOn β₀ hβ hβr hx
  let J := packet8AtomicReferenceAtOn P β₀ hbase β hβ hβr x y hx
  let D := A.trajectory.native
  let g := J.inverse A.trajectory.quarticLimit
  let sh := planeAt β hβ hβr x y hx
  let μ := sh.choose
  let f := sh.choose_spec.choose
  obtain ⟨hσ, hf, hlim⟩ := sh.choose_spec.choose_spec
  let : ∀ j a b, SigmaFinite (μ j a b) := hσ
  have hDl := packet8PlaneShellMultiplierLabelled_of_anchored μ f hf
    (D := D) (g := g) (U := packet8NativeBall r) (fun j a b ψ J₁ J₂ ht => by
      rw [packet9PlaneShell_eq_limUnder_fourSource]
      exact (hlim j a b ψ J₁ J₂ ht).limUnder_eq)
  apply packet8TwoDensityShell_of_bandGroups
    (hG₀ hbase β hβ hβr x y hx (densityAt β hβ hβr x y hx))
  refine packet8PlaneShellMultiplier_of_labelledShellLimits
    (hS₀ hbase β hβ hβr x y hx) _ hDl ?_
  rintro j a b J₁ J₂ ⟨ψ, ht⟩
  rw [packet9PlaneShell_eq_limUnder_fourSource, (hlim j a b ψ J₁ J₂ ht).limUnder_eq]
  exact hlim j a b ψ J₁ J₂ ht

/-- The ordered lattice and plane expansions on the compact stopped trace, with their
shared pure-term row and weighted mark-scale convolution budget. -/
def Packet8AtomicMarkedExpansionsOn {F : Family} {hF : Admissible F}
    (P : Packet10SectorLawStoppedProducerInputsForP8On F hF) (C r : ℝ) : Prop :=
  Packet8AtomicEventuallyOn P fun A J =>
    ∀ hd : Nonempty (Packet8NativeSelectedDensityAt A.matched
      (packet7C3ReferenceDensityHistory A.trajectory.native J.inverse _
        (packet8_stoppedReference_of_packet5On P).radius_pos J.field_pos) C),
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
theorem packet8AtomicBandRowsOn_of_markedExpansions {F : Family} {hF : Admissible F}
    {P : Packet10SectorLawStoppedProducerInputsForP8On F hF} {C r : ℝ}
    (hr : 0 < r) (hLattice : Packet8AtomicLatticeOn P)
    (h : Packet8AtomicMarkedExpansionsOn P C r) : Packet8AtomicBandRowsOn P C r := by
  filter_upwards [hLattice, h] with β₀ hL₀ h₀ hbase β hβ hb x y hx hd
  obtain ⟨a, K, L, V, U, Q, ha, hLe, hVe, hmark⟩ := h₀ hbase β hβ hb x y hx hd
  exact packet8BandGroups_of_markedExpansions hr ha (hL₀ hbase β hβ hb x y hx).2.1 hLe hVe K hmark

/-- The corrected atomic conclusion from the tested shell regularity, the lattice reconstruction
and the marked expansions with their weighted budget. -/
theorem packet8AtomicP4On_of_markedExpansions {F : Family} {hF : Admissible F}
    {P : Packet10SectorLawStoppedProducerInputsForP8On F hF} {C r : ℝ}
    (hr : 0 < r) (hLattice : Packet8AtomicLatticeOn P) (hShell : Packet8AtomicShellOn P r)
    (h : Packet8AtomicMarkedExpansionsOn P C r) : Packet8AtomicP4On P C r :=
  packet8AtomicP4On_of_bandRows hShell (packet8AtomicBandRowsOn_of_markedExpansions hr hLattice h)

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun
