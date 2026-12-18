-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBPhysicalCausalRows
public import TiltedIsing.Impl.RG.RouteBAllOrderLatticeReadout
public import TiltedIsing.Impl.RG.AtomicNativeBulkResponseOn
public import TiltedIsing.Impl.RG.NativeLatticeTelescope
import TiltedIsing.Impl.RG.RouteBStoppedShellLaws

/-! # Tested physical scalar readout on the stopped Route B trace -/

public section

namespace TiltedIsing.Impl.RG.Weak51

open Filter Packet3 FiniteWindow.TwoRun TiltedIsing.Impl.Height TiltedIsing.Impl.Transfer
open scoped NNReal

local instance packet9RouteBStoppedReadoutOccurrenceOrder : LinearOrder FieldOccurrence :=
  inferInstanceAs (LinearOrder (Fin 4 ×ₗ (ℤ ×ₗ ℤ)))

/-- The running disc and zero-order Wick budget on the stopped picks give the
lattice signed sum of the Route B calibration. The native shell estimate
supplies both shell analyticity and summability against the ordered profiles.
The source rescaling is undone on the same signed rows at every order. -/
theorem packet9RouteBLatticeScalar_hasSum_on_stoppedTrace_of_runningDisc
    {F : Family} {hF : Admissible F} (P : Packet10SectorLawStoppedProducerInputsForP8On F hF)
    (C : JetFlowConstants) {BF M K cPlanar Cp : ℝ} (hM : 0 ≤ M) (hCp : 0 < Cp)
    (hCorrected : Packet8AtomicCorrectedOn P)
    (hCaps : P188.Along P.hRun.selection (fun _ T =>
      T.IsMatched ∧ Packet8SelectedCausalFlowCaps T C BF M K cPlanar Cp))
    (hDisc : P188.Along P.hRun.selection fun _ T =>
      ∃ (R B : ℝ) (r : Finset CoefficientRgEdge → ℝ≥0),
        P8RunningDisc T C.κ C.ρ R B r ∧
        ∀ j E, SourceRGOrdinaryWickWordBudget (sourceRGPairing T.native T.shells j)
          (T.runningSourceInput j E) C.ρ (infraredScale T.native.shell j)
          (T.prescription.normalization j) (r E))
    (hNative : Packet9SelectedNativeSourceShellByEdgeSetOn P) :
    Packet8AtomicEventuallyOn P (fun A _ =>
      ∀ (B₀ : HmsosCanonicalAnalyticBulkResponse)
        (hUV : ∀ E, (B₀.sourceFunctional E).ultraviolet = A.trajectory.uvSource (E := E))
        (hShell : ∀ E j,
          (B₀.sourceFunctional E).scaleTerm j = A.trajectory.shellSource (E := E) j),
      let B := packet8_traced_bulk_of_nativeResponseOn A B₀ hUV hShell
      ∀ (m : ℕ), 3 ≤ m + 1 → ∀ ε R S
        (a : Fin (m + 1) → EdgeSourceProfiles), Packet10UniformAnnularEdgeProfiles ε R S a →
        ∀ (k : ℕ+) (lam : ℝ), 0 < lam → ∀ j : ℕ,
        let test := packet9LatticeProfiles a k
        let Y := (packet8NativeRunYPhysical A.trajectory).routeBAllOrderScale lam
        HasSum (fun e : Fin (m + 1) → CoefficientRgEdge =>
          ((m + 1).factorial : ℂ) * (((lam ^ (m + 1))⁻¹ : ℝ) : ℂ) *
            Y.connectedOutput j (List.ofFn e) 0 Fin.elim0 Fin.elim0 * ∏ i, test i (e i))
          (packet9TaylorPairing (fun e => (B.sourceFunctional e).scaleTerm j) test)) := by
  have hAnalytic : Packet8AtomicEventuallyOn P
      (fun A _ => ∀ j E, AnalyticAt ℂ (A.trajectory.shellSource (E := E) j) 0) := by
    filter_upwards [packet8_routeB_shellLaws_on_stoppedTrace hNative] with β₀ hAt
    intro hbase β hβ hb x y hx
    exact (hAt hbase β hβ hb x y hx).2
  have hRows := packet9RouteBPhysical_signedRows_on_stoppedTrace P C hM hCp
    hCorrected hCaps hDisc hAnalytic
  unfold Packet8AtomicEventuallyOn at hRows ⊢
  filter_upwards [hRows, hNative] with β₀ hRows hNative
  intro hbase β hβ hb x y hx B₀ hUV hShell B m hm ε R S a ha k lam hlam j
  let A := packet10_sectorLawSelection_traced_stoppedTrajectory_provenanceOn F hF
    P.toPacket10SectorLawStoppedProducerInputsOn β₀ hβ hb hx
  have hTelescope := packet9NativeLatticeTestedTelescope_of_sourceShellByEdgeSet B A.trajectory
    (hNative hbase β hβ hb x y hx) ⟨hUV, hShell⟩
  exact packet9RouteBLatticeScalar_hasSum_of_nativeRows A.trajectory B hShell hTelescope
    (packet8NativeRunYPhysical A.trajectory) hm j (hRows hbase β hβ hb x y hx j m) a ha k hlam

end TiltedIsing.Impl.RG.Weak51
end
