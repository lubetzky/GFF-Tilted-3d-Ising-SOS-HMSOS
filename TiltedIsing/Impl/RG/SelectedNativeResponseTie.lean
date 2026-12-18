-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.AtomicNativeBulkResponseOn
public import TiltedIsing.Impl.RG.LatticeTelescope
public import TiltedIsing.Impl.RG.StatementCards
import Mathlib.Tactic

/-! # The native bulk response tie on the selected stopped trace

The analytic response and its UV and shell identities are the prepared 
native response input. This bridge retains those identities on the coefficient
response record constructed for the same selected law and trace.
-/

@[expose] public section

namespace TiltedIsing.Impl.RG.Weak51

open Dimers Filter Lozenge Transfer
open TiltedIsing.Impl.Height
open scoped Topology

/-- Keep the native response tied to the selected stopped trajectory.
The UV and shell identities are those of the prepared analytic response on
that trace (Theorem 5.34 [`thm:bulk-source-functional`]). -/
theorem packet9SelectedResponseProducerOn_of_preparedTerms
    {F : Family} {hF : Admissible F}
    (P : Packet10SectorLawStoppedProducerInputsForP8On F hF)
    (hPrepared : Packet8AtomicEventuallyOn P (fun A _ =>
      ∃ R : HmsosCanonicalAnalyticBulkResponse,
        (∀ E, (R.sourceFunctional E).ultraviolet = A.trajectory.uvSource (E := E)) ∧
        ∀ E j, (R.sourceFunctional E).scaleTerm j = A.trajectory.shellSource (E := E) j)) :
    Packet8AtomicEventuallyOn P (fun A _ =>
      ∃ B : CoefficientRgBulkSourceResponseData
        ((P.pressureChart _ A.stopped _ _ _ _).data.law A.point.val A.point.property),
        Packet9ResponseIsProducer B
          (fun E => A.trajectory.uvSource (E := E))
          (fun E j => A.trajectory.shellSource (E := E) j)) := by
  filter_upwards [hPrepared] with β₀ hAt
  intro hbase β hβ hb x y hx
  let A := packet10_sectorLawSelection_traced_stoppedTrajectory_provenanceOn F hF
    P.toPacket10SectorLawStoppedProducerInputsOn β₀ hβ hb hx
  obtain ⟨R, hUV, hShell⟩ := hAt hbase β hβ hb x y hx
  let B := packet8_traced_bulk_of_nativeResponseOn A R hUV hShell
  refine ⟨B, ?_⟩
  constructor
  · intro E
    change (R.sourceFunctional E).ultraviolet = A.trajectory.uvSource (E := E)
    exact hUV E
  · intro E j
    change (R.sourceFunctional E).scaleTerm j = A.trajectory.shellSource (E := E) j
    exact hShell E j

/-- The exact missing physical Taylor input on a selected trace, with the
cutoff data fixed to its native chart. It retains the support-dependent
positive radii, analytic UV and shell germs, all-order spatial bounds, and
the sharper two-source shell convolution bound (the proof of Proposition 5.50 [`thm:sharp-source-flow`]).
This is an input contract; this file has no producer theorem for it. -/
def Packet9SelectedPhysicalTaylorInput [LinearOrder FieldOccurrence]
    {F : Family} {P : Packet10SectorLawStoppedProducerInputsOn F}
    {β x y : ℝ} {hb : β ∈ (F.D.slice β).betaRange} {hx : (x, y) ∈ F.K}
    (A : Packet10SectorLawTraceAtOn P hb hx)
    (shells : SourceRGNormalizedShells) (H : JetKernelPrescribedHistory)
    (V₀ : JetKernel A.trajectory.native.shell.p)
    (bulkKernel : Finset FieldOccurrence → CoefficientRgFirstStepPlanarMultiIndex → ℂ)
    (C c r₀ : ℝ) : Prop :=
  CoefficientRgSourceShellPhysicalTaylorOn A.trajectory.native shells H V₀
    bulkKernel C c (fun _ => r₀)

end TiltedIsing.Impl.RG.Weak51
