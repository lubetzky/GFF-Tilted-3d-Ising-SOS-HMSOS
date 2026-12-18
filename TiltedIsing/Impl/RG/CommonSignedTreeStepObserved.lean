-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeKernelLimit
public import TiltedIsing.Impl.RG.CommonSignedTreeKernelMarks
public import TiltedIsing.Impl.RG.CommonSignedTreeKernelTorus
public import TiltedIsing.Impl.RG.CommonSignedTreeStepLaws
public import TiltedIsing.Impl.RG.CommonSignedTreeStepNormalization
public import TiltedIsing.Impl.RG.CommonSignedTreeStepShell

/-! # Observables of the finite signed shell step -/

public section

namespace TiltedIsing.Impl.RG.Packet3

/-- See the proof of Theorem 5.17 [`thm:conditional-renormalized-trees`]. Remove the kinetic jet from the old-unit interaction,
using the incoming normalization increment from its history. The separately
supplied endpoint is already normalized and is excluded from `full`.
Return the unprescribed output, its subtracted symbol, its two local
readouts, and the quartic increment before prescribing the next locals.
This is a finite full-output-slope readout.
The normalizations differ when the physical jet has a residual component parallel to the
kinetic jet and agree at shell zero, where the incoming ratio is definitionally zero.
See §5.4.1 [`sec:infrared-scales`]; Lemma 5.22 [`lem:reference-history-derivatives`]. -/
@[expose] noncomputable def observedStep {E : Type} (D : Data E) {j : ℕ}
    (h : ConditionalRenormalizedTreesHistoryCoordinates j)
    (full kinetic endpoint : SourceRGRawKernel) (F : LatticeWindow)
    (P : (k : ℕ) → Finset (RGAnchoredPositionTuple k)) (u : ℂˣ) :=
  let c := h (Fin.last j)
  let O := D.finiteLatticeStep j h (1 + c.2) (sourceRGRawSub full kinetic) endpoint F
  let W := O.symbol P
  let l := W 4 id 0
  let z := outputKinetic W (u : ℂ)
  let R := fun n (a : Fin n → Fin 4) => D.loc.remainder (m := 0) a (W n a)
  (O, R, l, z, quarticIncrement l z c.1.2.2)

/-- Initial specialization of the finite full-output-slope readout. The old-unit
interaction is the selected initial kernel. The outgoing readout uses the full slope.
The normalizations differ when the physical jet has a residual component parallel to the
kinetic jet and agree at shell zero, where the incoming ratio is definitionally zero.
See §5.4.1 [`sec:infrared-scales`]; Lemma 5.22 [`lem:reference-history-derivatives`]. -/
@[expose] noncomputable def observedInitialStep {E : Type} (D : Data E) (e : E)
    (locals : JetFlowLocalVector) (kinetic endpoint : SourceRGRawKernel)
    (F : LatticeWindow) (P : (k : ℕ) → Finset (RGAnchoredPositionTuple k)) (u : ℂˣ) :=
  observedStep D (fun _ : Fin 1 => (locals, 0)) (D.initial e) kinetic endpoint F P u

end TiltedIsing.Impl.RG.Packet3

