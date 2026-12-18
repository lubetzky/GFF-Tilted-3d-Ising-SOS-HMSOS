-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksPencilCoordinates
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksJointRemainder
public import TiltedIsing.Impl.RG.CommonSignedTreeBoundsKernelSinePrefixReserve
public import TiltedIsing.Impl.RG.JetKernelDegreeMultiplier
public import TiltedIsing.Impl.RG.JetKernelInputCompleteness

/-! # Activity-scaled coordinates of the prescribed-history pencil -/

@[expose] public section

namespace TiltedIsing.Impl.RG.Packet3

open Metric
open scoped ENNReal BigOperators

/-- Independent coordinates through (J). The first pair varies the initial endpoint
and one old-unit covariance amplitude per shell. The second pair varies the initial
quartic read by beta, then the masses, slopes, normalized quartic and incoming ratio
at each positive shell. The last scalar varies the supplied outgoing reference ratio.
The initial incoming ratio is fixed to zero. See §5.4.1 [`sec:infrared-scales`]. -/
abbrev Item4Coordinates (J : ℕ) :=
  PrimitivePencilCoordinates J × ((ℂ × (Fin J → JetFlowLocalVector × ℂ)) × ℂ)

/-- A finite history variation, extended by zero beyond the observation. -/
def Item4Coordinates.history {J : ℕ} (x : Item4Coordinates J) :
    ℕ → JetFlowLocalVector × ℂ
  | 0 => ((0, 0, x.2.1.1), 0)
  | k + 1 => if hk : k < J then x.2.1.2 ⟨k, hk⟩ else 0

/-- In the independent chart, the old-unit covariance is an independent
primitive. Varying the incoming ratio changes the field conversion. A physical
dependence of the old-unit covariance on the history enters by composition
with the covariance coordinates. -/
noncomputable def KernelChart.item4Pair (D : KernelChart)
    (h u : ℕ → JetFlowLocalVector × ℂ) (dg : ℕ → JetKernelOneStepPairingData D.p)
    (a : ℕ → ℂ) : ℕ → JetKernelOneStepPairingData D.p
  | 0 => (D.pair (j := 0) (fun i => h i.val)).perturb (dg 0) (a 0)
  | k + 1 =>
    rescalePairing
      ((D.oldUnitPair (j := k + 1) (fun i => h i.val)).perturb (dg (k + 1)) (a (k + 1)))
      (1 + (u (k + 1)).2)

/-- The production integration with separate prepared covariance data.
Each positive shell prepares the previous fixed remainder and the current locals. -/
noncomputable def KernelChart.item4PairedAction (D : KernelChart) (V : JetKernel D.p)
    (u : ℕ → JetFlowLocalVector × ℂ) (g : ℕ → JetKernelOneStepPairingData D.p) :
    ℕ → JetKernel D.p
  | 0 =>
    (jetKernelCanonicalIntegration g).integration 0 (D.input (j := 0) (fun i => u i.val) V)
  | k + 1 =>
    let H : Hist (k + 1) := fun i => u i.val
    let B := D.item4PairedAction V u g k
    (jetKernelCanonicalIntegration g).integration (k + 1) (D.input H (D.next H B))

/-- The untruncated action on the finite joint pencil. -/
noncomputable def KernelChart.item4Action (D : KernelChart)
    (V K : JetKernel D.p) (h : ℕ → JetFlowLocalVector × ℂ)
    (dg : ℕ → JetKernelOneStepPairingData D.p) (J : ℕ) (x : Item4Coordinates J) :
    JetKernel D.p :=
  let u := h + x.history
  D.item4PairedAction (V.add (K.smul x.1.1)) u (D.item4Pair h u dg x.1.covariance) J

/-- The action roots on the same pencil, with the actual ordered addresses. -/
noncomputable def KernelChart.item4Roots (D : KernelChart)
    (V K : JetKernel D.p) (h : ℕ → JetFlowLocalVector × ℂ)
    (dg : ℕ → JetKernelOneStepPairingData D.p) (J : ℕ) (x : Item4Coordinates J) :
    KernelRoots D.p :=
  let u := h + x.history
  D.pairedRootOut (V.add (K.smul x.1.1)) u (D.item4Pair h u dg x.1.covariance) J

/-- The ordered carry, unary and branching addresses are fixed throughout
the independent polydisc. -/
theorem KernelChart.item4Roots_ix (D : KernelChart)
    (V K : JetKernel D.p) (h : ℕ → JetFlowLocalVector × ℂ)
    (dg : ℕ → JetKernelOneStepPairingData D.p) (J : ℕ) (x : Item4Coordinates J) :
    (D.item4Roots V K h dg J x).Ix = ContractIx (ReadyIx J (FullIx J)) :=
  D.pairedRootOut_ix (V.add (K.smul x.1.1)) (h + x.history)
    (D.item4Pair h (h + x.history) dg x.1.covariance) J

/-- The signed births due to the prescribed local and ratio entries. The old-unit
quartic varies by `ζ² dλ + 2 ζ λ dz`. The final field conversion marks each
degree-`2m` output by `-m dz / ζ`. The kinetic insertion and subtraction cancel
in the old-unit input derivative. All later shells propagate the mark through the
fixed trim. See the proof of Theorem 5.17 [`thm:conditional-renormalized-trees`]. -/
noncomputable def KernelChart.item4HistoryMarks (D : KernelChart)
    (V : JetKernel D.p) (h : ℕ → JetFlowLocalVector × ℂ) (k n : ℕ)
    (v : JetFlowLocalVector × ℂ) : MarkedKernelFamily D.p :=
  let H : Hist (k + 1) := fun i => h i.val
  let ζ := 1 + (h (k + 1)).2
  let q := (h (k + 1)).1.2.2
  let R := (D.rootOut V h k).map (D.rem (k + 1))
  let U := D.oldUnitRootInput H (R.insert (D.oldLocal H))
  let oldVariation (i : Bool) :=
    if i then jetLocalQuartic D.p (ζ ^ 2 * v.1.2.2 + 2 * ζ * q * v.2)
    else D.embed (k + 1) ⟨v.1.1, v.1.2.1, 0⟩
  let replace := U.endpointMarkedContract (D.oldUnitPair H) oldVariation
  let O := D.rootOut V h (k + 1)
  let F (i : EndpointMarkStepIx U.Ix Bool ⊕ O.Ix) :=
    match i with
    | .inl a => (replace a).normalize ζ
    | .inr a => (O.term a).degreeMultiply (fun m => -(m : ℂ) * v.2 / ζ)
  D.markedActionSuffix V h (k + 1) F n

/-- The unary and branching propagator marks retain their separate addresses
and ordinary activities, including at the observation shell. -/
noncomputable def KernelChart.item4CovarianceBirth (D : KernelChart)
    (V : JetKernel D.p) (h : ℕ → JetFlowLocalVector × ℂ)
    (dg : ℕ → JetKernelOneStepPairingData D.p) {J : ℕ} (v : Item4Coordinates J) :
    ℕ → MarkedKernelFamily D.p × MarkedKernelFamily D.p
  | 0 => D.firstCovarianceMarkedAction V h (rescalePairing (dg 0) (v.1.covariance 0)) J
  | k + 1 =>
    let n := J - (k + 1)
    let d := rescalePairing (dg (k + 1)) (v.1.covariance (k + 1))
    match D.loc with
    | .taylor => D.taylorCovarianceMarkedAction V h k n d
    | .sine => D.sineCovarianceMarkedAction V h k n d

/-- All signed terms born at one shell. Covariance marks keep their line or
determinant-entry address. The kernel at each address is linear in the direction. -/
noncomputable def KernelChart.item4Birth (D : KernelChart)
    (V K : JetKernel D.p) (h : ℕ → JetFlowLocalVector × ℂ)
    (dg : ℕ → JetKernelOneStepPairingData D.p) {J : ℕ} (v : Item4Coordinates J)
    (k : ℕ) : MarkedKernelFamily D.p :=
  let F := D.item4CovarianceBirth V h dg v k
  let E := match k with
    | 0 => D.endpointMarkedAction V (K.smul v.1.1) h J
    | k + 1 => D.item4HistoryMarks V h k (J - (k + 1)) (v.history (k + 1))
  E.sum (F.1.sum F.2)

/-- Joint signed occurrences, grouped by actual birth shell. -/
noncomputable def KernelChart.item4Marked (D : KernelChart)
    (V K : JetKernel D.p) (h : ℕ → JetFlowLocalVector × ℂ)
    (dg : ℕ → JetKernelOneStepPairingData D.p) {J : ℕ} (v : Item4Coordinates J) :
    MarkedKernelFamily D.p :=
  MarkedKernelFamily.sigma fun k : Fin (J + 1) => D.item4Birth V K h dg v k.val

/-- The activity of a direction at a shell, including the unmarked
siblings for the two covariance channels. -/
noncomputable def item4BirthActivity {J : ℕ} (v : Item4Coordinates J)
    (μ δ ε : ℝ) (η : ℕ → ℝ) : ℕ → ℝ
  | 0 => ‖v.1.1‖ * μ + ‖v.1.covariance 0‖ * η 0 * (δ + δ ^ 2)
  | k + 1 =>
    let u := v.history (k + 1)
    ‖u.1‖ + ε * ‖u.2‖ + ‖v.1.covariance (k + 1)‖ * η (k + 1) * (ε + ε ^ 2)

/-- The fixed remainder plus local readout is the dimensionless output
activity on both charts, including the untrimmed sine slope carry. -/
noncomputable def KernelChart.item4OutputActivity (D : KernelChart)
    (J : ℕ) (κ b : ℝ) (B : JetKernel D.p) : ENNReal :=
  let s := infraredScale D.shell (J + 1)
  wickJoinedNormAt (D.rem (J + 1) B) κ b s +
    ENNReal.ofReal ‖jetFlowLocalEncode (B.localReadout s)‖

/-- The full endpoint variable is represented by the finite kernel space after
multiplication by the ratio of the joined spatial weight to the diameter weight.
Undoing that multiplication recovers its physical interaction kernel. -/
abbrev Item4EndpointCoordinates (p : Fin 2 → ℝ × ℝ)
    (Qin : JetKernelTreeNormParameters) (J : ℕ) :=
  JetKernelFiniteInputSpace p Qin ×
    ((Fin (J + 1) → ℂ) × ((ℂ × (Fin J → JetFlowLocalVector × ℂ)) × ℂ))

/-- Undo the joined-weight reweighting in the endpoint coordinate. -/
noncomputable def Item4EndpointCoordinates.endpoint {p : Fin 2 → ℝ × ℝ}
    {Qin : JetKernelTreeNormParameters} {J : ℕ} (x : Item4EndpointCoordinates p Qin J) :
    JetKernel p :=
  wickJoinedReweight x.1.val (-Qin.κ) Qin.s

/-- Norm of the endpoint component in its joined spatial weight. -/
noncomputable def Item4EndpointCoordinates.endpointNorm {p : Fin 2 → ℝ × ℝ}
    {Qin : JetKernelTreeNormParameters} {J : ℕ} (x : Item4EndpointCoordinates p Qin J) : ℝ :=
  ‖x.1‖

/-- Activity-scaled scalar coordinates of the full pencil. Endpoint motion
is supplied directly by the full kernel coordinate. -/
noncomputable def Item4EndpointCoordinates.pencil {p : Fin 2 → ℝ × ℝ}
    {Qin : JetKernelTreeNormParameters} {J : ℕ} (x : Item4EndpointCoordinates p Qin J)
    (ε : ℝ) (η : ℕ → ℝ) (zRef : ℂ) : Item4Coordinates J :=
  ((1, fun k => x.2.1 k / (η k.val : ℂ)), (((ε : ℂ) • x.2.2.1.1, (ε : ℂ) • x.2.2.1.2),
    (1 + zRef) * x.2.2.2))

end TiltedIsing.Impl.RG.Packet3
