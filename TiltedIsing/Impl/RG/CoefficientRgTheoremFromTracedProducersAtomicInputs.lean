-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CoefficientRgTheoremFromTracedProducersRemerged
public import TiltedIsing.Impl.RG.EdgeProfileRepresentation
public import TiltedIsing.Impl.RG.TracedCovarianceColdConstants
public import TiltedIsing.Impl.RG.HeightCovarianceStopped
public import TiltedIsing.Impl.RG.ReferenceTerminalTailClause
import TiltedIsing.Impl.RG.ReferenceTerminalTailSmall

/-! # Separate producer inputs on the selected stopped run -/

@[expose] public section

namespace TiltedIsing.Impl.RG.Weak51

open Dimers Filter Lozenge MeasureTheory
open TiltedIsing.Impl.Height TiltedIsing.Impl.Reference TiltedIsing.Impl.Transfer
open TiltedIsing.Impl.RG.Packet3 TiltedIsing.Impl.RG.Packet3.PhysicalT3Successor
open scoped NNReal ContDiff RealInnerProductSpace SchwartzMap Topology

/-- A pointwise claim on the fixed stopped reference above a family cutoff. -/
def Packet8AtomicOn {F : Family} {hF : Admissible F}
    (P : Packet10SectorLawStoppedProducerInputsForP8 F hF)
    (β₀ : ℝ) (hbase : (packet8_stoppedReference_of_packet5 P).base ≤ β₀)
    (claim : ∀ {β x y : ℝ} {hb : β ∈ (F.D.slice β).betaRange} {hx : (x, y) ∈ F.K}
      (A : Packet10SectorLawTraceAt P.toPacket10SectorLawStoppedProducerInputs hb hx),
      Packet8StoppedReferenceAt A.trajectory.native
        (packet8_stoppedReference_of_packet5 P).ρ (packet8_stoppedReference_of_packet5 P).σ → Prop) :
    Prop :=
  let Q := P.toPacket10SectorLawStoppedProducerInputs
  let R := packet8_stoppedReference_of_packet5 P
  ∀ (β : ℝ)
    (hβ : (packet10_sectorLawSelection_traced_stoppedTrajectory F hF Q β₀).threshold ≤ β)
    (hb : β ∈ (F.D.slice β).betaRange) (x y : ℝ) (hx : (x, y) ∈ F.K),
    claim (packet10_sectorLawSelection_traced_stoppedTrajectory_provenance F hF Q β₀ hβ hb hx)
      (R.referenceAt β₀ hbase β hβ hb x y hx)

/-- Shell regularity on the tested pairs, the output of the eventual four-source adapter. -/
def Packet8AtomicShellRegularity (D : AdaptedInfraredCutoffData) (g r : ℝ) : Prop :=
  ∀ j J₁ J₂, (J₁, J₂) ∈ packet8TestPairs r →
    ∀ᶠ L : ℝ in atTop, ContDiffAt ℂ 2 (fun t : Fin 4 → ℂ =>
      packet8SignedShellScalar D g (packet8FourProfiles J₁ J₂) j L t) 0

/-- Tested UV regularity and labelled UV convergence on the same plane reference. -/
def Packet8AtomicUVTerminal (D : AdaptedInfraredCutoffData) (g r : ℝ) : Prop :=
  ∀ J₁ J₂ : 𝓢(ReferenceSamplingPlane, ℂ), (J₁, J₂) ∈ packet8TestPairs r →
    (∀ᶠ L : ℝ in atTop, ContDiffAt ℂ 2 (fun t : Fin 4 → ℂ =>
      packet8SignedUVScalar D g (packet8FourProfiles J₁ J₂) L t) 0) ∧
    ∀ a b : Bool, Tendsto (fun L : ℝ => gmt20MixedDerivative fun t =>
      packet8SignedUVScalar D g
        (packet8CoupledProfiles (Pi.single a 1) (Pi.single b 1) J₁ J₂) L t) atTop
      (𝓝 (packet9PlaneUVScalar D g
        (packet8CoupledProfiles (Pi.single a 1) (Pi.single b 1) J₁ J₂)))

/-- Restrict the terminal comparison to the ultraviolet estimates on test pairs. -/
theorem packet8AtomicUVTerminal_of_packet9TerminalTailClause
    {D : AdaptedInfraredCutoffData} {g r : ℝ}
    (hTerminal : Packet9TerminalTailClause D g (packet9FourierSupportedPairs r)) :
    Packet8AtomicUVTerminal D g r := by
  intro J₁ J₂ hTest
  have hSupport : (J₁, J₂) ∈ packet9FourierSupportedPairs r :=
    packet8TestPairs_subset_fourierSupportedPairs r hTest
  obtain ⟨⟨_, hUV⟩, hLimits⟩ := hTerminal J₁ J₂ hSupport
  exact ⟨hUV, fun a b => (hLimits a b).2⟩

/-- Labelled shell limit witnesses on one plane reference. -/
def Packet8AtomicAnchored (D : AdaptedInfraredCutoffData) (g r : ℝ)
    (μ : ℕ → Bool → Bool → Measure ReferenceSamplingPlane)
    (f : ℕ → Bool → Bool → ReferenceSamplingPlane → ℂ) : Prop :=
  (∀ j a b, SigmaFinite (μ j a b)) ∧
  (∀ j a b, Integrable (f j a b) (μ j a b)) ∧
  Packet8RemergeAnchoredLimits D g r μ f

/-- Contract the labelled shell functions with the matched density transport. -/
noncomputable def packet8AtomicPlaneRows (D : AdaptedInfraredCutoffData)
    (c : Fin 3 → Fin 2 → ℂ)
    (μ : ℕ → Bool → Bool → Measure ReferenceSamplingPlane)
    (f : ℕ → Bool → Bool → ReferenceSamplingPlane → ℂ)
    (j : ℕ) (i k : Fin 3) (p : ℝ × ℝ) : ℂ :=
  ∑ a, ∑ b, packet9ChiralityTransport D c i a * packet9ChiralityTransport D c k b *
    VectorFourier.fourierIntegral Real.fourierChar (μ j a b)
      (innerₗ ReferenceSamplingPlane) (f j a b) ((2 * Real.pi)⁻¹ • WithLp.toLp 2 ![p.1, p.2])

/-- The large-scale comparison on the actual stopped selection at one cutoff. -/
def Packet10AtomicAnnular {hPrinted : GMT17Printed.GMT17Proposition10Input}
    (hRun : Packet10RemergeStoppedRun hPrinted) : Prop :=
  ∀ (F : Family) (hF : Admissible F), ∃ β₉ : ℝ,
    let Q := packet10_sectorLawSelection_traced_stoppedTrajectory F hF (hRun F hF).choose β₉
    ∀ β (hβ : Q.threshold ≤ β) (hb : β ∈ (F.D.slice β).betaRange)
      (x y : ℝ) (hx : (x, y) ∈ F.K),
      let ν := (Q.select β hβ hb x y hx).val
      ∃ B : CoefficientRgBulkSourceResponseData ν, Packet9AnnularLargeScaleComparisonInput ν B

theorem packet10RemergeAnnular_of_largeScaleComparison
    {hPrinted : GMT17Printed.GMT17Proposition10Input}
    {hRun : Packet10RemergeStoppedRun hPrinted} (hAnnular : Packet10AtomicAnnular hRun) :
    Packet10RemergeAnnular hRun := by
  intro F hF
  obtain ⟨β₉, hAt⟩ := hAnnular F hF
  refine ⟨β₉, fun β hβ hb x y hx => ?_⟩
  obtain ⟨B, hCompare⟩ := hAt β hβ hb x y hx
  exact packet9_annularEdgeSourceCumulantAt_of_largeScaleComparison _ B hCompare

/-- Assemble the shell regularity and the UV terminal limit at the exact tested pairs. -/
theorem packet8RemergeTerminal_of_shellRegularity_and_uvTerminal
    {D : AdaptedInfraredCutoffData} {g r : ℝ}
    (hShell : Packet8AtomicShellRegularity D g r) (hUV : Packet8AtomicUVTerminal D g r) :
    Packet8RemergeTerminal D g r :=
  fun J₁ J₂ hJ => ⟨fun j => hShell j J₁ J₂ hJ, hUV J₁ J₂ hJ⟩

/-- Supply the tested covariance inputs one owner at a time on a common stopped reference.
The profile and row bounds use exactly the density and Fourier witnesses passed to the consumer. -/
theorem packet8RemergeInputs_of_atomic
    {F : Family} {hF : Admissible F} (P : Packet10SectorLawStoppedProducerInputsForP8 F hF)
    {C r β₀ : ℝ} (hC : 0 < C) (hr : 0 < r) (hr₁ : r ≤ 1)
    (hbase : (packet8_stoppedReference_of_packet5 P).base ≤ β₀)
    (hCorrected : ∃ (a c K : P188.Pos) (s : ℝ≥0), 0 < s ∧
      P188.Along P.hRun.selection (fun _ T => P188.Corrected T a c K s))
    (hQuartic : ∃ L : P188.Pos, P188.Along P.hRun.selection
      (fun d T => |T.quarticLimit| ≤ L.val * d))
    (hDensity : Packet8AtomicOn P β₀ hbase fun A J =>
      Nonempty (Packet8NativeSelectedDensityAt A.matched
        (packet7C3ReferenceDensityHistory A.trajectory.native J.inverse _
          (packet8_stoppedReference_of_packet5 P).radius_pos J.field_pos) C))
    (hBulk : Packet8AtomicOn P β₀ hbase fun A _ => Packet8RemergeBulk A)
    (hLattice : Packet8AtomicOn P β₀ hbase fun A _ =>
      A.trajectory.ShellSeries ∧ A.trajectory.ShellPointwise ∧ A.trajectory.UVPointwise)
    (hShell : Packet8AtomicOn P β₀ hbase fun A J =>
      Packet8AtomicShellRegularity A.trajectory.native (J.inverse A.trajectory.quarticLimit) r)
    (hUVTerminal : Packet8AtomicOn P β₀ hbase fun A J =>
      Packet8AtomicUVTerminal A.trajectory.native (J.inverse A.trajectory.quarticLimit) r)
    (hWard : Packet8AtomicOn P β₀ hbase fun A J =>
      Packet8WardMultiplierInputPair A.trajectory.native (J.inverse A.trajectory.quarticLimit) r)
    (hUV : Packet8AtomicOn P β₀ hbase fun A J =>
      Packet8GaussianUVInputMeasured A.trajectory.native →
      (type_of% (packet8UVFinitePeriodPlaneScalar_eq_YCoefficient_divGaussian
        A.trajectory.native)) →
      Packet8UVMultiplierInputPair A.trajectory.native (J.inverse A.trajectory.quarticLimit) r)
    (hAnchored : Packet8AtomicOn P β₀ hbase fun A J =>
      ∃ μ f, Packet8AtomicAnchored A.trajectory.native (J.inverse A.trajectory.quarticLimit) r μ f)
    (hRows : ∀ β hβ hb x y hx,
      let A := packet10_sectorLawSelection_traced_stoppedTrajectory_provenance F hF
        P.toPacket10SectorLawStoppedProducerInputs β₀ hβ hb hx
      let density := Classical.choice (hDensity β hβ hb x y hx)
      let shell := hAnchored β hβ hb x y hx
      Packet8RemergeMarkedRows A.trajectory
        (packet8AtomicPlaneRows A.trajectory.native density.c
          shell.choose shell.choose_spec.choose)) :
    Packet8RemergeInputs P := by
  obtain ⟨m, hm, hWeight⟩ := coefficientRgCompactLiquidWeightSet_edgeWeight_lower
    P.toPacket10SectorLawStoppedProducerInputs.weights
  obtain ⟨a, c, K, s, hs, hCorrected⟩ := hCorrected
  refine ⟨m, C, r, hm, hC, hr, hr₁, a, c, K, s, hs, hCorrected, hQuartic, β₀, hbase, ?_⟩
  intro β hβ hb x y hx
  let Q := P.toPacket10SectorLawStoppedProducerInputs
  let A := packet10_sectorLawSelection_traced_stoppedTrajectory_provenance F hF Q β₀ hβ hb hx
  let density := Classical.choice (hDensity β hβ hb x y hx)
  let shell := hAnchored β hβ hb x y hx
  have hedge := hWeight _ ((Q.pressureChart β A.stopped hb x y hx).weights_mem
    A.point.val A.point.property)
  exact ⟨density, hedge, hBulk β hβ hb x y hx, fun _ => hLattice β hβ hb x y hx,
    packet8RemergeTerminal_of_shellRegularity_and_uvTerminal
      (hShell β hβ hb x y hx) (hUVTerminal β hβ hb x y hx),
    hWard β hβ hb x y hx, hUV β hβ hb x y hx,
    shell.choose, shell.choose_spec.choose, shell.choose_spec.choose_spec.1,
    shell.choose_spec.choose_spec.2.1, shell.choose_spec.choose_spec.2.2,
    hRows β hβ hb x y hx⟩

/-- The mixed-scale profile and reserve at the carrier's chart and post-temperature floor.
The profile query uses the exterior-mass bound and the column and degree scales
of the row-pin scale. -/
def Packet10AtomicExceptional : Prop :=
  ∀ {F : Family} {W : CoefficientRgCompactLiquidWeightSet}
    (S : S8Selection F W) (p : P188.Pos) (N : ℕ)
    (lo : ℝ) (hlo : 0 < lo)
    (C : UVSectionLongNativeFamilyMassInputs S p N lo hlo),
    S.P.C.externalMass ≤ C.extBound →
    ∀ {rate : ℝ}, 0 ≤ rate →
      let Arow := 3 * C.extBound
      let t := 4 * S.ρ * Real.sqrt (S.s.val / 2) * C.extBound
      ∀ᶠ β : ℝ in atTop, ∀ _hβ : β ∈ (F.D.slice β).betaRange,
        ∃ k : ℕ, ∀ Nseed : ℕ, max N k ≤ Nseed →
          ∀ x : S8ReceiverTuple S Nseed β,
            S8ExceptionalReceiverProfile S β Nseed (p.val / 16) Arow t
              (2 * C.legBound * C.Bsite / Arow)
              (coefficientRgMovingScale S.Cd.val S.cd.val β) x ∧
            S8ExceptionalReceiverReserve S β Nseed (p.val / 16) rate x

end TiltedIsing.Impl.RG.Weak51
