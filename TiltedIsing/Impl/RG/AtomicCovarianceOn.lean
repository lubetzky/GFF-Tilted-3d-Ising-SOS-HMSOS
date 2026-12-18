-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CoefficientRgTheoremFromTracedProducersRemergedAtomic
public import TiltedIsing.Impl.RG.HeightCovarianceStoppedOn
import all TiltedIsing.Impl.RG.HeightCovarianceTracedBulk
import all TiltedIsing.Impl.Transfer.HmsosCanonicalLawCumulants
import TiltedIsing.Impl.RG.BulkFirstStepRates
import TiltedIsing.Impl.RG.TracedMultipliers
import Mathlib.Tactic

/-! # Atomic covariance inputs on the compact stopped law -/

@[expose] public section

namespace TiltedIsing.Impl.RG.Weak51

open Dimers Filter Lozenge MeasureTheory
open TiltedIsing.Impl.Height TiltedIsing.Impl.Reference TiltedIsing.Impl.Transfer
open TiltedIsing.Impl.Reference.GMT17Printed TiltedIsing.Impl.Reference.Packet7R1
open TiltedIsing.Impl.RG.Packet3 TiltedIsing.Impl.RG.Packet3.PhysicalT3Successor
open scoped NNReal ContDiff RealInnerProductSpace SchwartzMap Topology

open Set

local instance : LinearOrder FieldOccurrence :=
  inferInstanceAs (LinearOrder (Fin 4 ×ₗ (ℤ ×ₗ ℤ)))

/-- The bulk shell summability and germ identity on the same stopped trajectory. -/
def Packet8RemergeBulkOn {F : Family} {P : Packet10SectorLawStoppedProducerInputsOn F}
    {β x y : ℝ} {hb : β ∈ (F.D.slice β).betaRange} {hx : (x, y) ∈ F.K}
    (A : Packet10SectorLawTraceAtOn P hb hx) : Prop :=
  letI : LinearOrder FieldOccurrence := inferInstanceAs (LinearOrder (Fin 4 ×ₗ (ℤ ×ₗ ℤ)))
  ∃ (shells : SourceRGNormalizedShells) (H : JetKernelPrescribedHistory)
    (V₀ : JetKernel A.trajectory.native.shell.p)
    (K : Finset FieldOccurrence → CoefficientRgFirstStepPlanarMultiIndex → ℂ),
    SourceShellSummabilityStatementAt A.trajectory.native shells H V₀ K ∧
    ∀ E, A.trajectory.sourceLimit (E := E) =ᶠ[𝓝 0]
      coefficientRgProducerSourceLimit A.trajectory.native shells H V₀ K E

/-- Assemble the bulk response on the traced law from summability and
agreement of the source series with the stopped trajectory's germ. -/
private noncomputable def packet8_traced_bulk_of_sourceShellSummabilityOn [LinearOrder FieldOccurrence]
    {F : Family} {P : Packet10SectorLawStoppedProducerInputsOn F}
    {β x y : ℝ} {hb : β ∈ (F.D.slice β).betaRange} {hx : (x, y) ∈ F.K}
    (A : Packet10SectorLawTraceAtOn P hb hx)
    {shells : SourceRGNormalizedShells} {H : JetKernelPrescribedHistory}
    {V₀ : JetKernel A.trajectory.native.shell.p}
    {bulkKernel : Finset FieldOccurrence → CoefficientRgFirstStepPlanarMultiIndex → ℂ}
    (hS : SourceShellSummabilityStatementAt A.trajectory.native shells H V₀ bulkKernel)
    (hSeriesGerm : ∀ E, A.trajectory.sourceLimit (E := E) =ᶠ[𝓝 0]
      coefficientRgProducerSourceLimit A.trajectory.native shells H V₀ bulkKernel E) :
    CoefficientRgBulkSourceResponseData
      ((P.pressureChart β A.stopped hb x y hx).data.law A.point.val A.point.property) := by
  let L := (P.pressureChart β A.stopped hb x y hx).data.law A.point.val A.point.property
  have hcum (m : ℕ) (hm : 1 ≤ m) (e : Fin m → CoefficientRgEdge) :
      (coefficientRgEdgeCumulant L m e : ℂ) =
        coefficientRgProducerResponse A.trajectory.native shells H V₀ bulkKernel m e := by
    let E := coefficientRgEdgeTupleSupport e
    have hg := (A.logMgf E).trans (hSeriesGerm E)
    rw [hmsosCanonicalCumulant_eq_derivative_log_mgf L E hm e
      (mem_coefficientRgEdgeTupleSupport e), ((hg.iteratedFDeriv ℂ m).eq_of_nhds)]
    rfl
  have htrans (m : ℕ) (e : Fin m → CoefficientRgEdge) (d : HexCoord) :
      coefficientRgProducerResponse A.trajectory.native shells H V₀ bulkKernel m
        (fun i => ((e i).1 + d, (e i).2)) =
      coefficientRgProducerResponse A.trajectory.native shells H V₀ bulkKernel m e := by
    by_cases hm : 1 ≤ m
    · rw [← hcum m hm (fun i => ((e i).1 + d, (e i).2)), ← hcum m hm e,
        traced_edgeCumulant_translate]
    · have hm0 : m = 0 := by omega
      subst m
      have he : (fun i : Fin 0 => ((e i).1 + d, (e i).2)) = e := Subsingleton.elim _ _
      rw [he]
  exact Classical.choose (coefficientRgBulkSourceResponseData_of_sourceShellSummability hS L hcum htrans)

/-- Package the coordinates of the chosen analytic witness for the pointwise inputs. -/
noncomputable def packet8AtomicReferenceAtOn {F : Family} {hF : Admissible F}
    (P : Packet10SectorLawStoppedProducerInputsForP8On F hF)
    (β₀ : ℝ) (hbase : (packet8_stoppedReference_of_packet5On P).base ≤ β₀)
    (β : ℝ)
    (hβ : (packet10_sectorLawSelection_traced_stoppedTrajectoryOn F hF
      P.toPacket10SectorLawStoppedProducerInputsOn β₀).threshold ≤ β)
    (hb : β ∈ (F.D.slice β).betaRange) (x y : ℝ) (hx : (x, y) ∈ F.K) :
    let A := packet10_sectorLawSelection_traced_stoppedTrajectory_provenanceOn F hF
      P.toPacket10SectorLawStoppedProducerInputsOn β₀ hβ hb hx
    let R := packet8_stoppedReference_of_packet5On P
    Packet8StoppedReferenceAt A.trajectory.native R.ρ R.σ := by
  let reference := (packet8_stoppedReference_of_packet5On P).referenceAt β₀ hbase β hβ hb x y hx
  obtain ⟨hForward, hInjective, hInverse, hQuartic, hSpec, hField, hReal⟩ :=
    reference.choose_spec.choose_spec
  exact ⟨reference.choose, reference.choose_spec.choose, hForward, hInjective, hInverse,
    hQuartic, hSpec, hField, hReal⟩

/-- A pointwise claim on the fixed stopped reference above a family cutoff. -/
def Packet8AtomicAtOn {F : Family} {hF : Admissible F}
    (P : Packet10SectorLawStoppedProducerInputsForP8On F hF)
    (β₀ : ℝ) (hbase : (packet8_stoppedReference_of_packet5On P).base ≤ β₀)
    (claim : ∀ {β x y : ℝ} {hb : β ∈ (F.D.slice β).betaRange} {hx : (x, y) ∈ F.K}
      (A : Packet10SectorLawTraceAtOn P.toPacket10SectorLawStoppedProducerInputsOn hb hx),
      Packet8StoppedReferenceAt A.trajectory.native
        (packet8_stoppedReference_of_packet5On P).ρ (packet8_stoppedReference_of_packet5On P).σ → Prop) :
    Prop :=
  let Q := P.toPacket10SectorLawStoppedProducerInputsOn
  ∀ (β : ℝ)
    (hβ : (packet10_sectorLawSelection_traced_stoppedTrajectoryOn F hF Q β₀).threshold ≤ β)
    (hb : β ∈ (F.D.slice β).betaRange) (x y : ℝ) (hx : (x, y) ∈ F.K),
    claim (packet10_sectorLawSelection_traced_stoppedTrajectory_provenanceOn F hF Q β₀ hβ hb hx)
      (packet8AtomicReferenceAtOn P β₀ hbase β hβ hb x y hx)

/-- Separate estimates can raise their cutoff while keeping the fixed analytic reference. -/
def Packet8AtomicEventuallyOn {F : Family} {hF : Admissible F}
    (P : Packet10SectorLawStoppedProducerInputsForP8On F hF)
    (claim : ∀ {β x y : ℝ} {hb : β ∈ (F.D.slice β).betaRange} {hx : (x, y) ∈ F.K}
      (A : Packet10SectorLawTraceAtOn P.toPacket10SectorLawStoppedProducerInputsOn hb hx),
      Packet8StoppedReferenceAt A.trajectory.native
        (packet8_stoppedReference_of_packet5On P).ρ (packet8_stoppedReference_of_packet5On P).σ → Prop) :
    Prop :=
  ∀ᶠ β₀ : ℝ in atTop, ∀ hbase, Packet8AtomicAtOn P β₀ hbase (fun A J => claim A J)

/-- The corrected trajectory estimate on the selection. -/
def Packet8AtomicCorrectedOn {F : Family} {hF : Admissible F}
    (P : Packet10SectorLawStoppedProducerInputsForP8On F hF) : Prop :=
  ∃ (a c K : P188.Pos) (s : ℝ≥0), 0 < s ∧
    P188.Along P.hRun.selection (fun _ T => P188.Corrected T a c K s)

/-- The quartic limit bound on that selection. -/
def Packet8AtomicQuarticOn {F : Family} {hF : Admissible F}
    (P : Packet10SectorLawStoppedProducerInputsForP8On F hF) : Prop :=
  ∃ L : P188.Pos, P188.Along P.hRun.selection (fun d T => |T.quarticLimit| ≤ L.val * d)

/-- Take the corrected estimate on the aligned selection. -/
theorem packet8AtomicCorrected_of_packet3EstimateOn
    {F : Family} {hF : Admissible F} {P : Packet10SectorLawStoppedProducerInputsForP8On F hF}
    {c : P188.Pos} {R : ℝ≥0} (h : P188.Packet3Estimate P.hRun.selection c R) :
    Packet8AtomicCorrectedOn P := by
  obtain ⟨a, K, s, _, hs, _, hAt⟩ := h
  exact ⟨a, c, K, s, hs, hAt⟩

/-- Take the quartic limit bound on the aligned selection. -/
theorem packet8AtomicQuartic_of_packet4On
    {F : Family} {hF : Admissible F} {P : Packet10SectorLawStoppedProducerInputsForP8On F hF}
    {κ : P188.Pos} {R : ℝ≥0} (h : P188.Packet4 P.hRun.selection κ R) :
    Packet8AtomicQuarticOn P := by
  obtain ⟨_, _, _, L, hAt⟩ := h.2
  refine ⟨L, ?_⟩
  filter_upwards [hAt] with β hβ
  intro hStop t i sites
  exact (hβ hStop t i sites).2.2.2.2.1

/-- The density transfer with a uniform coupling and density constant. -/
def Packet8AtomicDensityOn {F : Family} {hF : Admissible F}
    (P : Packet10SectorLawStoppedProducerInputsForP8On F hF) (C : ℝ) : Prop :=
  Packet8AtomicEventuallyOn P fun A J =>
    Nonempty (Packet8NativeSelectedDensityAt A.matched
      (packet7C3ReferenceDensityHistory A.trajectory.native J.inverse _
        (packet8_stoppedReference_of_packet5On P).radius_pos J.field_pos) C)

/-- The terminal UV input at the test radius. -/
def Packet8AtomicUVRadiusOn {F : Family} {hF : Admissible F}
    (P : Packet10SectorLawStoppedProducerInputsForP8On F hF) (r : ℝ) : Prop :=
  Packet8AtomicEventuallyOn P fun A J =>
    Packet8AtomicUVTerminal A.trajectory.native (J.inverse A.trajectory.quarticLimit) r

/-- The normalized source-shell summability and germ identification. -/
def Packet8AtomicBulkOn {F : Family} {hF : Admissible F}
    (P : Packet10SectorLawStoppedProducerInputsForP8On F hF) : Prop :=
  Packet8AtomicEventuallyOn P fun A _ => Packet8RemergeBulkOn A

/-- The lattice reconstruction on the stopped run. -/
def Packet8AtomicLatticeOn {F : Family} {hF : Admissible F}
    (P : Packet10SectorLawStoppedProducerInputsForP8On F hF) : Prop :=
  Packet8AtomicEventuallyOn P fun A _ =>
    A.trajectory.ShellSeries ∧ A.trajectory.ShellPointwise ∧ A.trajectory.UVPointwise

/-- The tested four-source shell regularity. -/
def Packet8AtomicShellOn {F : Family} {hF : Admissible F}
    (P : Packet10SectorLawStoppedProducerInputsForP8On F hF) (r : ℝ) : Prop :=
  Packet8AtomicEventuallyOn P fun A J =>
    Packet8AtomicShellRegularity A.trajectory.native (J.inverse A.trajectory.quarticLimit) r

/-- The tested labelled Ward comparison with the stopped plane run. -/
def Packet8AtomicWardOn {F : Family} {hF : Admissible F}
    (P : Packet10SectorLawStoppedProducerInputsForP8On F hF) (r : ℝ) : Prop :=
  Packet8AtomicEventuallyOn P fun A J =>
    Packet8WardMultiplierInputPair A.trajectory.native (J.inverse A.trajectory.quarticLimit) r

/-- The tested UV multiplier after the Gaussian input and the finite-period identity. -/
def Packet8AtomicUVOn {F : Family} {hF : Admissible F}
    (P : Packet10SectorLawStoppedProducerInputsForP8On F hF) (r : ℝ) : Prop :=
  Packet8AtomicEventuallyOn P fun A J =>
    Packet8GaussianUVInputMeasured A.trajectory.native →
    (type_of% (packet8UVFinitePeriodPlaneScalar_eq_YCoefficient_divGaussian
      A.trajectory.native)) →
    Packet8UVMultiplierInputPair A.trajectory.native (J.inverse A.trajectory.quarticLimit) r

/-- The labelled anchored shell limits with integrable densities. -/
def Packet8AtomicPlaneOn {F : Family} {hF : Admissible F}
    (P : Packet10SectorLawStoppedProducerInputsForP8On F hF) (r : ℝ) : Prop :=
  Packet8AtomicEventuallyOn P fun A J =>
    ∃ μ f, Packet8AtomicAnchored A.trajectory.native (J.inverse A.trajectory.quarticLimit) r μ f

/-- The rowwise comparison to the plane contracted with the chosen density transport. -/
def Packet8AtomicRowsOn {F : Family} {hF : Admissible F}
    (P : Packet10SectorLawStoppedProducerInputsForP8On F hF) (C r : ℝ) : Prop :=
  ∀ᶠ β₀ : ℝ in atTop, ∀ hbase : (packet8_stoppedReference_of_packet5On P).base ≤ β₀,
    ∀ (densityAt : Packet8AtomicAtOn P β₀ hbase fun A J =>
      Nonempty (Packet8NativeSelectedDensityAt A.matched
        (packet7C3ReferenceDensityHistory A.trajectory.native J.inverse _
          (packet8_stoppedReference_of_packet5On P).radius_pos J.field_pos) C))
      (planeAt : Packet8AtomicAtOn P β₀ hbase fun A J =>
        ∃ μ f, Packet8AtomicAnchored A.trajectory.native (J.inverse A.trajectory.quarticLimit) r μ f),
      ∀ β hβ hb x y hx,
        let A := packet10_sectorLawSelection_traced_stoppedTrajectory_provenanceOn F hF
          P.toPacket10SectorLawStoppedProducerInputsOn β₀ hβ hb hx
        let density := Classical.choice (densityAt β hβ hb x y hx)
        let shell := planeAt β hβ hb x y hx
        Packet8RemergeMarkedRows A.trajectory
          (packet8AtomicPlaneRows A.trajectory.native density.c
            shell.choose shell.choose_spec.choose)

theorem packet8NativeInputsForP8On_of_atomicEventually
    {F : Family} {hF : Admissible F} (P : Packet10SectorLawStoppedProducerInputsForP8On F hF)
    {C r : ℝ} (hC : 0 < C) (hr : 0 < r) (hr₁ : r ≤ 1)
    (hCorrected : Packet8AtomicCorrectedOn P) (hQuartic : Packet8AtomicQuarticOn P)
    (hDensity : Packet8AtomicDensityOn P C) (hBulk : Packet8AtomicBulkOn P)
    (hLattice : Packet8AtomicLatticeOn P) (hShell : Packet8AtomicShellOn P r)
    (hUVTerminal : Packet8AtomicUVRadiusOn P r) (hWard : Packet8AtomicWardOn P r)
    (hUV : Packet8AtomicUVOn P r) (hPlane : Packet8AtomicPlaneOn P r)
    (hRows : Packet8AtomicRowsOn P C r) :
    Packet8NativeInputsForP8On P := by
  let Q := P.toPacket10SectorLawStoppedProducerInputsOn
  let R := packet8_stoppedReference_of_packet5On P
  obtain ⟨m, hm, hWeight⟩ := coefficientRgCompactLiquidWeightSet_edgeWeight_lower Q.weights
  obtain ⟨a, c, K, s, hs, hCorr⟩ := hCorrected
  obtain ⟨δ, βdisc, hδ, hDisc⟩ := P.discriminant_floor
  obtain ⟨B, q, hq, hScale⟩ := P.nativeScale_decay
  have hDecay : Tendsto (coefficientRgMovingScale B q) atTop (𝓝 0) :=
    firstBulkRate_tendsto_zero B q hq
  have hSmall : ∀ᶠ β : ℝ in atTop, C * coefficientRgMovingScale B q β < δ :=
    (tendsto_order.1 (by simpa using hDecay.const_mul C)).2 δ hδ
  obtain ⟨βcold, hCold⟩ := eventually_atTop.mp (hScale.and hSmall)
  have hTogether := (eventually_ge_atTop (max R.base (max βdisc βcold))).and
    (hDensity.and (hBulk.and (hLattice.and (hShell.and (hUVTerminal.and
      (hWard.and (hUV.and (hPlane.and hRows))))))))
  obtain ⟨β₀, hβ₀, hD, hB, hL, hS, hT, hW, hU, hP, hR⟩ := hTogether.exists
  have hbase : R.base ≤ β₀ := (le_max_left _ _).trans hβ₀
  refine ⟨m, C, r, hm, hC, hr, hr₁, a, c, K, s, hs, hCorr, hQuartic, β₀, hbase, ?_⟩
  intro β hβ hb x y hx
  let A := packet10_sectorLawSelection_traced_stoppedTrajectory_provenanceOn F hF Q β₀ hβ hb hx
  let J := packet8AtomicReferenceAtOn P β₀ hbase β hβ hb x y hx
  let D := A.trajectory.native
  let g := J.inverse A.trajectory.quarticLimit
  let density := Classical.choice (hD hbase β hβ hb x y hx)
  let shell := hP hbase β hβ hb x y hx
  let μ := shell.choose
  let f := shell.choose_spec.choose
  obtain ⟨hσ, hf, hlimit⟩ := shell.choose_spec.choose_spec
  let : ∀ j a b, SigmaFinite (μ j a b) := hσ
  have hedge := hWeight _ ((Q.pressureChart β A.stopped hb x y hx).weights_mem
    A.point.val A.point.property)
  obtain ⟨_, _, _, _, hSum, hGerm⟩ := hB hbase β hβ hb x y hx
  let bulk := packet8_traced_bulk_of_sourceShellSummabilityOn A hSum hGerm
  have hTerminal := packet8RemergeTerminal_of_shellRegularity_and_uvTerminal
    (hS hbase β hβ hb x y hx) (hT hbase β hβ hb x y hx)
  have hTail : Packet8ReferenceTerminalTailClause D g (packet8TestPairs r) := by
    intro J₁ J₂ htest
    obtain ⟨hShell₁, hUV₁, hLimitUV⟩ := hTerminal J₁ J₂ htest
    obtain ⟨ψ, hψ⟩ := htest
    refine ⟨⟨hShell₁, hUV₁⟩, fun a b => ⟨fun j => ?_, hLimitUV a b⟩⟩
    rw [packet9PlaneShell_eq_limUnder_fourSource]
    exact tendsto_nhds_limUnder ⟨_, hlimit j a b ψ J₁ J₂ hψ⟩
  have hβDisc : (packet10_sectorLawSelection_traced_stoppedTrajectoryOn F hF Q βdisc).threshold ≤ β :=
    (max_le_max le_rfl ((le_max_left _ _).trans ((le_max_right _ _).trans hβ₀))).trans hβ
  have hβCold : βcold ≤ β :=
    (le_max_right _ _).trans ((le_max_right _ _).trans (hβ₀.trans ((le_max_right _ _).trans hβ)))
  obtain ⟨hScaleβ, hSmallβ⟩ := hCold β hβCold
  have hCouplingSmall : |g| < 4 * Real.pi * (packet7C3Parameters D).discriminant :=
    ((density.coupling_small.trans (mul_le_mul_of_nonneg_left
      (hScaleβ ⟨(x, y), hx⟩) hC.le)).trans_lt hSmallβ).trans_le (hDisc β hβDisc hb x y hx)
  have hBilinear := packet8PlaneRunBilinearFor_of_clause hTail
  have hWardField := packet8WardMultiplierInput_of_pairs_clause
    (abs_tau_lt_one _ hCouplingSmall) hBilinear (hW hbase β hβ hb x y hx)
  have hUVField (hGaussian : Packet8GaussianUVInputMeasured D) :=
    packet8UVMultiplierInput_of_pairs_clause hBilinear
      (hU hbase β hβ hb x y hx hGaussian
        (packet8UVFinitePeriodPlaneScalar_eq_YCoefficient_divGaussian D))
  have hSpatial j a b ψ J₁ J₂ ht := (hlimit j a b ψ J₁ J₂ ht).limUnder_eq
  have hDl := packet8PlaneShellMultiplierLabelled_of_anchored μ f hf
    (D := D) (g := g) (U := packet8NativeBall r) (fun j a b ψ J₁ J₂ ht => by
      rw [packet9PlaneShell_eq_limUnder_fourSource]
      exact hSpatial j a b ψ J₁ J₂ ht)
  let transport := packet9ChiralityTransport D density.c
  have hPlane := packet8PlaneShellMultiplier_of_labelledShellLimits
    (fun j J₁ J₂ ht => (hTerminal J₁ J₂ ht).1 j) transport hDl (by
      rintro j a b J₁ J₂ ⟨ψ, ht⟩
      rw [packet9PlaneShell_eq_limUnder_fourSource, hSpatial j a b ψ J₁ J₂ ht]
      exact hlimit j a b ψ J₁ J₂ ht)
  obtain ⟨a₀, B₀, b₀, L₀, ν, G, ha₀, hB₀, hb₀, hG, hWL, hWC, hMass, hRow⟩ :=
    hR hbase (hD hbase) (hP hbase) β hβ hb x y hx
  let plane := packet8AtomicPlaneRows D density.c μ f
  have hMarked := packet8TwoDensityShell_of_rowwiseConnectingMass A.trajectory r plane
    ha₀ hB₀ hb₀ L₀ ν G hG hWL hWC hMass hRow
  exact ⟨⟨density, hedge, bulk, fun _ => hL hbase β hβ hb x y hx,
    hWardField, hUVField, plane, hPlane, hMarked⟩⟩

end TiltedIsing.Impl.RG.Weak51
