-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CoefficientRgTheoremFromTracedProducersAtomicOmission
public import TiltedIsing.Impl.RG.CoefficientRgTheoremFromTracedProducersRemerged
import all TiltedIsing.Impl.RG.CoefficientRgTheoremFromTracedProducersRemerged
import TiltedIsing.Impl.RG.GaussianUVYNativeCharacterComposition
import TiltedIsing.Impl.RG.SectorLawTracedCutoff
import TiltedIsing.Impl.RG.RouteDSelectedDiagonalMass
import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorUVSectionFinalAssemblyFromInputs

/-! # Route D with separate inputs on the stopped trajectory -/

@[expose] public section

namespace TiltedIsing.Impl.RG.Weak51

open Dimers Filter Lozenge MeasureTheory
open TiltedIsing.Impl.Height TiltedIsing.Impl.Reference TiltedIsing.Impl.Transfer
open TiltedIsing.Impl.Reference.GMT17Printed TiltedIsing.Impl.Reference.Packet7R1
open TiltedIsing.Impl.RG.Packet3 TiltedIsing.Impl.RG.Packet3.PhysicalT3Successor
open scoped NNReal ContDiff RealInnerProductSpace SchwartzMap Topology

/-- The stopped reference selected by the three cap conditions in the stopped producer. -/
noncomputable def packet10AtomicReference {hPrinted : GMT17Proposition10Input}
    (hRun : Packet10RemergeStoppedRun hPrinted) (F : Family) (hF : Admissible F) :
    Packet10SectorLawStoppedProducerInputsForP8 F hF :=
  let H := hRun F hF
  Packet10SectorLawStoppedProducerInputsForP8.of_alignment_of_proposition10 H.choose
    H.choose_spec.choose hPrinted H.choose_spec.choose_spec.1

/-- A family producer on the GMT17 Proposition 10 reference with both additional estimates
available on the member which determines that reference. -/
def Packet8AtomicSupply {hPrinted : GMT17Proposition10Input}
    (hRun : Packet10RemergeStoppedRun hPrinted)
    (claim : ∀ {F : Family} {hF : Admissible F},
      Packet10SectorLawStoppedProducerInputsForP8 F hF → Prop) : Prop :=
  ∀ F hF,
    let H := hRun F hF
    let A := H.choose_spec.choose
    let hCap := H.choose_spec.choose_spec
    (type_of% ((packet7C3NativeOneSourceComplexDisc_of_proposition10
      A.support.val A.support.property hPrinted).choose_spec.2 A.selection.P hCap.2.1)) →
    (type_of% ((packet7W4_centeredPairMassLimit_of_proposition10_and_seedData
      A.support.val A.support.property hPrinted).choose_spec.2 A.selection.P hCap.2.2)) →
    claim (packet10AtomicReference hRun F hF)

/-- Supply both results from the caps on the selected member. -/
theorem packet8AtomicSupply_at {hPrinted : GMT17Proposition10Input}
    {hRun : Packet10RemergeStoppedRun hPrinted}
    {claim : ∀ {F : Family} {hF : Admissible F},
      Packet10SectorLawStoppedProducerInputsForP8 F hF → Prop}
    (h : Packet8AtomicSupply hRun claim) (F : Family) (hF : Admissible F) :
    claim (packet10AtomicReference hRun F hF) := by
  let H := hRun F hF
  let A := H.choose_spec.choose
  let hCap := H.choose_spec.choose_spec
  exact h F hF
    ((packet7C3NativeOneSourceComplexDisc_of_proposition10 A.support.val A.support.property
      hPrinted).choose_spec.2 A.selection.P hCap.2.1)
    ((packet7W4_centeredPairMassLimit_of_proposition10_and_seedData A.support.val A.support.property
      hPrinted).choose_spec.2 A.selection.P hCap.2.2)

/-- A positive radius bound chosen before the test radius. -/
def Packet8AtomicRadius (claim : ℝ → Prop) : Prop :=
  ∃ cap : ℝ, 0 < cap ∧ ∀ r, 0 < r → r ≤ cap → claim r

/-- Separate estimates can raise their cutoff while keeping the fixed analytic reference. -/
def Packet8AtomicEventually {F : Family} {hF : Admissible F}
    (P : Packet10SectorLawStoppedProducerInputsForP8 F hF)
    (claim : ∀ {β x y : ℝ} {hb : β ∈ (F.D.slice β).betaRange} {hx : (x, y) ∈ F.K}
      (A : Packet10SectorLawTraceAt P.toPacket10SectorLawStoppedProducerInputs hb hx),
      Packet8StoppedReferenceAt A.trajectory.native
        (packet8_stoppedReference_of_packet5 P).ρ (packet8_stoppedReference_of_packet5 P).σ → Prop) :
    Prop :=
  ∀ᶠ β₀ : ℝ in atTop, ∀ hbase, Packet8AtomicOn P β₀ hbase (fun A J => claim A J)

/-- The corrected trajectory estimate on the selection. -/
def Packet8AtomicCorrected {F : Family} {hF : Admissible F}
    (P : Packet10SectorLawStoppedProducerInputsForP8 F hF) : Prop :=
  ∃ (a c K : P188.Pos) (s : ℝ≥0), 0 < s ∧
    P188.Along P.hRun.selection (fun _ T => P188.Corrected T a c K s)

/-- The quartic limit bound on that selection. -/
def Packet8AtomicQuartic {F : Family} {hF : Admissible F}
    (P : Packet10SectorLawStoppedProducerInputsForP8 F hF) : Prop :=
  ∃ L : P188.Pos, P188.Along P.hRun.selection (fun d T => |T.quarticLimit| ≤ L.val * d)

/-- Take the corrected estimate on the aligned selection. -/
theorem packet8AtomicCorrected_of_packet3Estimate
    {F : Family} {hF : Admissible F} {P : Packet10SectorLawStoppedProducerInputsForP8 F hF}
    {c : P188.Pos} {R : ℝ≥0} (h : P188.Packet3Estimate P.hRun.selection c R) :
    Packet8AtomicCorrected P := by
  obtain ⟨a, K, s, _, hs, _, hAt⟩ := h
  exact ⟨a, c, K, s, hs, hAt⟩

/-- Take the quartic limit bound on the aligned selection. -/
theorem packet8AtomicQuartic_of_packet4
    {F : Family} {hF : Admissible F} {P : Packet10SectorLawStoppedProducerInputsForP8 F hF}
    {κ : P188.Pos} {R : ℝ≥0} (h : P188.Packet4 P.hRun.selection κ R) :
    Packet8AtomicQuartic P := by
  obtain ⟨_, _, _, L, hAt⟩ := h.2
  refine ⟨L, ?_⟩
  filter_upwards [hAt] with β hβ
  intro hStop t i sites
  exact (hβ hStop t i sites).2.2.2.2.1

/-- The density transfer with a uniform coupling and density constant. -/
def Packet8AtomicDensity {F : Family} {hF : Admissible F}
    (P : Packet10SectorLawStoppedProducerInputsForP8 F hF) (C : ℝ) : Prop :=
  Packet8AtomicEventually P fun A J =>
    Nonempty (Packet8NativeSelectedDensityAt A.matched
      (packet7C3ReferenceDensityHistory A.trajectory.native J.inverse _
        (packet8_stoppedReference_of_packet5 P).radius_pos J.field_pos) C)

/-- The terminal UV input at the test radius. -/
def Packet8AtomicUVRadius {F : Family} {hF : Admissible F}
    (P : Packet10SectorLawStoppedProducerInputsForP8 F hF) (r : ℝ) : Prop :=
  Packet8AtomicEventually P fun A J =>
    Packet8AtomicUVTerminal A.trajectory.native (J.inverse A.trajectory.quarticLimit) r

/-- The normalized source-shell summability and germ identification. -/
def Packet8AtomicBulk {F : Family} {hF : Admissible F}
    (P : Packet10SectorLawStoppedProducerInputsForP8 F hF) : Prop :=
  Packet8AtomicEventually P fun A _ => Packet8RemergeBulk A

/-- The lattice reconstruction on the stopped run. -/
def Packet8AtomicLattice {F : Family} {hF : Admissible F}
    (P : Packet10SectorLawStoppedProducerInputsForP8 F hF) : Prop :=
  Packet8AtomicEventually P fun A _ =>
    A.trajectory.ShellSeries ∧ A.trajectory.ShellPointwise ∧ A.trajectory.UVPointwise

/-- The tested four-source shell regularity. -/
def Packet8AtomicShell {F : Family} {hF : Admissible F}
    (P : Packet10SectorLawStoppedProducerInputsForP8 F hF) (r : ℝ) : Prop :=
  Packet8AtomicEventually P fun A J =>
    Packet8AtomicShellRegularity A.trajectory.native (J.inverse A.trajectory.quarticLimit) r

/-- The tested labelled Ward comparison with the stopped plane run. -/
def Packet8AtomicWard {F : Family} {hF : Admissible F}
    (P : Packet10SectorLawStoppedProducerInputsForP8 F hF) (r : ℝ) : Prop :=
  Packet8AtomicEventually P fun A J =>
    Packet8WardMultiplierInputPair A.trajectory.native (J.inverse A.trajectory.quarticLimit) r

/-- The tested UV multiplier after the Gaussian input and the finite-period identity. -/
def Packet8AtomicUV {F : Family} {hF : Admissible F}
    (P : Packet10SectorLawStoppedProducerInputsForP8 F hF) (r : ℝ) : Prop :=
  Packet8AtomicEventually P fun A J =>
    Packet8GaussianUVInputMeasured A.trajectory.native →
    (type_of% (packet8UVFinitePeriodPlaneScalar_eq_YCoefficient_divGaussian
      A.trajectory.native)) →
    Packet8UVMultiplierInputPair A.trajectory.native (J.inverse A.trajectory.quarticLimit) r

/-- The labelled anchored shell limits with integrable densities. -/
def Packet8AtomicPlane {F : Family} {hF : Admissible F}
    (P : Packet10SectorLawStoppedProducerInputsForP8 F hF) (r : ℝ) : Prop :=
  Packet8AtomicEventually P fun A J =>
    ∃ μ f, Packet8AtomicAnchored A.trajectory.native (J.inverse A.trajectory.quarticLimit) r μ f

/-- The rowwise comparison to the plane contracted with the chosen density transport. -/
def Packet8AtomicRows {F : Family} {hF : Admissible F}
    (P : Packet10SectorLawStoppedProducerInputsForP8 F hF) (C r : ℝ) : Prop :=
  ∀ᶠ β₀ : ℝ in atTop, ∀ hbase : (packet8_stoppedReference_of_packet5 P).base ≤ β₀,
    ∀ (densityAt : Packet8AtomicOn P β₀ hbase fun A J =>
      Nonempty (Packet8NativeSelectedDensityAt A.matched
        (packet7C3ReferenceDensityHistory A.trajectory.native J.inverse _
          (packet8_stoppedReference_of_packet5 P).radius_pos J.field_pos) C))
      (planeAt : Packet8AtomicOn P β₀ hbase fun A J =>
        ∃ μ f, Packet8AtomicAnchored A.trajectory.native (J.inverse A.trajectory.quarticLimit) r μ f),
      ∀ β hβ hb x y hx,
        let A := packet10_sectorLawSelection_traced_stoppedTrajectory_provenance F hF
          P.toPacket10SectorLawStoppedProducerInputs β₀ hβ hb hx
        let density := Classical.choice (densityAt β hβ hb x y hx)
        let shell := planeAt β hβ hb x y hx
        Packet8RemergeMarkedRows A.trajectory
          (packet8AtomicPlaneRows A.trajectory.native density.c
            shell.choose shell.choose_spec.choose)

private theorem packet8RemergeInputs_of_atomicEventually
    {F : Family} {hF : Admissible F} (P : Packet10SectorLawStoppedProducerInputsForP8 F hF)
    {C r : ℝ} (hC : 0 < C) (hr : 0 < r) (hr₁ : r ≤ 1)
    (hCorrected : Packet8AtomicCorrected P) (hQuartic : Packet8AtomicQuartic P)
    (hDensity : Packet8AtomicDensity P C) (hBulk : Packet8AtomicBulk P)
    (hLattice : Packet8AtomicLattice P) (hShell : Packet8AtomicShell P r)
    (hUVTerminal : Packet8AtomicUVRadius P r) (hWard : Packet8AtomicWard P r)
    (hUV : Packet8AtomicUV P r) (hPlane : Packet8AtomicPlane P r)
    (hRows : Packet8AtomicRows P C r) :
    Packet8RemergeInputs P := by
  have hTogether := (eventually_ge_atTop (packet8_stoppedReference_of_packet5 P).base).and
    (hDensity.and (hBulk.and (hLattice.and (hShell.and (hUVTerminal.and
      (hWard.and (hUV.and (hPlane.and hRows))))))))
  obtain ⟨β₀, hbase, hD, hB, hL, hS, hT, hW, hU, hP, hR⟩ := hTogether.exists
  exact packet8RemergeInputs_of_atomic P hC hr hr₁ hbase hCorrected hQuartic
    (hD hbase) (hB hbase) (hL hbase) (hS hbase) (hT hbase) (hW hbase) (hU hbase)
    (hP hbase) (hR hbase (hD hbase) (hP hbase))

/-- Theorem 5.1 on one stopped law with separate covariance and annular estimates.

| Premise | Content |
| --- | --- |
| Inputs | External inputs |
| `hRun` | full-range stopped interface |
| `hExceptional` | mixed-scale profile and reserve |
| `hDensity` | density transfer |
| `hUVRadius` | tested ultraviolet terminal bound and radius |
| `hCorrected` | corrected estimate |
| `hQuartic` | quartic limit bound |
| `hSourceShell` | bulk source summability and germ |
| `hLattice` | lattice reconstruction |
| `hShell` | tested four-source regularity |
| `hWard` | labelled Ward comparison |
| `hUV` | tested ultraviolet multiplier |
| `hPlane` | labelled anchored limits |
| `hRows` | rowwise comparison for the same contracted plane |
| `hAnnular` | same-law large-scale comparison |
| `hDiagonal` | guarded diagonal consumer |
-/
theorem coefficientRgTheorem_of_tracedWorkerProducers_remerged_atomic
    (hP : HoneycombTorusParitySignInput) (hBulk : WeightedBulkLocalStatisticsInput)
    (hL : FreeLiquidLawExistenceInput) (hBrouwer : BrouwerFixedPointInput)
    (hksw : KSWDraft.Theorem1Statement) (hPrinted : GMT17Proposition10Input)
    (hRun : Packet10RemergeStoppedProducer hL hP hPrinted)
    (hExceptional : Packet10AtomicExceptional)
    (hDiagonal : Packet10RemergeDiagonalMass) :
    let hSelected := hRun hBulk hBrouwer
      (packet10RemergeY102Inputs_of_mixedScaleExceptional hL hP hExceptional)
    (hDensity : Packet8AtomicSupply hSelected (fun P => ∃ C, 0 < C ∧ Packet8AtomicDensity P C)) →
    (hUVRadius : Packet8AtomicSupply hSelected (fun P => Packet8AtomicRadius (Packet8AtomicUVRadius P))) →
    (hCorrected : Packet8AtomicSupply hSelected (fun P => Packet8AtomicCorrected P)) →
    (hQuartic : Packet8AtomicSupply hSelected (fun P => Packet8AtomicQuartic P)) →
    (hSourceShell : Packet8AtomicSupply hSelected (fun P => Packet8AtomicBulk P)) →
    (hLattice : Packet8AtomicSupply hSelected (fun P => Packet8AtomicLattice P)) →
    (hShell : Packet8AtomicSupply hSelected (fun P => Packet8AtomicRadius (Packet8AtomicShell P))) →
    (hWard : Packet8AtomicSupply hSelected (fun P => Packet8AtomicRadius (Packet8AtomicWard P))) →
    (hUV : Packet8AtomicSupply hSelected (fun P => Packet8AtomicRadius (Packet8AtomicUV P))) →
    (hPlane : Packet8AtomicSupply hSelected (fun P => Packet8AtomicRadius (Packet8AtomicPlane P))) →
    let density (F : Family) (hF : Admissible F) := packet8AtomicSupply_at hDensity F hF
    let radius (F : Family) (hF : Admissible F) :=
      min (min (packet8AtomicSupply_at hUVRadius F hF).choose
        (packet8AtomicSupply_at hShell F hF).choose)
        (min (min (packet8AtomicSupply_at hWard F hF).choose
          (packet8AtomicSupply_at hUV F hF).choose)
          (min (packet8AtomicSupply_at hPlane F hF).choose 1))
    (hRows : ∀ F hF, Packet8AtomicRows (packet10AtomicReference hSelected F hF)
      (density F hF).choose (radius F hF)) →
    (hAnnular : Packet10AtomicAnnular hSelected) →
    CoefficientRgTheorem := by
  intro hSelected hDensity hUVRadius hCorrected hQuartic hSourceShell hLattice hShell hWard
    hUV hPlane density radius hRows hAnnular F hF
  have hY102 := packet10RemergeY102Inputs_of_mixedScaleExceptional hL hP hExceptional
  let I (F : Family) (hF : Admissible F) := packet10AtomicReference hSelected F hF
  let P (F : Family) (hF : Admissible F) := (I F hF).toPacket10SectorLawStoppedProducerInputs
  obtain ⟨β₈, hP8⟩ := packet8_heightCovarianceProducer_traced_stoppedTrajectory P
    packet8UVYNativeCharacterReadout_of_step1 (fun F hF => by
      let C := (density F hF).choose
      let r := radius F hF
      let uvt := packet8AtomicSupply_at hUVRadius F hF
      let shell := packet8AtomicSupply_at hShell F hF
      let ward := packet8AtomicSupply_at hWard F hF
      let uv := packet8AtomicSupply_at hUV F hF
      let plane := packet8AtomicSupply_at hPlane F hF
      have hr : 0 < r :=
        lt_min (lt_min uvt.choose_spec.1 shell.choose_spec.1)
          (lt_min (lt_min ward.choose_spec.1 uv.choose_spec.1)
            (lt_min plane.choose_spec.1 zero_lt_one))
      have hLeft : r ≤ min uvt.choose shell.choose := min_le_left _ _
      have hRight : r ≤ min (min ward.choose uv.choose) (min plane.choose 1) := min_le_right _ _
      have hMid : r ≤ min ward.choose uv.choose := hRight.trans (min_le_left _ _)
      have hEnd : r ≤ min plane.choose 1 := hRight.trans (min_le_right _ _)
      exact packet8RemergeInputs_to_traced (I F hF) <|
        packet8RemergeInputs_of_atomicEventually (I F hF) (C := C) (r := r)
          (density F hF).choose_spec.1 hr (hEnd.trans (min_le_right _ _))
          (packet8AtomicSupply_at hCorrected F hF) (packet8AtomicSupply_at hQuartic F hF)
          (density F hF).choose_spec.2 (packet8AtomicSupply_at hSourceShell F hF)
          (packet8AtomicSupply_at hLattice F hF)
          (shell.choose_spec.2 r hr (hLeft.trans (min_le_right _ _)))
          (uvt.choose_spec.2 r hr (hLeft.trans (min_le_left _ _)))
          (ward.choose_spec.2 r hr (hMid.trans (min_le_left _ _)))
          (uv.choose_spec.2 r hr (hMid.trans (min_le_right _ _)))
          (plane.choose_spec.2 r hr (hEnd.trans (min_le_left _ _))) (hRows F hF)) F hF
  obtain ⟨β₉, hP9⟩ := packet10RemergeAnnular_of_largeScaleComparison hAnnular F hF
  have hP9' : Packet10AnnularEdgeSourceCumulantProducer
      (packet10_sectorLawSelection_traced_stoppedTrajectory F hF (P F hF) β₉) := by
    have hI : P F hF = (hSelected F hF).choose := rfl
    rw [hI]
    exact hP9
  let Q := packet10_sectorLawSelection_traced_stoppedTrajectory F hF (P F hF) (max β₈ β₉)
  have hCov : Packet10HeightCovarianceProducer Q := by
    intro β hβ hb x y hx
    have hcut : β₈ ≤ max β₈ β₉ := le_max_left _ _
    change ∃ AD, Packet10HeightCovarianceAt
      ((packet10_sectorLawSelection_traced F hF (P F hF) (max β₈ β₉)).select β hβ hb x y hx).val AD
    rw [packet10_sectorLawSelection_traced_law_eq_of_le F hF (P F hF) hcut hβ hb hx]
    exact hP8 β ((max_le_max le_rfl hcut).trans hβ) hb x y hx
  have hCumulants : Packet10AnnularEdgeSourceCumulantProducer Q :=
    packet10_annularEdgeSourceCumulantProducer_traced_mono F hF (P F hF)
      (le_max_right β₈ β₉) hP9'
  refine packet10_conclusions_of_approvedInputs_and_jointLaw_and_selectedDiagonalMass_routeD
    hBrouwer F hF (packet10_jointLawCards_of_packetProducers F hF Q hCov hCumulants)
    (hDiagonal F hF hksw hL hP hBulk hBrouwer hPrinted ?_ ?_) hP hL hPrinted
  · intro S p N lo hlo hGuards hStopped hReceive hSite hLongCaps
    let hFamilyMass := uvSectionLongNativeFamilyMassInputs_of_guardedSelectedContracts
      (hL := hL) (hP := hP) F hF S p N lo hlo hGuards hStopped hReceive hSite hLongCaps
    exact uvSectionS8LongNativeInputAfterFloor_of_familyInputs S p N lo hlo hFamilyMass
  · intro S p N lo hlo hGuards hStopped hReceive hSite hLongCaps hA hRatio hFamilyMass
    obtain ⟨Nsite, rate, budget, Kroot, Ksize, Abar, tRoot,
      hKroot, hKsize, hAbar, htRoot, hRatio', hBudget, hInputs⟩ :=
      hY102 F hF S p N lo hlo hGuards hStopped hRatio hA hReceive hSite hLongCaps hFamilyMass
    exact uvSectionS8NativeOmissionInputAfterFloor_of_profileAtReserves_and_binder
      S N p lo hlo hGuards hStopped hReceive hSite
      ⟨rate, budget, s8SelectedOmissionProfileAtReserves_of_uniformInputs S N p lo hlo hStopped
        rate budget Nsite Kroot Ksize Abar tRoot hKroot hKsize hAbar htRoot
        hRatio' hBudget hInputs⟩

end TiltedIsing.Impl.RG.Weak51
