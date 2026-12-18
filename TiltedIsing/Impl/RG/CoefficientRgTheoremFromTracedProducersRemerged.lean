-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.HeightCovarianceStopped
public import TiltedIsing.Impl.RG.SectorLawStoppedProducerInputsInput12
public import TiltedIsing.Impl.RG.TracedPlaneShellOnly
public import TiltedIsing.Impl.RG.HeightCovarianceTracedBulk
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorHeightMarkedComparison
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorUVSectionCallback
public import TiltedIsing.Impl.RG.GaussianUVFinitePeriodDictionary
public import TiltedIsing.Impl.Reference.SelectedComplexDisc
public import TiltedIsing.Impl.Reference.W4PairMassFromSeedData
import TiltedIsing.Impl.RG.GaussianUVYNativeCharacterComposition
import all TiltedIsing.Impl.RG.HeightCovarianceStopped
import all TiltedIsing.Impl.RG.SectorLawStoppedProducerInputsInput12
import all TiltedIsing.Impl.RG.SectorLawStoppedProducerInputsAlignment
import TiltedIsing.Impl.RG.BulkFirstStepRates
import TiltedIsing.Impl.RG.TracedMultipliers
import TiltedIsing.Impl.RG.SectorLawTracedCutoff
import TiltedIsing.Impl.RG.RouteDSelectedDiagonalMass
import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorUVSectionFinalAssemblyFromInputs

/-! # Route D with the re-merged stopped producers -/

@[expose] public section

namespace TiltedIsing.Impl.RG.Weak51

open Dimers Filter Lozenge MeasureTheory
open TiltedIsing.Impl.Height TiltedIsing.Impl.Reference TiltedIsing.Impl.Reference.Packet7R1
open TiltedIsing.Impl.Reference.GMT17Printed TiltedIsing.Impl.Transfer
open TiltedIsing.Impl.RG.Packet3 TiltedIsing.Impl.RG.Packet3.PhysicalT3Successor
open scoped NNReal ContDiff RealInnerProductSpace SchwartzMap Topology

local notation "analyticCap" => packet10_stoppedP188_packet7ScaleCap_of_proposition10
local notation "r1Disc" => packet7C3NativeOneSourceComplexDisc_of_proposition10
local notation "w4Pair" => packet7W4_centeredPairMassLimit_of_proposition10_and_seedData

/-- The selected stopped producer with the three reference scale ceilings on its aligned run.
This is the producer boundary in the available stopped interface. -/
def Packet10RemergeStoppedRun (hPrinted : GMT17Proposition10Input) : Prop :=
  ∀ (F : Family) (hF : Admissible F),
    ∃ (P : Packet10SectorLawStoppedProducerInputs F) (A : Packet10StoppedP188Alignment hF P),
      A.selection.s.val ≤ (analyticCap A.support hPrinted).choose.val ∧
      A.selection.s.val ≤ (r1Disc A.support.val A.support.property hPrinted).choose ∧
      A.selection.s.val ≤ (w4Pair A.support.val A.support.property hPrinted).choose

/-- The tested limits for the labelled shell densities on one reference. -/
def Packet8RemergeAnchoredLimits (D : AdaptedInfraredCutoffData) (g r : ℝ)
    (μ : ℕ → Bool → Bool → Measure ReferenceSamplingPlane)
    (f : ℕ → Bool → Bool → ReferenceSamplingPlane → ℂ) : Prop :=
  ∀ j a b ψ J₁ J₂,
    Packet8WardTestProfiles (packet8NativeBall r) ψ J₁ J₂ →
    Tendsto (fun L : ℝ => gmt20MixedDerivative fun t =>
      packet8SignedShellScalar D g
        (packet8CoupledProfiles (Pi.single a 1) (Pi.single b 1) J₁ J₂) j L t) atTop
      (𝓝 (∫ u, f j a b u * (∫ z, J₁ (z + u) * J₂ z) ∂(μ j a b)))

local instance : LinearOrder FieldOccurrence :=
  inferInstanceAs (LinearOrder (Fin 4 ×ₗ (ℤ ×ₗ ℤ)))

/-- The bulk shell summability and germ identity on the same stopped trajectory. -/
def Packet8RemergeBulk {F : Family} {P : Packet10SectorLawStoppedProducerInputs F}
    {β x y : ℝ} {hb : β ∈ (F.D.slice β).betaRange} {hx : (x, y) ∈ F.K}
    (A : Packet10SectorLawTraceAt P hb hx) : Prop :=
  letI : LinearOrder FieldOccurrence := inferInstanceAs (LinearOrder (Fin 4 ×ₗ (ℤ ×ₗ ℤ)))
  ∃ (shells : SourceRGNormalizedShells) (H : JetKernelPrescribedHistory)
    (V₀ : JetKernel A.trajectory.native.shell.p)
    (K : Finset FieldOccurrence → CoefficientRgFirstStepPlanarMultiIndex → ℂ),
    SourceShellSummabilityStatementAt A.trajectory.native shells H V₀ K ∧
    ∀ E, A.trajectory.sourceLimit (E := E) =ᶠ[𝓝 0]
      coefficientRgProducerSourceLimit A.trajectory.native shells H V₀ K E

/-- Tested regularity and the ultraviolet limit needed in addition to the anchored shell limits. -/
def Packet8RemergeTerminal (D : AdaptedInfraredCutoffData) (g r : ℝ) : Prop :=
  ∀ J₁ J₂ : 𝓢(ReferenceSamplingPlane, ℂ), (J₁, J₂) ∈ packet8TestPairs r →
    (∀ j : ℕ, ∀ᶠ L : ℝ in atTop,
      ContDiffAt ℂ 2 (fun t : Fin 4 → ℂ =>
        packet8SignedShellScalar D g (packet8FourProfiles J₁ J₂) j L t) 0) ∧
    (∀ᶠ L : ℝ in atTop, ContDiffAt ℂ 2 (fun t : Fin 4 → ℂ =>
      packet8SignedUVScalar D g (packet8FourProfiles J₁ J₂) L t) 0) ∧
    ∀ a b : Bool, Tendsto (fun L : ℝ => gmt20MixedDerivative fun t =>
      packet8SignedUVScalar D g
        (packet8CoupledProfiles (Pi.single a 1) (Pi.single b 1) J₁ J₂) L t) atTop
      (𝓝 (packet9PlaneUVScalar D g
        (packet8CoupledProfiles (Pi.single a 1) (Pi.single b 1) J₁ J₂)))

/-- The rowwise connecting-weight comparison on the contracted plane shell. -/
def Packet8RemergeMarkedRows
    {F : Family} {β x y : ℝ}
    {hb : β ∈ (F.D.slice β).betaRange} {hx : (x, y) ∈ F.K}
    {w : LiquidHoneycombWeights} {d : ℝ}
    (T : Packet8NativeTrajectoryAt hb hx w d)
    (Dpl : ℕ → Fin 3 → Fin 3 → ℝ × ℝ → ℂ) : Prop :=
  ∃ (a B b : ℝ)
    (L : ℕ → Fin 3 → Fin 3 → (ℤ × ℤ) → ℂ)
    (μ : ℕ → Fin 3 → Fin 3 → Measure HeightTestPlane)
    (C : ℕ → Fin 3 → Fin 3 → HeightTestPlane → ℂ),
    0 < a ∧ 0 ≤ B ∧ 0 < b ∧
    (∀ j i t, AEStronglyMeasurable (C j i t) (μ j i t)) ∧
    (∀ j i t, Integrable
      (fun z => packet8ConnectingWeight a (infraredScale T.native.shell j)
        (packet8LatticePosition z) * ‖L j i t z‖) Measure.count) ∧
    (∀ j i t, Integrable
      (fun z => packet8ConnectingWeight a (infraredScale T.native.shell j) z *
        ‖C j i t z‖) (μ j i t)) ∧
    (∀ j i t,
      (∫ z, packet8ConnectingWeight a (infraredScale T.native.shell j)
          (packet8LatticePosition z) * ‖L j i t z‖ ∂Measure.count) +
        ∫ z, packet8ConnectingWeight a (infraredScale T.native.shell j) z *
          ‖C j i t z‖ ∂(μ j i t) ≤ B * ((2 : ℝ) ^ (-b)) ^ j) ∧
    (∀ j i t p,
      packet8SignedShellMultiplier (L j i t) (μ j i t) (C j i t) p =
        latticeMultiplier (fun z : ℤ × ℤ => T.shellPair j ![(z, i), (0, t)]) p -
          Dpl j i t (packet8Refl p))

/-- The tested inputs on the stopped trajectory and on a fixed analytic reference.

| Input | Owner |
| --- | --- |
| Density and edge-weight floor | hypothesis |
| Bulk summability and stopped germ | hypothesis |
| Corrected lattice limits | hypothesis |
| Tested terminal regularity and ultraviolet limit | hypothesis |
| Labelled Ward match | hypothesis |
| UV pair multiplier with the finite-period dictionary | hypothesis |
| Labelled anchored shell limits | hypothesis |
| Rowwise connecting-weight masses and row identity | hypothesis |
-/
def Packet8RemergeAt {F : Family} {P : Packet10SectorLawStoppedProducerInputs F}
    {β x y : ℝ} {hb : β ∈ (F.D.slice β).betaRange} {hx : (x, y) ∈ F.K}
    (A : Packet10SectorLawTraceAt P hb hx) {ρ σ : ℝ}
    (J : Packet8StoppedReferenceAt A.trajectory.native ρ σ) (hρ : 0 < ρ)
    (m C r : ℝ) (a c K : P188.Pos) (s : ℝ≥0) : Prop :=
  let D := A.trajectory.native
  let g := J.inverse A.trajectory.quarticLimit
  ∃ density : Packet8NativeSelectedDensityAt A.matched
      (packet7C3ReferenceDensityHistory D J.inverse ρ hρ J.field_pos) C,
    (∀ i, m ≤ coefficientRgLiquidEdgeWeight
      ((P.pressureChart β A.stopped hb x y hx).data.weights A.point.val A.point.property) i) ∧
    Packet8RemergeBulk A ∧
    (P188.Corrected A.trajectory a c K s →
      A.trajectory.ShellSeries ∧ A.trajectory.ShellPointwise ∧ A.trajectory.UVPointwise) ∧
    Packet8RemergeTerminal D g r ∧
    Packet8WardMultiplierInputPair D g r ∧
    (Packet8GaussianUVInputMeasured D →
      (type_of% (packet8UVFinitePeriodPlaneScalar_eq_YCoefficient_divGaussian D)) →
      Packet8UVMultiplierInputPair D g r) ∧
    ∃ (μ : ℕ → Bool → Bool → Measure ReferenceSamplingPlane)
      (f : ℕ → Bool → Bool → ReferenceSamplingPlane → ℂ),
      (∀ j a b, SigmaFinite (μ j a b)) ∧
      (∀ j a b, Integrable (f j a b) (μ j a b)) ∧
      Packet8RemergeAnchoredLimits D g r μ f ∧
      let Dl := fun j a b (k : ℝ × ℝ) =>
        VectorFourier.fourierIntegral Real.fourierChar (μ j a b)
          (innerₗ ReferenceSamplingPlane) (f j a b) ((2 * Real.pi)⁻¹ • WithLp.toLp 2 ![k.1, k.2])
      let c := packet9ChiralityTransport D density.c
      Packet8RemergeMarkedRows A.trajectory (fun j i k p => ∑ a, ∑ b, c i a * c k b * Dl j a b p)

/-- Estimates still needed on the selected reference and stopped run. -/
def Packet8RemergeInputs {F : Family} {hF : Admissible F}
    (P : Packet10SectorLawStoppedProducerInputsForP8 F hF) : Prop :=
  let Q := P.toPacket10SectorLawStoppedProducerInputs
  let R := packet8_stoppedReference_of_packet5 P
  ∃ m C r : ℝ, 0 < m ∧ 0 < C ∧ 0 < r ∧ r ≤ 1 ∧
    ∃ (a c K : P188.Pos) (s : ℝ≥0), 0 < s ∧
    P188.Along P.hRun.selection (fun _ T => P188.Corrected T a c K s) ∧
    (∃ L : P188.Pos, P188.Along P.hRun.selection (fun d T => |T.quarticLimit| ≤ L.val * d)) ∧
    ∃ (β₀ : ℝ) (hbase : R.base ≤ β₀), ∀ (β : ℝ)
      (hβ : (packet10_sectorLawSelection_traced_stoppedTrajectory F hF Q β₀).threshold ≤ β)
      (hb : β ∈ (F.D.slice β).betaRange) (x y : ℝ) (hx : (x, y) ∈ F.K),
      let A := packet10_sectorLawSelection_traced_stoppedTrajectory_provenance F hF Q β₀ hβ hb hx
      Packet8RemergeAt A (R.referenceAt β₀ hbase β hβ hb x y hx) R.radius_pos m C r a c K s

private theorem packet8RemergeInputs_to_traced {F : Family} {hF : Admissible F}
    (P : Packet10SectorLawStoppedProducerInputsForP8 F hF)
    (hNative : Packet8RemergeInputs P) :
    let Q := P.toPacket10SectorLawStoppedProducerInputs
    ∃ m C ρ σ r : ℝ, 0 < m ∧ 0 < C ∧ 0 < σ ∧ 0 < r ∧ r ≤ 1 ∧
      ∃ (a c K : P188.Pos) (s : ℝ≥0), 0 < s ∧ ∃ β₀ : ℝ,
      ∀ (β : ℝ) (hβ : max (packet10_sectorLawSelection_of_stoppedProducers F hF Q).threshold β₀ ≤ β)
        (hb : β ∈ (F.D.slice β).betaRange) (x y : ℝ) (hx : (x, y) ∈ F.K),
        let A := packet10_sectorLawSelection_traced_stoppedTrajectory_provenance F hF Q β₀ hβ hb hx
        ∃ M : Packet8TracedCovarianceMember A m C ρ σ,
          Nonempty (Packet8TracedCovarianceInputs M r a c K s) := by
  let Q := P.toPacket10SectorLawStoppedProducerInputs
  let R := packet8_stoppedReference_of_packet5 P
  obtain ⟨m, C, r, hm, hC, hr, hr₁, a, c, K, s, hs, hCorrected, ⟨L, hQuartic⟩,
    βnative, hbase, hResidual⟩ := hNative
  obtain ⟨B, q, hq, hScale⟩ := P.nativeScale_decay
  obtain ⟨δ, βdisc, hδ, hDisc⟩ := P.discriminant_floor
  obtain ⟨βcorr, hCorr⟩ := along_stopped P.hRun hCorrected
  obtain ⟨βquartic, hQuartic⟩ := along_stopped P.hRun hQuartic
  have hDecay : Tendsto (coefficientRgMovingScale B q) atTop (𝓝 0) :=
    firstBulkRate_tendsto_zero B q hq
  have hSmall (D ε : ℝ) (hε : 0 < ε) :
      ∀ᶠ β in atTop, D * coefficientRgMovingScale B q β < ε :=
    (tendsto_order.1 (by simpa using hDecay.const_mul D)).2 ε hε
  obtain ⟨βcold, hCold⟩ := eventually_atTop.mp
    (hScale.and ((hSmall C (min m δ) (lt_min hm hδ)).and
      (hSmall L.val R.σ R.inverse_radius_pos)))
  let β₀ := max (max βnative βdisc) (max (max βcorr βquartic) βcold)
  refine ⟨m, C, R.ρ, R.σ, r, hm, hC, R.inverse_radius_pos, hr, hr₁, a, c, K, s, hs, β₀, ?_⟩
  intro β hβ hb x y hx
  have hnative : βnative ≤ β₀ := (le_max_left ..).trans (le_max_left ..)
  have hdisc : βdisc ≤ β₀ := (le_max_right ..).trans (le_max_left ..)
  have hcorr : βcorr ≤ β₀ := ((le_max_left ..).trans (le_max_left ..)).trans (le_max_right ..)
  have hquartic : βquartic ≤ β₀ := ((le_max_right ..).trans (le_max_left ..)).trans (le_max_right ..)
  have hcold : βcold ≤ β := (((le_max_right ..).trans (le_max_right ..)).trans (le_max_right ..)).trans hβ
  have hβnative : (packet10_sectorLawSelection_traced_stoppedTrajectory F hF Q βnative).threshold ≤ β :=
    (max_le_max le_rfl hnative).trans hβ
  have hβdisc : (packet10_sectorLawSelection_traced_stoppedTrajectory F hF Q βdisc).threshold ≤ β :=
    (max_le_max le_rfl hdisc).trans hβ
  let A := packet10_sectorLawSelection_traced_stoppedTrajectory_provenance F hF Q β₀ hβ hb hx
  obtain ⟨density, hedge, hBulk, lattice, hterminal, hward, huv,
    μ, f, hσ, hf, hlimit, hrows⟩ := hResidual β hβnative hb x y hx
  obtain ⟨_, _, _, _, hSummability, hGerm⟩ := hBulk
  let bulk := packet8_traced_bulk_of_sourceShellSummability A hSummability hGerm
  obtain ⟨hScale, hCold, hQuarticSmall⟩ := hCold β hcold
  have hSmallQuartic : |A.trajectory.quarticLimit| < R.σ :=
    (hQuartic β₀ hquartic β hβ hb x y hx).trans_lt
      ((mul_le_mul_of_nonneg_left (hScale ⟨(x, y), hx⟩) L.property.le).trans_lt hQuarticSmall)
  have hSmallCold : C * Q.nativeScale β ⟨(x, y), hx⟩ <
      min m (4 * Real.pi * (packet7C3Parameters A.trajectory.native).discriminant) :=
    ((mul_le_mul_of_nonneg_left (hScale ⟨(x, y), hx⟩) hC.le).trans_lt hCold).trans_le
      (min_le_min le_rfl (hDisc β hβdisc hb x y hx))
  let J := R.referenceAt βnative hbase β hβnative hb x y hx
  let M : Packet8TracedCovarianceMember A m C R.ρ R.σ :=
    ⟨J.forward, J.inverse, R.radius_pos, J.forward_analytic, J.forward_injective,
      J.inverse_analytic, J.quartic_forward, J.inverse_spec, J.field_pos, J.field_real,
      hSmallQuartic, density, hedge, hSmallCold⟩
  let : ∀ j a b, SigmaFinite (μ j a b) := hσ
  have hPlane := (packet8_traced_plane_of_fourSourceShell_and_labelledAnchoredLimits M
    (fun j J₁ J₂ ht => (hterminal J₁ J₂ ht).1 j) μ f hf hlimit).2
  have hTail : Packet8ReferenceTerminalTailClause A.trajectory.native M.coupling
      (packet8TestPairs r) := by
    intro J₁ J₂ htest
    obtain ⟨hShell, hUV, hLimitUV⟩ := hterminal J₁ J₂ htest
    obtain ⟨ψ, hψ⟩ := htest
    refine ⟨⟨hShell, hUV⟩, fun a b => ⟨fun j => ?_, hLimitUV a b⟩⟩
    rw [packet9PlaneShell_eq_limUnder_fourSource]
    exact tendsto_nhds_limUnder ⟨_, hlimit j a b ψ J₁ J₂ hψ⟩
  obtain ⟨a₀, B₀, b₀, L₀, ν, G, ha₀, hB₀, hb₀, hG, hWL, hWC, hMass, hRow⟩ := hrows
  let Dl (j : ℕ) (a b : Bool) (k : ℝ × ℝ) :=
    VectorFourier.fourierIntegral Real.fourierChar (μ j a b)
      (innerₗ ReferenceSamplingPlane) (f j a b) ((2 * Real.pi)⁻¹ • WithLp.toLp 2 ![k.1, k.2])
  let c := packet9ChiralityTransport A.trajectory.native density.c
  let plane (j : ℕ) (i k : Fin 3) (p : ℝ × ℝ) := ∑ a, ∑ b, c i a * c k b * Dl j a b p
  have hMarked := packet8TwoDensityShell_of_rowwiseConnectingMass A.trajectory r plane
    ha₀ hB₀ hb₀ L₀ ν G hG hWL hWC hMass hRow
  exact ⟨M, ⟨⟨bulk, hCorr β₀ hcorr β hβ hb x y hx, lattice,
    packet8_traced_ward_of_labelledMatch M hTail hward,
    packet8_traced_uvMultiplier_of_labelledMatch M hTail
      (fun hUV => huv hUV (packet8UVFinitePeriodPlaneScalar_eq_YCoefficient_divGaussian _)),
    plane, hPlane, hMarked⟩⟩⟩

/-- The consumer with both guards on the selected S-8 member. -/
def Packet10RemergeDiagonalMass : Prop :=
  ∀ (F : Family) (hF : Admissible F),
    KSWDraft.Theorem1Statement →
    ∀ (hL : FreeLiquidLawExistenceInput) (hP : HoneycombTorusParitySignInput),
    WeightedBulkLocalStatisticsInput → BrouwerFixedPointInput → GMT17Proposition10Input →
    (∀ (S : S8Selection F (s8PreparedWeightSet_exactChart F hF)) (p : P188.Pos) (N : ℕ) (lo : ℝ) (hlo : 0 < lo),
      S8SelectedReceiverGuards S p → S8SelectedStoppedPreflight S hL hP p lo hlo →
      S8NativeSectionReceiver S N →
      S8SelectedSiteBudgetWithStencil S p N lo hlo → S8SelectedLongNativeCaps S p.val →
      ∃ budget : ℝ≥0, S8LongNativeInputAfterFloor S N
        (s8ComponentRate S (fun _ => ⟨1, zero_lt_one⟩) 1) budget) →
    (∀ (S : S8Selection F (s8PreparedWeightSet_exactChart F hF)) (p : P188.Pos) (N : ℕ) (lo : ℝ) (hlo : 0 < lo),
      S8SelectedReceiverGuards S p → S8SelectedStoppedPreflight S hL hP p lo hlo →
      S8NativeSectionReceiver S N →
      S8SelectedSiteBudgetWithStencil S p N lo hlo →
      S8SelectedLongNativeCaps S p.val →
      S.A.val ≤ p.val / 16 →
      S.ρ * Real.sqrt (S.s.val / 2) ≤ 3 / 4 →
      UVSectionLongNativeFamilyMassInputs S p N lo hlo →
      ∃ (rate : P188.Pos) (budget : ℝ≥0), S8NativeOmissionInputAfterFloor S N rate budget) →
    SelectedDiagonalMass F

/-- The selected exceptional profile and reserve consumed at the pressure cap. -/
def Packet10RemergeExceptional
    (hL : FreeLiquidLawExistenceInput) (hP : HoneycombTorusParitySignInput) : Prop :=
  ∀ (F : Family) (hF : Admissible F)
    (S : S8Selection F (s8PreparedWeightSet_exactChart F hF))
    (p : P188.Pos) (N : ℕ) (lo : ℝ) (hlo : 0 < lo)
    (hGuards : S8SelectedReceiverGuards S p)
    (_hStopped : S8SelectedStoppedPreflight S hL hP p lo hlo)
    (_hRatio : S.ρ * Real.sqrt (S.s.val / 2) ≤ 3 / 4)
    (_hA : S.A.val ≤ p.val / 16)
    (_hReceive : S8NativeSectionReceiver S N)
    (hSite : S8SelectedSiteBudgetWithStencil S p N lo hlo)
    (hLongCaps : S8SelectedLongNativeCaps S p.val)
    (_hFamilyMass : UVSectionLongNativeFamilyMassInputs S p N lo hlo),
      let hWithExtBound :=
        uvSectionLongNativeFamilyMassInputs_of_selectedContracts_withExtBound
          S p N lo hlo hGuards hLongCaps hSite
      let C : UVSectionLongNativeFamilyMassInputs S p N lo hlo :=
        Classical.choose hWithExtBound
      ∀ᶠ β : ℝ in atTop,
        ∀ _hβ : β ∈ (F.D.slice β).betaRange,
          ∃ k : ℕ, ∀ Nseed : ℕ, max N k ≤ Nseed →
            ∀ x : S8ReceiverTuple S Nseed β,
              S8ExceptionalReceiverProfile S β Nseed
                (p.val / 16) S.s.val S.s.val
                (C.Bsite * (2 * C.legBound / S.s.val))
                (coefficientRgMovingScale S.Cd.val S.cd.val β) x ∧
              S8ExceptionalReceiverReserve S β Nseed
                (p.val / 16)
                (min (p.val / 4) (S.κ.val * Real.sqrt (2 * S.H.val))) x

/-- The exact selected omission-profile callback shared. -/
def Packet10RemergeY102Inputs
    (hL : FreeLiquidLawExistenceInput) (hP : HoneycombTorusParitySignInput) : Prop :=
  ∀ (F : Family) (hF : Admissible F)
        (S : S8Selection F (s8PreparedWeightSet_exactChart F hF)) (p : P188.Pos) (N : ℕ)
        (lo : ℝ) (hlo : 0 < lo) (_hGuards : S8SelectedReceiverGuards S p)
        (hStopped : S8SelectedStoppedPreflight S hL hP p lo hlo)
        (_hRatio : S.ρ * Real.sqrt (S.s.val / 2) ≤ 3 / 4)
        (_hA : S.A.val ≤ p.val / 16)
        (_hReceive : S8NativeSectionReceiver S N)
        (_hSite : S8SelectedSiteBudgetWithStencil S p N lo hlo)
        (_hLongCaps : S8SelectedLongNativeCaps S p.val)
        (_hFamilyMass : UVSectionLongNativeFamilyMassInputs S p N lo hlo),
      ∃ (Nsite : ℝ → ℕ) (rate : P188.Pos) (budget : ℝ≥0)
        (Kroot Ksize Abar tRoot : ℝ),
        0 ≤ Kroot ∧ 0 ≤ Ksize ∧ 0 < Abar ∧ 0 < tRoot ∧
        (S.ρ * Real.sqrt (S.s.val / 2)) * (Abar / tRoot) < 1 ∧
        ((Abar⁻¹ * Kroot + Ksize) * (S.s.val / 2)⁻¹^2 *
          (((S.ρ * Real.sqrt (S.s.val / 2) * (Abar / tRoot))^2 *
            (2 - S.ρ * Real.sqrt (S.s.val / 2) * (Abar / tRoot))) /
            (1 - S.ρ * Real.sqrt (S.s.val / 2) * (Abar / tRoot))^2)) +
        (Ksize * (S.s.val / 2)⁻¹^2 *
          (((S.ρ * Real.sqrt (S.s.val / 2) * (Abar / tRoot))^2 *
            (2 - S.ρ * Real.sqrt (S.s.val / 2) * (Abar / tRoot))) /
            (1 - S.ρ * Real.sqrt (S.s.val / 2) * (Abar / tRoot))^2)) ≤ (budget : ℝ) ∧
        ∀ᶠ β : ℝ in atTop, ∀ Nseed : ℕ, max N (Nsite β) ≤ Nseed →
          ∀ x : S8ReceiverTuple S Nseed β,
            S8SelectedOmissionProfileInputs S β
              (Classical.choose hStopped.compensated) rate.val Kroot Ksize Abar tRoot
              (s8DatumOfTuple S x).toPhysicalDatum

theorem packet10RemergeY102Inputs_of_exceptional
    (hL : FreeLiquidLawExistenceInput) (hP : HoneycombTorusParitySignInput)
    (hExceptional : Packet10RemergeExceptional hL hP) : Packet10RemergeY102Inputs hL hP := by
  intro F hF S p N lo hlo hGuards hStopped hRatio hA hReceive hSite hLongCaps hFamilyMass
  exact uvSectionS8Y102Inputs_of_carrierClosed_withSelectedExceptionalProfile S p N lo hlo
    hGuards hStopped hReceive hSite hLongCaps hFamilyMass hRatio hA
    (hExceptional F hF S p N lo hlo hGuards hStopped hRatio hA hReceive hSite hLongCaps
      hFamilyMass)

/-- Annular source cumulants on the traced law above the supplied cutoff. -/
def Packet10RemergeAnnular {hPrinted : GMT17Proposition10Input}
    (hRun : Packet10RemergeStoppedRun hPrinted) : Prop :=
  ∀ (F : Family) (hF : Admissible F), ∃ β₉ : ℝ, Packet10AnnularEdgeSourceCumulantProducer
    (packet10_sectorLawSelection_traced_stoppedTrajectory F hF (hRun F hF).choose β₉)

/-- The remaining covariance producer with R1 and W4 supplied on the aligned member. -/
def Packet10RemergeNative (hPrinted : GMT17Proposition10Input)
    (hRun : Packet10RemergeStoppedRun hPrinted) : Prop :=
  ∀ (F : Family) (hF : Admissible F),
    let H := hRun F hF
    let A := H.choose_spec.choose
    let hCap := H.choose_spec.choose_spec
    (type_of% ((r1Disc A.support.val A.support.property hPrinted).choose_spec.2
      A.selection.P hCap.2.1)) →
    (type_of% ((w4Pair A.support.val A.support.property hPrinted).choose_spec.2
      A.selection.P hCap.2.2)) →
    Packet8RemergeInputs
      (Packet10SectorLawStoppedProducerInputsForP8.of_alignment_of_proposition10
        H.choose A hPrinted hCap.1)

/-- The stopped producer from the selected omission-profile callback. -/
def Packet10RemergeStoppedProducer (hL : FreeLiquidLawExistenceInput)
    (hP : HoneycombTorusParitySignInput) (hPrinted : GMT17Proposition10Input) : Prop :=
  WeightedBulkLocalStatisticsInput → BrouwerFixedPointInput →
  Packet10RemergeY102Inputs hL hP → Packet10RemergeStoppedRun hPrinted

/-- Route D on the common stopped trajectory.

| Premise | Content |
| --- | --- |
| `hP`, `hBulk`, `hL`, `hBrouwer`, `hksw`, `hPrinted` | External inputs |
| `hRun` | stopped source and pressure chart through the current full-range interface |
| `hNative` | remaining inputs |
| `hAnnular` | on the same law |
| `hDiagonal` | guarded diagonal-mass consumer |
| `hExceptional` | selected exceptional profile and reserve |
-/
theorem coefficientRgTheorem_of_tracedWorkerProducers_remerged
    (hP : HoneycombTorusParitySignInput) (hBulk : WeightedBulkLocalStatisticsInput)
    (hL : FreeLiquidLawExistenceInput) (hBrouwer : BrouwerFixedPointInput)
    (hksw : KSWDraft.Theorem1Statement) (hPrinted : GMT17Proposition10Input)
    (hRun : Packet10RemergeStoppedProducer hL hP hPrinted)
    (hExceptional : Packet10RemergeExceptional hL hP)
    (hNative : Packet10RemergeNative hPrinted
      (hRun hBulk hBrouwer (packet10RemergeY102Inputs_of_exceptional hL hP hExceptional)))
    (hAnnular : Packet10RemergeAnnular
      (hRun hBulk hBrouwer (packet10RemergeY102Inputs_of_exceptional hL hP hExceptional)))
    (hDiagonal : Packet10RemergeDiagonalMass) :
    CoefficientRgTheorem := by
  intro F hF
  have hY102 := packet10RemergeY102Inputs_of_exceptional hL hP hExceptional
  have hSelected := hRun hBulk hBrouwer hY102
  let I (F : Family) (hF : Admissible F) :=
    let H := hSelected F hF
    Packet10SectorLawStoppedProducerInputsForP8.of_alignment_of_proposition10 H.choose
      H.choose_spec.choose hPrinted H.choose_spec.choose_spec.1
  let P (F : Family) (hF : Admissible F) := (I F hF).toPacket10SectorLawStoppedProducerInputs
  obtain ⟨β₈, hP8⟩ := packet8_heightCovarianceProducer_traced_stoppedTrajectory P
    packet8UVYNativeCharacterReadout_of_step1 (fun F hF => by
      let H := hSelected F hF
      let A := H.choose_spec.choose
      let hCap := H.choose_spec.choose_spec
      have hR1 := (r1Disc A.support.val A.support.property hPrinted).choose_spec.2
        A.selection.P hCap.2.1
      have hW4 := (w4Pair A.support.val A.support.property hPrinted).choose_spec.2
        A.selection.P hCap.2.2
      exact packet8RemergeInputs_to_traced (I F hF) (hNative F hF hR1 hW4)) F hF
  obtain ⟨β₉, hP9⟩ := hAnnular F hF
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
