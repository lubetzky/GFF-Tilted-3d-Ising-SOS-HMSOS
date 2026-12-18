-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CoefficientRgWeakStatement
public import TiltedIsing.Impl.RG.CoefficientRgMatchedFlowUniform
public import TiltedIsing.Impl.RG.CoefficientRgMovingSourceKernel
public import TiltedIsing.Impl.RG.CoefficientRgPhysicalSourceFlowBound
public import TiltedIsing.Impl.RG.CoefficientRgSourceResponse
public import TiltedIsing.Impl.Transfer.HmsosHeightCovarianceLimitStatement
public import TiltedIsing.Impl.RG.ReferenceLatticeWardDimerReadout
public import TiltedIsing.Impl.RG.ReferenceDensityHistory
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorHeightFourierCoordinates
import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorHeightPairSource

@[expose] public section

namespace TiltedIsing.Impl.RG

open Lozenge Transfer TiltedIsing.Impl.Height MeasureTheory Filter Topology
open scoped SchwartzMap ComplexConjugate

local notation "Plane" => EuclideanSpace ℝ (Fin 2)

/-- The data at the selected slope, law and canonical weight. The
response is recorded on this law before any tests are chosen. -/
structure Packet8SelectedLawAt (F : Weak51.Family) {β x y : ℝ}
    (hb : β ∈ (F.D.slice β).betaRange) (hx : (x, y) ∈ F.K)
    (hK : CompactPositiveSlopes F.K) (C₀ c₀ C₁ Cr s₀ : ℝ)
    (w : LiquidHoneycombWeights) (ν : StationaryErgodicLozengeLaw) where
  sector : CoefficientRgPrescribedSectorLocalLimit (F.D.slice β) hb x y
    (coefficientRgSlopeMemSlice F.range hx β) ν
  mixing : HmsosMixingLozengeLaw ν
  density : ∀ i, lozengeOrientationDensity ν i = coefficientRgDensity x y i
  canonical : CoefficientRgCanonicalInfiniteVolumeLaw (F.D.slice β) hb
    (coefficientRgSlopeMemSlice F.range hx β) w ν
  weight_near :
    let d := coefficientRgOpenDensityOfSlopes x y (hK.2 (x, y) hx)
    ∀ i j : Fin 3,
      |Real.log (coefficientRgLiquidEdgeWeight w i / coefficientRgLiquidEdgeWeight w j) -
        Real.log (freeWeights d i / freeWeights d j)| ≤ C₁ * coefficientRgMovingScale C₀ c₀ β
  response : CoefficientRgBulkSourceResponseData ν
  response_bound : response.C ≤ Cr
  response_scale : s₀ ≤ response.s₀

/-- The matched member of the law witness. The moving kernel and the
compensated initial interaction use the same split, family and parameter.
The two-source identity retains both occurrence labels at coincident edges. -/
structure Packet8SelectedMemberAt [LinearOrder FieldOccurrence]
    {F : Weak51.Family} {β x y : ℝ} (hb : β ∈ (F.D.slice β).betaRange)
    (hx : (x, y) ∈ F.K) (w : LiquidHoneycombWeights) (ν : StationaryErgodicLozengeLaw)
    (MP : CoefficientRgMatchedFlowParameters) where
  cutoff : AdaptedInfraredCutoffData
  matched : CoefficientRgMatchedBulkFlowOutput cutoff MP.κ MP.ρ
  constants : FirstStepFamilyConstants
  fast : FirstStepFamilyData (DressedSourceParameter MP.s₀.val MP.bStar) constants
  member : matched.IsMatchedFlowMemberWith MP constants fast (F.D.slice β) β hb (x, y)
    (coefficientRgSlopeMemSlice F.range hx β) w
  split : RGCoefficientSplitCertificate (F.D.slice β) β hb (x, y)
    (coefficientRgSlopeMemSlice F.range hx β)
  packingSize : ℕ+
  packing : Dimers.PlaneHoneycombMatching
  sites : ℕ ≃ HexCoord
  parameter : DressedSourceParameter MP.s₀.val MP.bStar
  chart : ∃ (hbStar : 0 < MP.bStar)
      (W : DressedSourceWitness (kasteleynDressedDispersionSourceData w))
      (hs : MP.s₀.val ≤ dressedSourceFastScale (kasteleynDressedDispersionSourceWith w W))
      (hbsmall : MP.bStar ≤ dressedSourceFastScale (kasteleynDressedDispersionSourceWith w W)),
    let family := kasteleynMovingFastFamilyOf w W MP.s₀ MP.bStar hbStar hs hbsmall
    let setup := sourceFastSetup family parameter
    (∀ y' x, fast.covariance.kernel y' x = dressedSourceFastSpatialMatrixElement family y' x) ∧
    movingFirstStepFermiPoints family parameter = cutoff.shell.p ∧
    (∀ k, cutoff.shell.D k = physicalDressedDispersion setup k) ∧
    (∀ q, cutoff.A q = physicalDispersionCoordinateMap setup q) ∧
    (∀ q, cutoff.shell.chi q = setup.chi q)
  separation : ∀ ω ω', ω ≠ ω' →
    2 * MP.r.val < momentumTorusDistance (cutoff.shell.p ω) (cutoff.shell.p ω')
  finite : anchoredKernelNorm
    (movingFirstStepSignedKernel split fast packingSize packing 1 sites parameter) MP.a MP.c ≠ ⊤
  compensated : matched.InitialFromCompensated
    (movingFirstStepPhysicalInteraction split packingSize packing fast parameter sites
      MP.a MP.c MP.r cutoff.shell.p separation finite).toJetKernel MP.s₀.val parameter.val
  second_cumulant : ∀ e : Fin 2 → CoefficientRgEdge,
    Complex.ofReal (coefficientRgEdgeCumulant ν 2 e) =
      coefficientRgProducerResponse cutoff matched.normalizedShells matched.prescribedHistory
        matched.initialInteraction
        (movingFirstStepBulkKernel split fast packingSize packing sites parameter) 2 e

namespace Packet8SelectedMemberAt

variable [LinearOrder FieldOccurrence]
variable {F : Weak51.Family} {β x y : ℝ} {hb : β ∈ (F.D.slice β).betaRange}
variable {hx : (x, y) ∈ F.K}
variable {w : LiquidHoneycombWeights} {ν : StationaryErgodicLozengeLaw}
variable {MP : CoefficientRgMatchedFlowParameters}

/-- The diagonal physical density readout of the selected normalized recursion,
in the positive unit logarithmic source direction at the edge `(0,r)`. -/
noncomputable def density (M : Packet8SelectedMemberAt hb hx w ν MP)
    (j : ℕ) (r : Fin 3) (ω : Fin 2) : ℂ :=
  let e : CoefficientRgEdge := (0, r)
  let A : CoefficientRgFiniteSource {e} := fun _ => 1
  let bulk := movingFirstStepBulkKernel M.split M.fast M.packingSize M.packing M.sites M.parameter
  coefficientRgPhysicalSourceReadout M.cutoff M.matched
    (coefficientRgFirstStepSourceField bulk M.cutoff.shell.p) A j ω ω

/-- The tested increment pair on the selected law is the selected producer's
quadratic source derivative with the same ordered edge phase. When the edges
coincide the two derivative directions coincide as well. -/
theorem testedPair_eq_producerResponse (M : Packet8SelectedMemberAt hb hx w ν MP)
    (p : Plane) (x y : HexCoord) (i j : Fin 2) :
    (∫ m, heightTestPhase p (x - y) *
      (heightTestPhase p (packet8HeightAnchor i - packet8HeightAnchor j) *
        ((packet8HeightIncrement ν m x i * packet8HeightIncrement ν m y j : ℝ) : ℂ))
      ∂ν.measure) =
      heightTestPhase p ((packet8HeightEdge x i).1 - (packet8HeightEdge y j).1) *
        coefficientRgProducerResponse M.cutoff M.matched.normalizedShells
          M.matched.prescribedHistory M.matched.initialInteraction
          (movingFirstStepBulkKernel M.split M.fast M.packingSize M.packing M.sites M.parameter)
          2 ![packet8HeightEdge x i, packet8HeightEdge y j] := by
  rw [packet8HeightPair_tested, integral_const_mul, integral_complex_ofReal,
    packet8CenteredEdgePair_integral_eq_cumulant, M.second_cumulant]

end Packet8SelectedMemberAt

/-- At the member chosen with the law (§5.7.1 [`sec:sharp-source-flow`]).
The estimates apply to the fixed reference run and to the physical density of
that member. The two limiting amplitudes are the only existential readouts. -/
structure Packet8SelectedDensityAt [LinearOrder FieldOccurrence]
    {F : Weak51.Family} {β x y : ℝ} {hb : β ∈ (F.D.slice β).betaRange}
    {hx : (x, y) ∈ F.K}
    {w : LiquidHoneycombWeights} {ν : StationaryErgodicLozengeLaw}
    {MP : CoefficientRgMatchedFlowParameters} (M : Packet8SelectedMemberAt hb hx w ν MP)
    (R : Packet8ReferenceDensityHistory M.cutoff) (C : ℝ) where
  coupling_small : |R.coupling M.matched.flow.lambdaLimit| ≤ C * M.matched.dBeta
  quartic_match : Tendsto (R.quartic (R.coupling M.matched.flow.lambdaLimit)) atTop
    (𝓝 M.matched.flow.lambdaLimit)
  initial_density_ne_zero : ∀ ω, R.rawDensity (R.coupling M.matched.flow.lambdaLimit) 0 ω ≠ 0
  b : Fin 2 → ℂ
  c : Fin 3 → Fin 2 → ℂ
  b_ne_zero : ∀ ω, b ω ≠ 0
  b_close : ∀ ω, ‖b ω - 1‖ ≤ C * M.matched.dBeta
  q_close : ∀ j ω,
    ‖R.density (R.coupling M.matched.flow.lambdaLimit) j ω - b ω‖ ≤
      C * M.matched.dBeta * (2 : ℝ) ^ (-(j : ℝ) / 2)
  transfer : ∀ j r ω,
    ‖M.density j r ω - c r ω * R.density (R.coupling M.matched.flow.lambdaLimit) j ω‖ ≤
      C * M.matched.dBeta * (2 : ℝ) ^ (-(j : ℝ) / 32)
  c_close : ∀ r ω,
    let p := if ω = 0 then M.matched.pPlus else M.matched.pMinus
    let pHeight := packet8ModeMomentum (WithLp.toLp 2 ![p.1, p.2])
    let d := honeycombNeighborCoord (0, 0) r
    ‖c r ω - (coefficientRgLiquidEdgeWeight w r : ℂ) *
      Complex.exp (-Complex.I * (heightTestAngle pHeight d : ℂ))‖ ≤ C * M.matched.dBeta

/-- Ward parameters at the reference run's selected coupling in the adapted
cutoff chart. -/
noncomputable def Packet8ReferenceDensityHistory.wardParameters {D : AdaptedInfraredCutoffData}
    (R : Packet8ReferenceDensityHistory D) (physicalQuarticLimit : ℝ) : GMT20WardTorusParameters :=
  { referenceLatticeDimerFixedWardParameters D with
    bareQuartic := R.coupling physicalQuarticLimit / (referenceLatticeOrientedMatrix D).det }

/-- The two outputs, on the same selected law and dispersion.
The lattice logarithmic variance and the compact-test covariance use
the same inverse transpose as the Schwartz cell-test limit. -/
def Packet8HeightCovarianceAt (ν : StationaryErgodicLozengeLaw)
    (AD : Plane ≃ₗ[ℝ] Plane) : Prop :=
  ∃ (a : ℝ) (Ld : Plane ≃ₗ[ℝ] Plane),
    HmsosDiagonalCovarianceParameters (hmsosDiagonalHeightLaw ν) a AD Ld ∧
    CoefficientRgLogHeightVariance (hmsosDiagonalHeightLaw ν) a AD Ld ∧
    (∀ F G : 𝓢(Plane, ℝ), (∫ u, F u) = 0 → (∫ u, G u) = 0 →
      (∀ k : ℕ+, Integrable (fun h =>
        TiltedIsing.testPairing (hmsosDiagonalHeightLaw ν : Measure _) k F h *
        TiltedIsing.testPairing (hmsosDiagonalHeightLaw ν : Measure _) k G h)
        (hmsosDiagonalHeightLaw ν : Measure _)) ∧
      Tendsto (fun k : ℕ+ => Complex.ofReal (∫ h,
        TiltedIsing.testPairing (hmsosDiagonalHeightLaw ν : Measure _) k F h *
        TiltedIsing.testPairing (hmsosDiagonalHeightLaw ν : Measure _) k G h
          ∂(hmsosDiagonalHeightLaw ν : Measure _))) atTop
        (𝓝 (diagonalHeightFourierCovariance a AD F G))) ∧
    HmsosDiagonalHeightSecondMoment ν

/-- Exports one member for its law witness at each admitted
temperature and slope. The choice of matched history precedes both named
premises, including the response data in the law witness. -/
structure Packet8LawSelection [LinearOrder FieldOccurrence] (F : Weak51.Family)
    (MP : CoefficientRgMatchedFlowParameters) where
  threshold : ℝ
  lawAndWeight : ∀ β : ℝ, threshold ≤ β → β ∈ (F.D.slice β).betaRange →
    ∀ x y : ℝ, (x, y) ∈ F.K → StationaryErgodicLozengeLaw × LiquidHoneycombWeights
  member : ∀ β : ℝ, ∀ hβ : threshold ≤ β, ∀ hb : β ∈ (F.D.slice β).betaRange,
    ∀ x y : ℝ, ∀ hx : (x, y) ∈ F.K,
    let selected := lawAndWeight β hβ hb x y hx
    Packet8SelectedMemberAt hb hx selected.2 selected.1 MP

/-- General-family packet target (Corollary 5.57 [`cor:height-covariance-limit`] and the real-point
moment in the weak RG consumer). Specialize `reference` to the native export. The reference run and the precede the cold
threshold. The two named premises concern the selected law and its member. -/
def Packet8HeightCovarianceStatement [LinearOrder FieldOccurrence]
    (reference : (D : AdaptedInfraredCutoffData) → Packet8ReferenceDensityHistory D) : Prop :=
  ∀ (F : Weak51.Family) (hF : Weak51.Admissible F),
    ∀ C₀ c₀ C₁ Cr s₀ C₇ : ℝ, 0 < C₀ → 0 < c₀ → 0 < C₁ → 0 < Cr → 0 < s₀ → 0 < C₇ →
    ∀ (MP : CoefficientRgMatchedFlowParameters) (S : Packet8LawSelection F MP),
    ∃ β₀ : ℝ, 0 < β₀ ∧ ∃ h₀ : S.threshold ≤ β₀,
      ∀ β : ℝ, ∀ hβ : β₀ ≤ β, ∀ hb : β ∈ (F.D.slice β).betaRange,
      ∀ x y : ℝ, ∀ hx : (x, y) ∈ F.K,
      let selected := S.lawAndWeight β (h₀.trans hβ) hb x y hx
      let M := S.member β (h₀.trans hβ) hb x y hx
      ∀ (_hLaw : Packet8SelectedLawAt F hb hx hF.1 C₀ c₀ C₁ Cr s₀ selected.2 selected.1),
      ∀ (_hDensity : Packet8SelectedDensityAt M (reference M.cutoff) C₇),
        Packet8HeightCovarianceAt selected.1
          (packet8ModeMomentum.toLinearEquiv.trans M.matched.dispersion.AD)

end TiltedIsing.Impl.RG

end
