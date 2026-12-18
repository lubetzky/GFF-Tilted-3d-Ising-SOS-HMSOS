-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.V2.CoefficientRgProjection
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorHeightNativeMember
public import TiltedIsing.Impl.RG.HeightMomentumConvention
public import TiltedIsing.Impl.RG.NativeSourceShellRadiusByEdgeSet
public import TiltedIsing.Impl.RG.DensitySelectedEnvelopeCaps
public import TiltedIsing.Impl.RG.CoefficientRgMovingSourceTaylor
public import TiltedIsing.Impl.Transfer.HmsosCanonicalLawSourceGerm
public import TiltedIsing.Impl.Transfer.HmsosDiagonalFiniteCellPairing
public import TiltedIsing.Impl.Transfer.HmsosLeafSpectralVariance
public import Mathlib.MeasureTheory.Measure.Tight
import TiltedIsing.Impl.V2.CoefficientRgCoreFromGMT17

/-!
# The full coefficient theorem and height corollary

Theorem 5.1 [`thm:coefficient-rg`]; Corollary 5.57 [`cor:height-covariance-limit`].
The two coordinates of K are winding slopes, with density given by
`coefficientRgDensity`. -/

@[expose] public section

open MeasureTheory Filter Topology
open scoped ContDiff ComplexConjugate SchwartzMap Classical

namespace TiltedIsing.V2

open TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Weak51 TiltedIsing.Impl.Height
open TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Transfer

local notation "Plane" => EuclideanSpace ℝ (Fin 2)
local notation "Height" => (ℤ × ℤ → ℤ)

/-- Canonical convergence at one fixed liquid weight, Theorem 5.1 [`thm:coefficient-rg`].
Require an actual cofinal sequence and convergence on every such sequence. -/
def CanonicalLimitV2_1 (D : RGAdmissible (ℝ × ℝ)) {β : ℝ} (hb : β ∈ D.betaRange)
    {ξ : ℝ × ℝ} (hξ : ξ ∈ D.parameterRange) (w : LiquidHoneycombWeights)
    (ν : StationaryErgodicLozengeLaw) : Prop :=
  CoefficientRgCanonicalInfiniteVolumeLaw D hb hξ w ν ∧
  ∀ (U : ℕ+ → RGTorusShape) (hU : ∀ k, U k ∈ D.tori),
    Tendsto (fun k => ((U k).scale : ℕ)) atTop atTop →
    ∃ hn : ∀ k, Nonempty (RGTorusPerfectEdgeMatching (U k)),
      ∀ (S : Finset HexVertex) (η : S → Fin 3),
        Tendsto (fun k => coefficientRgCanonicalCylinderMass
          (coefficientRgCanonicalLaw D hb hξ (U k) (hU k) w (hn k)) S η) atTop
          (𝓝 (ν.measure.real {M | ∀ v : S, M.val v.val = η v}))

/-- The actual UV plus shell sum and the analytic log of the occupied-edge
MGF give the same labelled derivatives, including repeated edges
(Theorem 5.1 [`thm:coefficient-rg`]; Theorem 5.34 [`thm:bulk-source-functional`]). -/
def BulkSourceV2_1 {F : Family} {β x y d : ℝ}
    {hb : β ∈ (F.D.slice β).betaRange} {hx : (x, y) ∈ F.K}
    {w : LiquidHoneycombWeights} (T : Packet8NativeTrajectoryAt hb hx w d)
    (ν : StationaryErgodicLozengeLaw) : Prop :=
  ∀ E : Finset CoefficientRgEdge,
    let g := Complex.log ∘ hmsosPlaneSourceMgf ν.measure E
    let f := T.sourceLimit (E := E)
    AnalyticAt ℂ g 0 ∧ AnalyticAt ℂ f 0 ∧
    (∀ᶠ u : CoefficientRgFiniteSource E in 𝓝 0,
      Summable (fun j => ‖T.shellSource j u‖) ∧ g u = f u) ∧
    ∀ m : ℕ, 1 ≤ m → ∀ (e : Fin m → CoefficientRgEdge) (he : ∀ i, e i ∈ E),
      let v := fun i => Pi.single (⟨e i, he i⟩ : E) (1 : ℂ)
      (coefficientRgEdgeCumulant ν m e : ℂ) = iteratedFDeriv ℂ m g 0 v ∧
      (coefficientRgEdgeCumulant ν m e : ℂ) = iteratedFDeriv ℂ m f 0 v

/-- Uniform response estimates in the diameter of the black endpoints
(Theorem 5.1 [`thm:coefficient-rg`]). -/
def EdgeDecayV2_1 (ν : StationaryErgodicLozengeLaw) (C s₀ : ℝ) : Prop :=
  (∀ m : ℕ, 2 ≤ m → ∀ e : Fin m → CoefficientRgEdge,
    |coefficientRgEdgeCumulant ν m e| ≤ (m.factorial : ℝ) * C ^ m *
      (1 + s₀ * coefficientRgEdgeTupleDiameter e) ^ (-(3 / 4 : ℝ))) ∧
  ∀ e : Fin 2 → CoefficientRgEdge,
    |coefficientRgEdgeCumulant ν 2 e| ≤ C *
      (1 + s₀ * coefficientRgEdgeTupleDiameter e) ^ (-(3 / 2 : ℝ))

/-- Tightness of the pinned fields in the frozen local spaces at every
positive order (Corollary 5.57 [`cor:height-covariance-limit`]; the proof of Corollary 5.57 [`cor:height-covariance-limit`]). -/
def LocalTightnessV2_1 {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    (X : ℕ+ → (Plane → ℝ) → Ω → ℝ) : Prop :=
  ∀ ψ : Plane → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ →
    (∫ u, ψ u) = 1 → (∀ u, 0 ≤ ψ u) →
  ∀ χ, IsWindowCutoff χ → ∀ s : ℝ, 0 < s →
    ∃ Y : ℕ+ → Ω → LocalField s χ,
      (∀ k, AEMeasurable (Y k) P) ∧
      (∀ k j i, ∀ᵐ z ∂P, (Y k z).coord j i = X k (pinnedMode s ψ χ j i) z) ∧
      IsTightMeasureSet (Set.range fun k => P.map (Y k))

/-- The covariance limit for a specified field on real Schwartz tests
(Corollary 5.57 [`cor:height-covariance-limit`]). -/
def SchwartzCovarianceV2_1 {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    (X : ℕ+ → (Plane → ℝ) → Ω → ℝ) (a : ℝ) (A : Plane ≃ₗ[ℝ] Plane) : Prop :=
  ∀ f g : 𝓢(Plane, ℝ), (∫ u, f u) = 0 → (∫ u, g u) = 0 →
    (∀ k, MemLp (X k f) 2 P ∧ Integrable (fun z => X k f z * X k g z) P) ∧
    Tendsto (fun k => Complex.ofReal (∫ z, X k f z * X k g z ∂P)) atTop
      (𝓝 (diagonalHeightFourierCovariance a A f g))

/-- The Fourier integral is the covariance of the pulled-back standard GFF
(Corollary 5.57 [`cor:height-covariance-limit`]). Both integral formulas must exist. -/
def FourierNormalizationV2_1 (a : ℝ) (A L : Plane ≃ₗ[ℝ] Plane) : Prop :=
  ∀ f g : 𝓢(Plane, ℝ), (∫ u, f u) = 0 → (∫ u, g u) = 0 →
    let K := fun x y => f x * g y * (-(2 * Real.pi)⁻¹ * Real.log ‖L x - L y‖)
    Integrable (fun p => logKernelFourierTransform f p *
      conj (logKernelFourierTransform g p) / (‖A p‖ ^ 2 : ℝ)) ∧
    (∀ᵐ x ∂volume, Integrable (K x)) ∧ Integrable (fun x => ∫ y, K x y) ∧
    diagonalHeightFourierCovariance a A f g =
      (gffCovariance (Real.sqrt (a / |LinearMap.det A.toLinearMap|)) L f g : ℂ)

/-- The cell sum of Corollary 5.57 [`cor:height-covariance-limit`] is absolutely convergent almost surely.
Its laws are tight modulo constants (Corollary 5.57 [`cor:height-covariance-limit`]). -/
def CellFieldV2_1 (μ : ProbabilityMeasure Height) (a : ℝ) (A : Plane ≃ₗ[ℝ] Plane) : Prop :=
  let P := (μ : Measure Height)
  (∀ (k : ℕ+) (f : 𝓢(Plane, ℝ)), (∫ u, f u) = 0 → ∀ᵐ h ∂P,
    Summable (fun x => heightTestWeight k f x * coefficientRgCenteredHeight μ x h)) ∧
  SchwartzCovarianceV2_1 P (testPairing P) a A ∧ LocalTightnessV2_1 P (testPairing P)

/-- The affine lift on the elementary triangles, paired at scale k with
the same Euclidean tests (Corollary 5.57 [`cor:height-covariance-limit`]; the proof of Corollary 5.57 [`cor:height-covariance-limit`]). -/
noncomputable def affinePairingV2_1 (ν : StationaryErgodicLozengeLaw)
    (k : ℕ+) (f : Plane → ℝ) (M : PlaneHoneycombMatching) : ℝ :=
  hmsosDiagonalSurfaceInterpolationPairing ν M
    (f ∘ coordinateChangeEuclideanProductMeasurableEquiv.symm) (k : ℝ)

/-- Existence of the affine integrals and both conclusions of Corollary 5.57 [`cor:height-covariance-limit`]. -/
def AffineFieldV2_1 (ν : StationaryErgodicLozengeLaw) (a : ℝ) (A : Plane ≃ₗ[ℝ] Plane) : Prop :=
  (∀ (k : ℕ+) (f : 𝓢(Plane, ℝ)), (∫ u, f u) = 0 → ∀ᵐ M ∂ν.measure,
    Integrable (fun t => quantitativeCoordinateChangeG ν M t *
      f (coordinateChangeEuclideanProductMeasurableEquiv.symm
        (coordinateChangeRescale (k : ℝ) t)))) ∧
  SchwartzCovarianceV2_1 ν.measure (affinePairingV2_1 ν) a A ∧
  LocalTightnessV2_1 ν.measure (affinePairingV2_1 ν)

/-- The diagonal height of the selected law at its matched differential.
The variance error is uniform in the site at this law (Theorem 5.1 [`thm:coefficient-rg`]; Theorem 5.54 [`thm:height-spectral-density`]; Corollary 5.57 [`cor:height-covariance-limit`]). -/
def DiagonalHeightV2_1 (ν : StationaryErgodicLozengeLaw) (A : Plane ≃ₗ[ℝ] Plane) : Prop :=
  let μ := hmsosDiagonalHeightLaw ν
  HmsosDiagonalHeightSecondMoment ν ∧
  ∃ (d : Plane → ℝ) (a : ℝ) (L : Plane ≃ₗ[ℝ] Plane),
    Measurable d ∧ CenteredHeightScalarSpectralDensity μ d a A ∧
    HmsosInverseTranspose A L ∧ CoefficientRgLogHeightVariance μ a A L ∧
    let σ := Real.sqrt (a / |LinearMap.det A.toLinearMap|)
    0 < σ ∧ HasGFFScalingLimit μ σ L ∧ LocalGffLimit μ σ L ∧
    FourierNormalizationV2_1 a A L ∧ CellFieldV2_1 μ a A ∧ AffineFieldV2_1 ν a A

/-- One sector limit, liquid weight and matched trajectory per temperature
and slope (Theorem 5.1 [`thm:coefficient-rg`]; Theorem 5.29 [`thm:matched-bulk-flow`]; Theorem 5.44 [`thm:fixed-sector-limit`]). The compact set of
tuned weights and the bounds precede temperature and slope. -/
def SectorHeightV2_1 (F : Family) : Prop :=
  ∃ W : CoefficientRgCompactLiquidWeightSet, ∃ C s₀ B q M : ℝ,
    0 < C ∧ 0 < s₀ ∧ 0 < B ∧ 0 < q ∧ 0 < M ∧
    ∀ᶠ β : ℝ in atTop, ∃ hb : β ∈ (F.D.slice β).betaRange,
    ∀ x y : ℝ, ∀ hx : (x, y) ∈ F.K,
      let D := F.D.slice β
      let hξ := coefficientRgSlopeMemSlice F.range hx β
      let d := coefficientRgMovingScale B q β
      ∃ ν : StationaryErgodicLozengeLaw,
        CoefficientRgPrescribedSectorLocalLimit D hb x y hξ ν ∧
        (∀ ν', CoefficientRgPrescribedSectorLocalLimit D hb x y hξ ν' → ν' = ν) ∧
        HmsosMixingLozengeLaw ν ∧
        (∀ i, lozengeOrientationDensity ν i = coefficientRgDensity x y i) ∧
        ∃ (w : W.weights) (T : Packet8NativeTrajectoryAt hb hx w.val d),
          CanonicalLimitV2_1 D hb hξ w.val ν ∧
          (letI : LinearOrder FieldOccurrence :=
             inferInstanceAs (LinearOrder (Fin 4 ×ₗ (ℤ ×ₗ ℤ)))
           T.IsMatched ∧ T.SourceShellSummabilityByEdgeSet ∧
           (∀ U : Finset FieldOccurrence, U.Nonempty → FirstTreePhysicalSupport U →
             let n := firstTreeSupportWindowSize T.sites U
             let v := firstTreeWindowLabels T.sites n U
             Summable (fun i => ‖(TiltedIsing.Impl.Grassmann.monomialBasis n).coord v
               (firstStepFamilyCanonicalSourceSeriesTerm T.split T.packetOne.packingSize
                 (T.packetOne.packing T.weight) (T.packetOne.K T.weight) T.parameter
                 (fun _ => 1) 1 (firstTreeWindowSite T.sites n) i)‖)) ∧
           (∃ r : ℝ, 0 < r ∧ ∀ E, MovingFirstStepSourceDoubleSummable T.split
             (T.packetOne.K T.weight) T.packetOne.packingSize
             (T.packetOne.packing T.weight) T.sites T.parameter r E) ∧
           (∃ (a c K : P188.Pos) (r : NNReal), 0 < r ∧ P188.Corrected T a c K r) ∧
           ∃ (J : JetFlowConstants) (b m k p l : ℝ), 0 < l ∧ 0 < m ∧
             J.c₁ / J.cΓ * (m * coefficientRgMovingScale B q β) ≤ 1 / 4 ∧
             Packet8SelectedCausalFlowCaps T J b m k p l ∧ Packet8SelectedRunningDisc T J) ∧
          physicalChartParameterNorm T.parameter.val ≤ M * d ∧
          BulkSourceV2_1 T ν ∧ EdgeDecayV2_1 ν C s₀ ∧
          DiagonalHeightV2_1 ν (packet8HeightDispersionOfChart T.native)

/-- Theorem 5.1 and the height covariance corollary (Theorem 5.1 [`thm:coefficient-rg`]; Corollary 5.57 [`cor:height-covariance-limit`]). The marked envelope conclusion ranges over every supplied
collection and every fixed compact set of liquid weights. -/
def CoefficientRgTheoremV2_1 : Prop :=
  ∀ F : Family, ∀ hF : Admissible F,
    SectorHeightV2_1 F ∧
    CoefficientRgMarkedEnvelopeTailCompletionStatement F.D F.K hF.1 F.range

/-- The map used at Theorem 5.1 [`thm:coefficient-rg`] is the plus differential of the
physical dressed dispersion, in diagonal coordinates. -/
theorem heightDifferentialV2_1 {F : Family} {β x y d : ℝ}
    {hb : β ∈ (F.D.slice β).betaRange} {hx : (x, y) ∈ F.K}
    {w : LiquidHoneycombWeights} (T : Packet8NativeTrajectoryAt hb hx w d) :
    let D := physicalDressedDispersion (sourceFastSetup (T.packetOne.fast T.weight) T.parameter)
    let p := T.native.shell.p
    let J := T.native.shell.differential
    p 0 ≠ p 1 ∧ (∀ i, D (p i) = 0 ∧ HasFDerivAt D (J i) (p i) ∧ Function.Bijective (J i)) ∧
    ∀ v : Plane, heightComplexForm (packet8HeightDispersionOfChart T.native) v =
      J 0 (v 0, -v 1) := by
  intro D p J
  have hD : D = T.native.shell.D :=
    funext fun k => ((T.packetOne.chart T.weight T.parameter).2.2.1 k).symm
  rw [hD]
  exact ⟨T.native.shell.p_ne, fun i => ⟨T.native.shell.zero i,
    T.native.shell.hasDifferential i, T.native.shell.differential_bijective i⟩,
    heightComplexForm_dispersionOfChart T.native⟩

/-- Recover the projection, including the variance convention. -/
theorem coefficientRgTheoremV2_of_v2_1 (h : CoefficientRgTheoremV2_1) :
    CoefficientRgTheoremV2 := by
  intro F hF
  obtain ⟨hmain, hmarks⟩ := h F hF
  obtain ⟨W, _, _, _, _, _, _, _, _, _, _, hβ⟩ := hmain
  constructor
  · filter_upwards [hβ] with β hb'
    obtain ⟨hb, hall⟩ := hb'
    intro x y hx
    obtain ⟨ν, hlim, _, hmix, _, _, T, _, _, _, _, _, hν, d, a, L, _, hd, _, hv,
      hσ, hg, hl, _⟩ := hall x y hx
    exact ⟨hb, ν, hlim, hmix, hν, _, hσ, L, tied_of_card _ a _ L hd.amplitude_pos hv, hg, hl⟩
  · intro m _
    obtain ⟨C, c, b, hC, hc, _, ht⟩ := hmarks W m
    refine ⟨C, c, hC, hc, ?_⟩
    filter_upwards [eventually_ge_atTop b] with β hβ
    intro hb
    obtain ⟨N, _, hsec⟩ := ht β hβ hb
    exact ⟨N, hsec⟩


end TiltedIsing.V2

end
