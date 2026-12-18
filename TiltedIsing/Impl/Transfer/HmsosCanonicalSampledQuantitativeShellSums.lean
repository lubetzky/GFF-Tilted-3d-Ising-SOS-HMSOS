-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.HmsosCanonicalLocalLimitLaw
public import TiltedIsing.Impl.Transfer.HmsosCanonicalSampledFiniteSelection
public import TiltedIsing.Impl.Transfer.HmsosLastModeTupleCertificate
public import TiltedIsing.Impl.Transfer.LastModeF54SampledQuantitativeIncomingCorrected
public import TiltedIsing.Impl.Transfer.HmsosCanonicalSampledFinitePhysicalSums
public import TiltedIsing.Impl.Transfer.HmsosCanonicalSampledShellPhysicalFrame
public import TiltedIsing.Impl.Transfer.HmsosCanonicalSampledSourceGridSeed
public import TiltedIsing.Impl.Transfer.LastModeF54SampledSourceSpatial
import TiltedIsing.Impl.Transfer.LastModeF54SampledIncomingAction
import TiltedIsing.Impl.Transfer.LastModeMovingUltravioletOrderedRows

/-! # The exact quantified shell input on the selected incoming frame -/

public section

namespace TiltedIsing.Impl.Transfer

open RG Dimers Lozenge Grassmann
open scoped Classical FirstSourceGaussianBanach

set_option backward.isDefEq.respectTransparency false in
/-- Express the quantitative chart's projected identities using the
physical shell carrier and the full mark carrier at zero source. The
chosen chart is the one that carries the E2 estimates (Lemma 5.36 [`lem:finite-size-source-kernels`]; the proof of Proposition 5.37 [`prop:last-mode-source-formula`]). -/
theorem LastModeSampledQuantitativeIncomingChartAt.physical_corrected_readout
    {Ξ : Type} [TopologicalSpace Ξ] {F : RGAdmissible Ξ} {T : RGTorusShape} {y : Fin 3 → ℂ}
    {β : ℝ} {ξ : Ξ} {hT : T ∈ F.tori} {hy : IsUnitTwist y} {S : LastModeMovingCoordinates T y}
    {D : AdaptedInfraredCutoffData} {H : SourceCriticalHistory}
    {cut : TorusFirstStepCutoff} {r : ℝ} {n d : ℕ}
    {out : Fin (2 * n) ≃ QuotientHexVertex (rgPeriodLattice T.basis)}
    {grid : Fin d ≃ FiniteVolumeBBFGrid (torusFirstStepModePeriodLattice T)}
    {C : JetFlowConstants} {V δ : ℝ} {interaction : JetKernel D.shell.p}
    {bounds : LastModeSampledIncomingBounds}
    (h : LastModeSampledQuantitativeIncomingChartAt β ξ hT hy S D H cut r out grid C V interaction δ bounds) :
    let Γ := torusFirstStepModePeriodLattice T
    let θ := (torusFirstStepOrientationCharacter y)⁻¹
    let τ := finiteVolumeBBFFlavorTwist D.shell.p θ
    let G := hmsosSampledShell_physicalGrid D H Γ θ grid
    let cov := witnessMovingPhysicalSiteCovariance T S.family S.member y
    let order := firstSourceOrdinaryLogCoefficient
      (firstSourceExternalMomentSeries (externalCovarianceFunctional cov)
        (lastModeSampledSourceSpatialInput F β ξ hT cut y r out Finset.univ 0))
    let W := ∑' j, order j
    let φ := lastModeSpatialGridMap y (r / Real.sqrt cut.cutoff.d.val)
      (r * Real.sqrt cut.cutoff.d.val) out grid D.shell.p
    let a i := witnessMovingCompensatingJet (sourceFastSetup S.family S.member)
      (torusFirstStepActualModeMomentum y (grid i).2⁻¹)
    let seed := ExteriorAlgebra.map ((firstBulkDualGeneratorMap d).comp φ)
      (W - grassmannScalarPart n W • 1) + bilinearForm d (Matrix.diagonal a)
    let J := S.J + 1
    let project j := ExteriorAlgebra.map (finiteVolumeActiveModeProjection (G.active j))
    let U := h.corrected
    let read j := finiteVolumeBBFGridChartPolynomial Γ D.shell.p τ grid (C.κ / 2) C.ρ
      (infraredScale D.shell j) (U j)
    (∀ j ≤ J, WitnessGridChartBalanced (U j)) ∧ ‖U J‖ ≤ V ∧
    project J (G.action seed J) = project J (read J) ∧
    (∀ j < J, project j (G.action seed j + bilinearForm d (G.kinetic j)) = project j (read j)) ∧
    ∀ b, Summable (fun j => ‖(monomialBasis n).coord b (order j)‖) := by
  intro Γ θ τ G cov order W φ a seed J project U read
  have hG : G = lastModeSampledIncomingShells D H Γ θ grid := rfl
  have hOrder : order = S.ultravioletSiteLog β ξ hT cut r out := by
    unfold order LastModeMovingCoordinates.ultravioletSiteLog
    rw [lastModeSampledSourceSpatialInput_zero]
  simpa only [project, read, seed, W, hG, hOrder] using h.corrected_readout

/-- Quantify the four physical shell sums on the actual selected member.
The recurrence constants and rate precede temperature, slopes and
weights. The signed UV order and the corrected chart are fixed by the
same incoming polynomial witness (the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]; the proof of Proposition 5.37 [`prop:last-mode-source-formula`]). -/
@[expose] def HmsosSampledFiniteQuantitativeShellSums
    {K : Set (ℝ × ℝ)} {hK : CompactPositiveSlopes K} {W : CoefficientRgCompactLiquidWeightSet}
    (B : HmsosCanonicalPhysicalBulkFamily K hK W) {cap extExponent extBound : ℝ}
    (F : HmsosSampledNormalizationFirstStep (pressureWeightCoordinates '' W.weights)
      cap extExponent extBound) (ord : LinearOrder FieldOccurrence)
    (hAt : ∀ β hlarge hβ ξ hξ w hw,
      let Q := B.bulk β hlarge hβ ξ hξ w hw
      Q.ord = ord ∧ HmsosCanonicalSampledBulkFrameAt F
        ⟨pressureWeightCoordinates w, ⟨w, hw, rfl⟩⟩ Q)
    (data : HmsosSampledStoppedNormalizationData) (Kmass : ℝ)
    (bounds : LastModeSampledIncomingBounds)
    (Nseed : ℝ → Finset CoefficientRgEdge → ℕ) : Prop :=
  letI := ord
  let δ := coefficientRgMovingScale B.MP.Cd B.MP.cd
  ∃ (βshell : ℝ) (Nrows : ℝ → Finset CoefficientRgEdge → ℕ)
    (b c c' η L : ℝ) (B₀ B₁ Pbound Cvac : Finset CoefficientRgEdge → ℝ),
    0 < c' ∧ c' < c ∧ 0 < η ∧ 0 ≤ L ∧
    (∀ E, 0 ≤ B₀ E) ∧ (∀ E, 0 ≤ B₁ E) ∧ (∀ E, 0 ≤ Pbound E) ∧ (∀ E, 0 ≤ Cvac E) ∧
    ∀ β hlarge hβ ξ hξ w hw, βshell ≤ β →
      let Q := B.bulk β hlarge hβ ξ hξ w hw
      let v : pressureWeightCoordinates '' W.weights := ⟨pressureWeightCoordinates w, ⟨w, hw, rfl⟩⟩
      let M := (hAt β hlarge hβ ξ hξ w hw).2.choose
      ∀ {N₀ : ℕ}
        (read : LastModeSampledStoppedReadoutWithQuantitativeIncomingAt hβ
          (coefficientRgMemSliceParameterRange (FH K hK) hξ β) v.val M N₀ data.lo.val data.C
          (δ β) data.Cr data.Cu (F.cut v) B.MP.c.val (Kmass * δ β) bounds)
        (T : RGTorusShape) (hT : T ∈ ((FH K hK).slice β).tori) (hN : N₀ ≤ T.scale)
        (y : Fin 3 → ℂ) (hy : IsUnitTwist y)
        (E : Finset CoefficientRgEdge) (A : CoefficientRgFiniteSource E),
        max (Nseed β E) (Nrows β E) ≤ T.scale → ‖A‖ ≤ B.r E →
      let S := (read.2.2 T hT hN y hy).choose
      let incoming := read.incoming T hT hN y hy
      let U := incoming.corrected
      let D := M.chart
      let Γ := torusFirstStepModePeriodLattice T
      let θ := (torusFirstStepOrientationCharacter y)⁻¹
      let τ := finiteVolumeBBFFlavorTwist D.shell.p θ
      let site := (Fintype.equivFin (FiniteVolumeBBFGridLeg Γ)).symm
      let grid := (Fintype.equivFin (FiniteVolumeBBFGrid Γ)).symm
      let out := torusFirstStepImageSiteEquiv T
      let G := hmsosSampledShell_physicalGrid D M.history Γ θ grid
      let order a := firstSourceOrdinaryLogCoefficient
        (firstSourceExternalMomentSeries
          (externalCovarianceFunctional (witnessMovingPhysicalSiteCovariance T S.family S.member y))
          (lastModeSampledSourceSpatialInput ((FH K hK).slice β) β ξ hT (F.cut v) y B.MP.c.val
            out Finset.univ a))
      let log a := ∑' j, order a j
      let raw := hmsosSampledUVAbsoluteWordCoefficient y B.MP.c.val out
        (log (torusFirstStepProjectSources T E A) - log 0)
      let K₀ := hmsosSampledShell_alternatingAbsoluteRow Γ raw
      HmsosSampledFinitePhysicalShellSumsAt Γ τ grid site G (data.C.κ / 2) data.C.ρ
        (infraredScale D.shell) U K₀ D.shell (T.scale : ℝ) (S.J + 1)
        b c c' (B₀ E) (B₁ E) L η (Pbound E) (Cvac E)
        (fun j => (Q.response.sourceFunctional E).scaleTerm j A)

end TiltedIsing.Impl.Transfer
