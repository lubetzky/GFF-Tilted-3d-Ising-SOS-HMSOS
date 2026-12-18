-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3PartitionExportPreparedStop
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceTerminalUVChartStoppedS8TerminalGeometry

public section

namespace TiltedIsing.Impl.RG.Packet3

open Dimers Grassmann Lozenge Transfer Weak51
open scoped FirstSourceGaussianBanach

noncomputable section

local instance balancedTerminalBerezinRing : IsTopologicalRing (Algebra 2) :=
  @NonUnitalSeminormedRing.toIsTopologicalRing (Algebra 2) inferInstance

local instance balancedTerminalBerezinSMul : ContinuousSMul ℂ (Algebra 2) :=
  (IsBoundedSMul.of_norm_smul_le (FirstSourceGaussianBanach.externalAlgebra 2).norm_smul_le).continuousSMul

local instance balancedTerminalBerezinNorm : Norm (Algebra 2 →L[ℂ] ℂ) :=
  ContinuousLinearMap.hasOpNorm (σ₁₂ := RingHom.id ℂ)

/-- The terminal chart data at a fixed raw stop. The ordinary chart reads
the actual zero-source preparation and the stopped sourced charts read the
actual change on the whole source disc. -/
@[expose] def S8StoppedTerminalChartAt {T : RGTorusShape}
    (G : CoefficientRgSampledPhysicalGrid T) (A : AdaptedInfraredCutoffData)
    (u : (j : ℕ) → KernelState (physicalKernelChart A false) j) (J : ℕ)
    (selected : Fin 2 → Fin G.modes) {E : Finset CoefficientRgEdge}
    (UV : CoefficientRgFiniteSource E → Algebra G.modes)
    (Q : FiniteVolumeJetChart (torusFirstStepModePeriodLattice T))
    (lo κ ρ r M Berr c : ℝ) : Prop :=
  let D := physicalNativeShellChart A
  let Γ := torusFirstStepModePeriodLattice T
  let s := infraredScale D.shell J
  let q := physicalT3NativeMomentum G A
  let Z := criticalComplexCumulativeNormalization (physicalShellRatio (u J).1) (J - 1)
  let L i := linearDispersion A.shell (G.grid i).1 (q i)
  let project := ExteriorAlgebra.map (G.projection D J)
  let prep X := physicalT3NativeRegularPrepared G A u (UV X) J
  let ψ (l : JetLeg) x := finiteVolumeBBFSiteField Γ (G.flavorTwist D)
    (finiteVolumeBBFGridField Γ G.grid) l.1 l.2 x
  PhysicalT3TerminalGeometry G A u selected J lo (2 * lo) ∧
  (∀ i, i ∉ Finset.univ.image selected → nativeAdaptedInfraredCutoff A J (q i) ≠ 0 →
    ‖(localDispersion A.shell (G.grid i).1 (q i) - L i) / Z‖ ≤ (1 / 2) * ‖L i‖) ∧
  WitnessGridChartBalanced Q ∧ project (prep 0) = project (G.read D κ ρ J Q) ∧
  infraredScale D.shell 0 ≤ 1 ∧
  ∀ X, ‖X‖ ≤ r → ∃ (v plane : SourcedJetChart Γ),
    ‖plane‖ ≤ (7 / 3 : ℝ) ^ J * M ∧
    ‖v - plane‖ ≤ (7 / 3 : ℝ) ^ J * (Berr * Real.exp (-c * Real.sqrt ((T.scale : ℝ) * s))) ∧
    stoppedS8ChartSupport Γ (stoppedSourceSites T E) κ ρ s v ∧
    project (prep X - prep 0) =
      project (sourcedJetChartPolynomial Γ (stoppedSourceSites T E) κ ρ s (2 * G.modes) ψ v)

/-- Pass from the shared raw stop to the partition estimate using the balanced
terminal charts. The active enumeration and the prepared rows are derived on
that stop, with the terminal mass thresholds fixed before the torus. -/
theorem physicalT3SourceAt_of_sharedRawStop_and_balancedTerminalCharts
    {d H lo I Cscalar c κ ρ : ℝ} (hd : 0 < d) (hH : 0 < H) (hlo : 0 < lo) (hI : 0 < I)
    (hc : 0 < c) (hScalar : 0 ≤ Cscalar) (hκ : 0 ≤ κ) (hρ : 2 ≤ ρ)
    (M Berr : Finset CoefficientRgEdge → ℝ) (hM : ∀ E, 0 ≤ M E) (hBerr : ∀ E, 0 ≤ Berr E) :
    ∃ Cchart ≥ (0 : ℝ), ∃ ε Dterm Ccmp : Finset CoefficientRgEdge → ℝ,
    (∀ E, 0 < ε E) ∧ (∀ E, 0 ≤ Dterm E) ∧ (∀ E, 0 ≤ Ccmp E) ∧
    ∀ {F : RGAdmissible (ℝ × ℝ)} {β : ℝ} {ξ : ℝ × ℝ}
    (hβ : β ∈ F.betaRange) (hξ : ξ ∈ F.parameterRange) (w : LiquidHoneycombWeights)
    (D : AddCircle (2 * Real.pi) × AddCircle (2 * Real.pi) → ℂ) (Δ : ℂ)
    (B : ∀ E : Finset CoefficientRgEdge, CoefficientRgFiniteSourceFunctional E)
    (R K : Finset CoefficientRgEdge → ℝ) (N : Finset CoefficientRgEdge → ℕ) (Cp C₀ Cbulk : ℝ),
    0 ≤ Cp → (∀ E, 0 ≤ R E) →
    (∀ X : CoefficientRgFiniteSource (∅ : Finset CoefficientRgEdge), (B ∅).limit X = 0) →
    (∀ (E : Finset CoefficientRgEdge), E.Nonempty →
      0 ≤ K E ∧ (E.card : ℝ) * K E * R E ≤ 1 / 2 ∧ (B E).tailConstant ≤ Cscalar ∧
      ∀ (T : RGTorusShape) (hT : T ∈ F.tori), rgTorusShapeNorm T ≤ H →
      max (N ∅) (N E) ≤ T.scale →
      ∀ (y : Fin 3 → ℂ) (hy : y 0 = 1), (∀ i, ‖y i‖ = 1) →
      ∃ (G : CoefficientRgSampledPhysicalGrid T) (frame : LastModeMovingCoordinates T G.twist)
        (O : AdaptedInfraredCutoffData) (cut : TorusFirstStepCutoff) (rUV : ℝ)
        (u : (j : ℕ) → KernelState (physicalKernelChart (movingNativeChart O) false) j)
        (selected : Fin 2 → Fin G.modes) (raw : ℂ)
        (Q : FiniteVolumeJetChart (torusFirstStepModePeriodLattice T)),
      G.twist = y ∧
      let A := movingNativeChart O
      let J := frame.J
      let UV := physicalTorusCompensatedUVPolynomial F β ξ hT G frame O cut rUV G.sites E
      let a j X := grassmannScalarPart G.modes (physicalT3RegularMoment G A u (UV X) j)
      let W X := physicalT3NativeStoppedPolynomial G A u J selected (UV X)
      let b X := grassmannScalarPart 2 (W X)
      let conn X := finiteVolumeConnectedInteraction ((b X)⁻¹ • W X)
      let shell j X := physicalT3NativeSourceScalarIncrement (a j 0) (a j X) (a (j+1) 0) (a (j+1) X)
      let rate j := dyadicSourceTerm (1 / 2) c ((T.scale : ℝ) * A.shell.dStar.val) j
      d ≤ A.shell.dStar.val ∧ ‖A.A.symm.toContinuousLinearMap‖ ≤ I ∧
      ‖KernelChart.z (u J).1‖ ≤ 1 / 4 ∧
      S8StoppedTerminalChartAt G A u J selected UV Q lo κ ρ (R E) (M E) (Berr E) c ∧
      Cchart * ‖Q‖ ≤ ε E ∧
      Dterm E * (T.scale : ℝ) ^ (-(1 / 2) : ℝ) ≤ ε E ∧
      Nonempty (HmsosSampledScalarTaylorRows E (R E) (K E)
        (Real.exp (-c * Real.sqrt ((T.scale : ℝ) * A.shell.dStar.val)))
        (fun X => Complex.log (a 0 X / a 0 0) - (B E).ultraviolet X)) ∧
      (∀ j < J, Nonempty (HmsosSampledScalarTaylorRows E (R E) (K E) (rate j)
        (fun X => shell j X - (B E).scaleTerm j X))) ∧
      PhysicalT3NativePrefactorBound T D Δ (raw * b 0) Cp ∧ ‖conn 0‖ ≤ C₀ ∧
      ∀ X : CoefficientRgFiniteSource E, ‖X‖ ≤ R E →
        ‖X‖ ≤ (B E).smallerRadius ∧ GrassmannEven (UV X) ∧
        (∀ j ≤ J, a j X ≠ 0) ∧ ‖(B E).limit X‖ ≤ Cbulk ∧
        rgBerezin F β hβ ξ hξ T hT w y hy (torusFirstStepProjectSources T E X) =
          raw * berezin 2 (W X)) →
    PhysicalT3SourceAt hβ hξ w D Δ (fun E => (B E).limit) R
      (fun E => Cp * (Real.exp (Cbulk + C₀ + Ccmp E) * ‖(berezin 2).toContinuousLinearMap‖ * Ccmp E)) N H := by
  classical
  let Gcap := (10 * H) / (I⁻¹ * Real.pi)
  have hGcap : 0 ≤ Gcap := by dsimp [Gcap]; positivity
  obtain ⟨b, Cchart, hCchart, hGuards⟩ := s8Stopped_terminalGuards_of_geometry_and_regularChart hH hlo hI
  have hPrepared E := s8Stopped_terminalPreparedRows_of_balancedPrefix b κ ρ (M E) (Berr E) c
    hκ (by linarith) (hM E) (hBerr E) hc.le
  choose C hC hPrepared using hPrepared
  obtain ⟨ε, Dterm, Ccmp, hε, hDterm, hCcmp, hExport⟩ :=
    physicalT3SourceAt_of_sharedRawStop_and_scalarAndPreparedRows b hd hlo hc hGcap hScalar C hC
      (H := H) (I := I)
  refine ⟨Cchart, hCchart, ε, Dterm, Ccmp, hε, hDterm, hCcmp, ?_⟩
  intro F β ξ hβ hξ w D Δ B R K N Cp C₀ Cbulk hCp hR hResp hStop
  apply hExport hβ hξ w D Δ B R K N Cp C₀ Cbulk hCp hR hResp
  intro E hE
  obtain ⟨hK, hDisc, hTail, hMember⟩ := hStop E hE
  refine ⟨hK, hDisc, hTail, ?_⟩
  intro T hT hShape hN y hy hUnit
  obtain ⟨G, frame, O, cut, rUV, u, selected, raw, Q, hTwist, hFloor, hInv, hz,
    hChart, hSmallOrd, hSmall, hUV, hShell, hPref, hConn, hRead⟩ := hMember T hT hShape hN y hy hUnit
  obtain ⟨hGeo, hCurv, hBalanced, hOrd, hs, hPrefix⟩ := hChart
  let UV := physicalTorusCompensatedUVPolynomial F β ξ hT G frame O cut rUV G.sites E
  let A := movingNativeChart O
  obtain ⟨m, act, hm, hAct, hCovSupport, hSupport, hCov, hOrdinary⟩ :=
    hGuards G A u (UV 0) frame.J selected κ ρ hκ hρ Q hGeo hShape hInv hz hCurv hBalanced hOrd
  have hRows := hPrepared E G A u UV frame.J (R E) hs hPrefix
  exact ⟨G, frame, O, cut, rUV, u, selected, raw, m, act, hTwist, hFloor, hm, hInv, hz, hSupport,
    hGeo.2.1, hGeo.2.2.1, hAct, hCovSupport, hCov, hRows, hOrdinary.trans hSmallOrd, hSmall,
    hUV, hShell, hPref, hConn, hRead⟩

end

end TiltedIsing.Impl.RG.Packet3

end
