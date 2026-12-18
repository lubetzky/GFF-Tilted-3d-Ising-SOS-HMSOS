-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3PartitionExportBalancedTerminal
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3PartitionExportSelectedRaw

public section

namespace TiltedIsing.Impl.RG.Packet3

open Dimers Grassmann Lozenge Transfer Weak51
open scoped FirstSourceGaussianBanach ENNReal

noncomputable section

local instance selectedStopFieldOrder : LinearOrder FieldOccurrence :=
  inferInstanceAs (LinearOrder (Fin 4 ×ₗ (ℤ ×ₗ ℤ)))

local instance selectedStopBerezinRing : IsTopologicalRing (Algebra 2) :=
  @NonUnitalSeminormedRing.toIsTopologicalRing (Algebra 2) inferInstance

local instance selectedStopBerezinSMul : ContinuousSMul ℂ (Algebra 2) :=
  (IsBoundedSMul.of_norm_smul_le (FirstSourceGaussianBanach.externalAlgebra 2).norm_smul_le).continuousSMul

local instance selectedStopBerezinNorm : Norm (Algebra 2 →L[ℂ] ℂ) :=
  ContinuousLinearMap.hasOpNorm (σ₁₂ := RingHom.id ℂ)

/-- The scalar vacuum inputs for the amplitude-independent factor of the shared raw stop. -/
@[expose] def S8StoppedRawVacuumAt
    {F : RGAdmissible (ℝ × ℝ)} {β : ℝ} {ξ : ℝ × ℝ} {T : RGTorusShape}
    (hT : T ∈ F.tori) (G : CoefficientRgSampledPhysicalGrid T)
    (frame : LastModeMovingCoordinates T G.twist) (O : AdaptedInfraredCutoffData)
    (cut : TorusFirstStepCutoff) (rUV : ℝ)
    (u : (j : ℕ) → KernelState (physicalKernelChart (movingNativeChart O) false) j)
    (selected : Fin 2 → Fin G.modes) (E : Finset CoefficientRgEdge)
    (D : FourierTorus → ℂ) (Δ : ℂ) (Cdet η : ℝ) : Prop :=
  let A := movingNativeChart O
  let J := frame.J
  let mode w := rgFourierProjection (A.shell.p w + physicalT3NativeMomentum G A (selected w))
  let det := deletedDeterminant (rgKasteleynModeBasis T.basis) (rgKasteleynModeShift T G.twist)
    D (mode 0) (mode 1)
  let UV := physicalTorusCompensatedUVPolynomial F β ξ hT G frame O cut rUV G.sites E 0
  let z j := KernelChart.z (u j).1
  let Z := criticalComplexCumulativeNormalization z
  let kinetic := (∑ j ∈ Finset.range J, ∑ i, physicalT3NativeGridKineticLog G A z Z j i) -
    physicalT3NativeSelectedKineticResidual G A z Z J selected
  let uv k := physicalTorusUVSiteLogOrder F β ξ hT G frame O cut rUV G.sites
    (0 : CoefficientRgFiniteSource E) 0 k
  let reg j k := physicalT3NativeRegularVacuumOrder G A u UV j k
  let term k := physicalT3NativeTerminalVacuumOrder G A u J selected UV k
  let rem := (∑ i, Complex.log (physicalTorusUVJetFactor G frame O 0 i)) +
    ((∑' k, uv k) + (∑ j ∈ Finset.range J, ∑' k, reg j k) + ∑' k, term k) +
    kinetic - (rgTorusVolume T : ℂ) * Δ
  let size := (T.scale : ℝ)^2 * Real.exp (rgTorusVolume T * dispersionPressure D)
  (∀ i, physicalTorusUVJetFactor G frame O 0 i ≠ 0) ∧
  Summable (fun k => ‖uv k‖) ∧ (∀ j < J, Summable (fun k => ‖reg j k‖)) ∧
  Summable (fun k => ‖term k‖) ∧ ‖rem‖ ≤ η ∧
  Cdet⁻¹ * size ≤ ‖det‖ ∧ ‖det‖ ≤ Cdet * size

/-- Assemble the finite-source estimate on the selected member. The raw
Berezin identity, prefactor bound and prepared terminal rows follow from
the same frame's geometry, vacuum orders and chart readouts. -/
theorem physicalT3SourceAt_of_selectedStop_and_vacuumOrders
    {F : Family} {W : CoefficientRgCompactLiquidWeightSet} (S : S8Selection F W)
    {d lo I Cscalar c κ ρ Cdet η : ℝ} (hd : 0 < d) (hlo : 0 < lo) (hI : 0 < I)
    (hc : 0 < c) (hScalar : 0 ≤ Cscalar) (hκ : 0 ≤ κ) (hρ : 2 ≤ ρ) (hCdet : 0 < Cdet)
    (M Berr : Finset CoefficientRgEdge → ℝ) (hM : ∀ E, 0 ≤ M E) (hBerr : ∀ E, 0 ≤ Berr E) :
    ∃ cap e₀ Cchart : ℝ, 0 < cap ∧ 0 < e₀ ∧ 0 ≤ Cchart ∧
    ∃ ε Dterm Ccmp : Finset CoefficientRgEdge → ℝ,
      (∀ E, 0 < ε E) ∧ (∀ E, 0 ≤ Dterm E) ∧ (∀ E, 0 ≤ Ccmp E) ∧
    (S.s.val ≤ cap → ∀ {β : ℝ} (hβ : β ∈ (F.D.slice β).betaRange) (ξ : F.K)
      (i : W.weights) (z : DressedSourceParameter S.s.val S.b)
      (_htuned : ‖z.val‖ ≤ S.Y * coefficientRgMovingScale S.Cd S.cd β)
      (sites : ℕ ≃ HexCoord),
    let hξ := coefficientRgSlopeMemSlice F.range ξ.property β
    let cert := Classical.choice (propFermionInputCoefficientSplitting (F.D.slice β) β hβ ξ.val hξ)
    ∀ (hm : firstBulkSourceMarkedNorm (movingFirstStepBulkKernel cert (S.P.K i)
      S.P.packingSize (S.P.packing i) sites z) S.A S.markDegree 0 ≤
        ENNReal.ofReal (coefficientRgMovingScale S.Cd S.cd β))
      (critical : SourceCriticalCoordinates),
    let tr : Packet8NativeTrajectoryAt hβ ξ.property i.val (coefficientRgMovingScale S.Cd S.cd β) :=
      ⟨W, S.support.val, S.s, S.b, S.P, i, rfl, sites, S.A, S.ε, z, hm, critical⟩
    let O := S.P.O i z
    let A := movingNativeChart O
    let u := PhysicalT2BulkHistory.state A tr.compensated
    let D := rgDressedFourierDispersion (sourceFastSetup (S.P.fast i) z)
    let Cp := Cdet * Real.exp η
    (∀ k, D k = 0 ↔ k = rgFourierProjection (A.shell.p 0) ∨ k = rgFourierProjection (A.shell.p 1)) →
    PhysicalT3ReferenceHistory A tr.compensated u →
    ∀ e : ℝ, 0 ≤ e → e ≤ e₀ → (∀ j, ‖((u j).1 (Fin.last j)).1.2.2‖ ≤ e) →
    d ≤ A.shell.dStar.val → ‖A.A.symm.toContinuousLinearMap‖ ≤ I →
    ∀ (Δ : ℂ) (B : ∀ E : Finset CoefficientRgEdge, CoefficientRgFiniteSourceFunctional E)
      (R K : Finset CoefficientRgEdge → ℝ) (N : Finset CoefficientRgEdge → ℕ) (C₀ : ℝ),
    (∀ E, 0 ≤ R E) →
    (∀ (E : Finset CoefficientRgEdge), E.Nonempty →
      0 ≤ K E ∧ (E.card : ℝ) * K E * R E ≤ 1 / 2 ∧ (B E).tailConstant ≤ Cscalar ∧
      ∀ (T : RGTorusShape) (hT : T ∈ (F.D.slice β).tori), rgTorusShapeNorm T ≤ S.H.val →
      max (N ∅) (N E) ≤ T.scale →
      ∀ (y : Fin 3 → ℂ) (_hy : y 0 = 1), (∀ j, ‖y j‖ = 1) →
      ∃ (G : CoefficientRgSampledPhysicalGrid T) (frame : LastModeMovingCoordinates T G.twist)
        (hf : frame.family = S.P.fast i) (selected : Fin 2 → Fin G.modes) (rUV : ℝ)
        (Q : FiniteVolumeJetChart (torusFirstStepModePeriodLattice T)),
      G.twist = y ∧ (hf ▸ frame.member : DressedSourceParameter (S.P.fast i).s₀.val (S.P.fast i).bStar) = z ∧ rUV ≠ 0 ∧
      let J := frame.J
      let UV := physicalTorusCompensatedUVPolynomial (F.D.slice β) β ξ.val hT G frame O
        (S.P.cut i) rUV G.sites E
      let a (j : ℕ) (X : CoefficientRgFiniteSource E) : ℂ := grassmannScalarPart G.modes (physicalT3RegularMoment G A u (UV X) j)
      let stopped (X : CoefficientRgFiniteSource E) : Algebra 2 := physicalT3NativeStoppedPolynomial G A u J selected (UV X)
      let conn (X : CoefficientRgFiniteSource E) : Algebra 2 := finiteVolumeConnectedInteraction ((grassmannScalarPart 2 (stopped X))⁻¹ • stopped X)
      let shell (j : ℕ) (X : CoefficientRgFiniteSource E) : ℂ := physicalT3NativeSourceScalarIncrement (a j 0) (a j X) (a (j+1) 0) (a (j+1) X)
      ‖KernelChart.z (u J).1‖ ≤ 1 / 4 ∧
      S8StoppedTerminalChartAt G A u J selected UV Q lo κ ρ (R E) (M E) (Berr E) c ∧
      S8StoppedRawVacuumAt (β := β) (ξ := ξ.val) hT G frame O (S.P.cut i) rUV u selected E D Δ Cdet η ∧
      Cchart * ‖Q‖ ≤ ε E ∧ Dterm E * (T.scale : ℝ) ^ (-(1 / 2) : ℝ) ≤ ε E ∧
      Nonempty (HmsosSampledScalarTaylorRows E (R E) (K E)
        (Real.exp (-c * Real.sqrt ((T.scale : ℝ) * A.shell.dStar.val)))
        (fun X => Complex.log (a 0 X / a 0 0) - (B E).ultraviolet X)) ∧
      (∀ j < J, Nonempty (HmsosSampledScalarTaylorRows E (R E) (K E)
        (dyadicSourceTerm (1 / 2) c ((T.scale : ℝ) * A.shell.dStar.val) j)
        (fun X => shell j X - (B E).scaleTerm j X))) ∧
      ‖conn 0‖ ≤ C₀ ∧ ∀ X : CoefficientRgFiniteSource E, ‖X‖ ≤ R E →
        ‖X‖ ≤ (B E).smallerRadius ∧ GrassmannEven (UV X) ∧
        (∀ j ≤ J, a j X ≠ 0) ∧ ‖(B E).ultraviolet X‖ ≤ 2) →
    PhysicalT3SourceAt hβ hξ i.val D Δ (fun E => (B E).limit) R
      (fun E => Cp * (Real.exp ((2 + Cscalar) + C₀ + Ccmp E) * ‖(berezin 2).toContinuousLinearMap‖ * Ccmp E))
      N S.H.val) := by
  classical
  obtain ⟨cap, e₀, hCap, he₀, hRaw⟩ := s8Stopped_rawAndPrefactor_of_quarticBound_and_vacuumOrders S
  obtain ⟨Cchart, hCchart, ε, Dterm, Ccmp, hε, hDterm, hCcmp, hExport⟩ :=
    physicalT3SourceAt_of_sharedRawStop_and_balancedTerminalCharts hd S.H.property hlo hI hc
      hScalar hκ hρ M Berr hM hBerr
  refine ⟨cap, e₀, Cchart, hCap, he₀, hCchart, ε, Dterm, Ccmp, hε, hDterm, hCcmp, ?_⟩
  intro hs β hβ ξ i z htuned sites hξ cert hm critical tr O A u D Cp hZero hHist
    e he heSmall hQuartic hFloor hInv Δ B R K N C₀ hR hStop
  have hEmpty (X : CoefficientRgFiniteSource (∅ : Finset CoefficientRgEdge)) : (B ∅).limit X = 0 := by
    have hX : X = 0 := funext fun edge => absurd edge.property (Finset.notMem_empty _)
    rw [hX, (B ∅).vanishes_at_zero]
  apply hExport hβ hξ i.val D Δ B R K N Cp C₀ (2 + Cscalar) (by dsimp only [Cp]; positivity)
    hR hEmpty
  intro E hE
  obtain ⟨hK, hPack, hTail, hFrame⟩ := hStop E hE
  refine ⟨hK, hPack, hTail, ?_⟩
  intro T hT hShape hSize y hy hUnit
  obtain ⟨G, frame, hf, selected, rUV, Q, hTwist, hMember, hrUV, hz, hChart, hVac,
    hSmall, hLarge, hUV, hReg, hConn, hDisc⟩ := hFrame T hT hShape hSize y hy hUnit
  subst y
  let Γ := torusFirstStepModePeriodLattice T
  let p : S8SelectorPoint S (max (N ∅) (N E)) β :=
    ⟨hβ, ξ, i, z, htuned, sites, T, hT, hSize, hShape, G, ⟨hy, hUnit 1, hUnit 2⟩,
      frame, hf, hMember, Fintype.card (JetLeg × ((ℤ × ℤ) ⧸ Γ)), (Fintype.equivFin _).symm⟩
  obtain ⟨hJet, hUvSum, hRegSum, hTermSum, hRem, hLow, hHigh⟩ := hVac
  obtain ⟨raw, _, hPref, hBerezin⟩ := hRaw hs p hm critical rUV hrUV selected lo (2 * lo)
    E Δ Cdet η e hCdet he heSmall hZero hHist hQuartic hChart.1
    hJet hUvSum hRegSum hTermSum hRem hLow hHigh
  refine ⟨G, frame, O, S.P.cut i, rUV, u, selected, raw, Q, rfl, hFloor, hInv,
    hz, hChart, hSmall, hLarge, hUV, hReg, hPref, hConn, ?_⟩
  intro X hX
  obtain ⟨hRadius, hEven, hAug, hUVBudget⟩ := hDisc X hX
  have hTail₀ : ‖(B E).limit X - (B E).ultraviolet X‖ ≤ (B E).tailConstant := by
    simpa only [coefficientRgSourceTruncation, Finset.range_zero, Finset.sum_empty, add_zero,
      Nat.cast_zero, mul_zero, zero_div, Real.rpow_zero, mul_one] using (B E).infrared_tail X hRadius 0
  have hBulk : ‖(B E).limit X‖ ≤ 2 + Cscalar := by
    have hNorm := norm_add_le ((B E).limit X - (B E).ultraviolet X) ((B E).ultraviolet X)
    rw [sub_add_cancel] at hNorm
    linarith only [hNorm, hTail₀, hUVBudget, hTail]
  exact ⟨hRadius, hEven, hAug, hBulk, hBerezin X⟩

end

end TiltedIsing.Impl.RG.Packet3

end
