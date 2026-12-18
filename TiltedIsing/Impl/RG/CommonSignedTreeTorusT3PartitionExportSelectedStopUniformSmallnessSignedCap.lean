-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3PartitionExportBalancedTerminal
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3PartitionExportSelectedRawSignedCap

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3PartitionExportBalancedTerminalUniformSmallness
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3PartitionExportSelectedStop

public section

namespace TiltedIsing.Impl.RG.Packet3

open Dimers Grassmann Lozenge Transfer Weak51
open scoped FirstSourceGaussianBanach ENNReal

noncomputable section

local instance selectedStopFieldOrderUniformSmallnessWithCaps : LinearOrder FieldOccurrence :=
  inferInstanceAs (LinearOrder (Fin 4 ×ₗ (ℤ ×ₗ ℤ)))

local instance selectedStopBerezinRingUniformSmallnessWithCaps : IsTopologicalRing (Algebra 2) :=
  @NonUnitalSeminormedRing.toIsTopologicalRing (Algebra 2) inferInstance

local instance selectedStopBerezinSMulUniformSmallnessWithCaps : ContinuousSMul ℂ (Algebra 2) :=
  (IsBoundedSMul.of_norm_smul_le (FirstSourceGaussianBanach.externalAlgebra 2).norm_smul_le).continuousSMul

local instance selectedStopBerezinNormUniformSmallnessWithCaps : Norm (Algebra 2 →L[ℂ] ℂ) :=
  ContinuousLinearMap.hasOpNorm (σ₁₂ := RingHom.id ℂ)

/-- Assemble the finite-source estimate on the selected member. The raw
Berezin identity, prefactor bound and prepared terminal rows follow from
the same frame's geometry, vacuum orders and chart readouts. -/
theorem physicalT3SourceAt_of_signedScaleCap_and_selectedStop_uniformSmallness
    {F : Family} {W : CoefficientRgCompactLiquidWeightSet} (S : S8Selection F W)
    {d lo I Cscalar c κ ρ Cdet η : ℝ} (hd : 0 < d) (hlo : 0 < lo) (hI : 0 < I)
    (hc : 0 < c) (hScalar : 0 ≤ Cscalar) (hκ : 0 ≤ κ) (hρ : 2 ≤ ρ) (hCdet : 0 < Cdet)
    (M Berr : Finset CoefficientRgEdge → ℝ) (hM : ∀ E, 0 ≤ M E) (hBerr : ∀ E, 0 ≤ Berr E) :
    let cap := (physicalT3_rgBerezin_source_eq_signedNativeStop_on_member_of_quarticBound
      S.support.val S.support.property).choose
    ∃ e₀ Cchart : ℝ, 0 < e₀ ∧ 0 ≤ Cchart ∧
    ∃ ε > (0 : ℝ), ∃ Dterm Ccmp : Finset CoefficientRgEdge → ℝ,
      (∀ E, 0 ≤ Dterm E) ∧ (∀ E, 0 ≤ Ccmp E) ∧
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
      Cchart * ‖Q‖ ≤ ε ∧ Dterm E * (T.scale : ℝ) ^ (-(1 / 2) : ℝ) ≤ ε ∧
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
  obtain ⟨e₀, he₀, hRaw⟩ := s8Stopped_rawAndPrefactor_of_signedScaleCap_and_vacuumOrders S
  obtain ⟨Cchart, hCchart, ε, hε, Dterm, Ccmp, hDterm, hCcmp, hExport⟩ :=
    physicalT3SourceAt_of_sharedRawStop_and_balancedTerminalCharts_uniformSmallness hd S.H.property hlo hI hc
      hScalar hκ hρ M Berr hM hBerr
  refine ⟨e₀, Cchart, he₀, hCchart, ε, hε, Dterm, Ccmp, hDterm, hCcmp, ?_⟩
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
