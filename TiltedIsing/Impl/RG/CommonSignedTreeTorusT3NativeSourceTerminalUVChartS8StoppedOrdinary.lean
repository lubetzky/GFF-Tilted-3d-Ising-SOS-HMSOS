-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorUVSectionShortFibrePriceSelection
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceTerminalUVChartS8Trajectory
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceTerminalUVChartS8Vacuum
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorUVSectionS8Receiving

import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceTerminalUVChartStoppedOrdinaryVacuum
import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceTerminalUVChartStoppedEmptyVacuum
import TiltedIsing.Impl.RG.CommonSignedTreeTorusUVSelectedScalar
import Mathlib.Tactic.Positivity

public section

namespace TiltedIsing.Impl.RG.Packet3

open Dimers Filter Grassmann Lozenge Transfer Weak51 PhysicalT3Successor
open scoped Classical ENNReal Topology

local notation "𝓕" => SProd.sprod (atTop : Filter ℕ) (atTop : Filter (Finset HexVertex))

private theorem preparedSeed_of_stoppedPreflight
    {F : Family} {W : CoefficientRgCompactLiquidWeightSet}
    (hL : FreeLiquidLawExistenceInput) (hP : HoneycombTorusParitySignInput)
    (S : S8Selection F W) {lo : ℝ} (hlo : 0 < lo)
    (hCap : S8SelectedStoppedPreflightLegacy S hL hP lo hlo) :
    ∀ (Buv rate : ℝ), ∀ᶠ β : ℝ in atTop, ∃ N : ℕ,
    ∀ (Nseed : ℕ) (p : S8SelectorPoint S Nseed β) (hw : p.Marked),
      N ≤ p.T.scale →
      let d := coefficientRgMovingScale S.Cd S.cd β
      let O := S.P.O p.i p.y
      let V := p.kernel hw
      let A := movingNativeChart O
      let hκ := S.κ.property.le
      let hρ : 0 < S.ρ := lt_of_lt_of_le (by norm_num) S.rho
      (PhysicalT2BulkHistory.input A V 0).FiniteAt S.κ S.ρ
        (infraredScale (physicalNativeShellChart A).shell 0) →
      PhysicalT3NativeUVReceivingWindows 𝓕 (F.D.slice β) β p.ξ.val p.hT p.G p.frame
        O (S.P.cut p.i) V (sourceFastSetup (S.P.fast p.i) p.y) hκ hρ Buv rate d →
      PhysicalT3NativePreparedUVSeed (F.D.slice β) β p.ξ.val p.hT p.G p.frame
        O (S.P.cut p.i) V (PhysicalT2BulkHistory.state A V) hκ hρ Buv rate d := by
  let spec := physicalT3_nativePreparedUVSeed_on_member_of_coordinateWindows 𝓕 F.D hL hP W
    S.support.property S.H.property hlo
  intro Buv rate
  have hρ : 0 < S.ρ := lt_of_lt_of_le (by norm_num) S.rho
  have hReceive := (Classical.choose_spec spec).2 S.P hCap.uvReceive S.κ.property.le hρ Buv rate
  filter_upwards [hReceive] with β hReceive
  by_cases hb : β ∈ (F.D.slice β).betaRange
  · have hd : 0 < coefficientRgMovingScale S.Cd S.cd β :=
      mul_pos S.Cd.property (Real.exp_pos _)
    obtain ⟨N, hAt⟩ := hReceive hb _ hd
    refine ⟨N, ?_⟩
    intro Nseed p hw hN d O V A hk hr hFin hWindows
    have hξ := coefficientRgSlopeMemSlice F.range p.ξ.property β
    let Q := Classical.choice (propFermionInputCoefficientSplitting (F.D.slice β) β hb p.ξ.val hξ)
    obtain ⟨r, plane, row, window, hrUV, hPlane, hLimit, hBal, hRead, hMass⟩ := hWindows hFin
    exact hAt p.ξ.val hξ Q p.i p.y p.hT hN p.shape p.G p.unit p.frame p.hf p.member_eq
      r hrUV V (PhysicalT2BulkHistory.state A V) hFin plane row window hPlane hLimit hBal hRead hMass
  · exact ⟨0, fun _ p => (hb p.hβ).elim⟩

private theorem emptyVacuumOrders_of_stoppedPreflight
    {F : Family} {W : CoefficientRgCompactLiquidWeightSet}
    (hL : FreeLiquidLawExistenceInput) (hP : HoneycombTorusParitySignInput)
    (S : S8Selection F W) {lo : ℝ} {hlo : 0 < lo}
    (hCap : S8SelectedStoppedPreflightLegacy S hL hP lo hlo) :
    ∀ᶠ β : ℝ in atTop, ∃ N : ℕ,
    ∀ (Nseed : ℕ) (p : S8SelectorPoint S Nseed β), N ≤ p.T.scale →
    ∀ (E : Finset CoefficientRgEdge), E.Nonempty →
    ∀ r : ℝ, r ≠ 0 →
      Summable (fun k => ‖physicalTorusUVSiteLogOrder (F.D.slice β) β p.ξ.val p.hT p.G
        p.frame (S.P.O p.i p.y) (S.P.cut p.i) r p.G.sites
        (0 : CoefficientRgFiniteSource (∅ : Finset CoefficientRgEdge)) 0 k‖) := by
  let p := freeDimerPressure_uniform_lowerBound W
  let spec := physicalTorusNativeRepeatedVacuum_of_commonChart F.D hL hP W S.support.val
    (Classical.choose p) S.support.property (Classical.choose_spec p).1 (Classical.choose_spec p).2
  obtain ⟨R, q, B, Ksrc, hR, _, _, _, hOrders⟩ :=
    (Classical.choose_spec spec).2 S.P.C S.s hCap.uvVacuum
  filter_upwards [hOrders] with β hOrders
  by_cases hb : β ∈ (F.D.slice β).betaRange
  · obtain ⟨N, hAt⟩ := hOrders hb
    refine ⟨N, ?_⟩
    intro Nseed u hN E hE r hr
    have hξ := coefficientRgSlopeMemSlice F.range u.ξ.property β
    let Q := Classical.choice (propFermionInputCoefficientSplitting (F.D.slice β) β hb u.ξ.val hξ)
    obtain ⟨e, he⟩ := hE
    rcases u with ⟨hβ, ξ, i, y, hy, sites, T, hT, hSize, hShape, G, hTwist, frame, hf, hm, m, ix⟩
    dsimp only at hξ hN Q ⊢
    cases frame with
    | mk family member discarded order J t scale hscale =>
      change family = S.P.fast i at hf
      subst family
      change member = y at hm
      subst member
      let frame : LastModeMovingCoordinates T G.twist :=
        ⟨S.P.fast i, y, discarded, order, J, t, scale, hscale⟩
      let O := S.P.O i y
      have hSupp := S.P.support_eq i
      have hScale : firstStepFamilyMovingSupportConstant frame.family.source * S.s.val ≤ S.P.d :=
        ((congrArg (· * S.s.val) hSupp).trans S.P.d_eq.symm).le
      have hμ := kasteleynMovingFastFamilyOf_mu i.val (S.P.Wt i) S.s S.b
        S.P.hb (S.P.hs i) (S.P.hbScale i) y
      have hSmall : 2 * S.P.C.scale < firstIntegrationBoundaryScale i.val :=
        S.P.scale_eq.symm ▸ S.P.small i
      have h := hAt i.val i.property ξ.val hξ Q T hT hN G hTwist.1 hTwist.2.1 hTwist.2.2 frame O
        (S.P.K i) (S.P.weight_eq i) rfl hSupp.le rfl (S.P.chart i y) (S.P.covariance_eq i y)
        hμ hSmall (S.P.external_eq i y) (S.P.cut i) S.P.d S.P.d_pos (S.P.angle i)
        (S.P.cut_eq i) hScale (S.P.inside i) (S.P.sep i) r hr (0 : JetFlowLocalVector) E ⟨e, he⟩
      have hZero := h.1 (0 : CoefficientRgFiniteSource E) (by rw [norm_zero]; positivity) 0
      exact (physicalT3_nativeUV_emptyDiscMass_of_zeroAmplitude (F.D.slice β) β ξ.val hT G
        frame O (S.P.cut i) r E _ hZero 0).1
  · exact ⟨0, fun _ u => (hb u.hβ).elim⟩

/-- Use the exact receiving and vacuum caps retained by the stopped S-8
selector to initialize the ordinary chart at its selected point. -/
theorem S8SelectorPoint.nativeOrdinaryInitializer_of_stoppedPreflight
    {F : Family} {W : CoefficientRgCompactLiquidWeightSet}
    (hL : FreeLiquidLawExistenceInput) (hP : HoneycombTorusParitySignInput)
    (S : S8Selection F W) {lo : ℝ} (hlo : 0 < lo)
    (hCap : S8SelectedStoppedPreflightLegacy S hL hP lo hlo) :
    ∀ (Buv rate : ℝ), ∀ᶠ β : ℝ in atTop, ∃ N : ℕ,
    ∀ (Nseed : ℕ) (p : S8SelectorPoint S Nseed β) (hw : p.Marked), N ≤ p.T.scale →
    ∀ (E : Finset CoefficientRgEdge), E.Nonempty →
      let d := coefficientRgMovingScale S.Cd S.cd β
      let O := S.P.O p.i p.y
      let V := p.kernel hw
      let A := movingNativeChart O
      let D := physicalNativeShellChart A
      let u := PhysicalT2BulkHistory.state A V
      let input := PhysicalT2BulkHistory.input A V 0
      let s := infraredScale D.shell 0
      let hκ := S.κ.property.le
      let hρ : 0 < S.ρ := lt_of_lt_of_le (by norm_num) S.rho
      let proj := ExteriorAlgebra.map (p.G.projection D 0)
      input.FiniteAt S.κ S.ρ s →
      PhysicalT3NativeUVReceivingWindows 𝓕 (F.D.slice β) β p.ξ.val p.hT p.G p.frame
        O (S.P.cut p.i) V (sourceFastSetup (S.P.fast p.i) p.y) hκ hρ Buv rate d →
      ∃ (r : ℝ) (h₀ : input.FiniteAt S.κ S.ρ s)
        (U₀ : FiniteVolumeJetChart (torusFirstStepModePeriodLattice p.T)),
        let UV := physicalTorusCompensatedUVPolynomial (F.D.slice β) β p.ξ.val p.hT p.G p.frame
          O (S.P.cut p.i) r p.G.sites E 0
        r ≠ 0 ∧ GrassmannEven UV ∧ (∃ uv, grassmannScalarPart p.G.modes UV = Complex.exp uv) ∧
        WitnessGridChartBalanced U₀ ∧
        proj (physicalT3NativeRegularPrepared p.G A u UV 0) = proj (p.G.read D S.κ S.ρ 0 U₀) ∧
        ‖U₀ - p.G.periodize D hκ hρ 0 input h₀‖ ≤
          Buv * d * Real.exp (-rate * Real.sqrt ((p.T.scale : ℝ) * s)) := by
  intro Buv rate
  filter_upwards [preparedSeed_of_stoppedPreflight hL hP S hlo hCap Buv rate,
    emptyVacuumOrders_of_stoppedPreflight hL hP S hCap] with β hSeed hVac
  obtain ⟨Ns, hs⟩ := hSeed
  obtain ⟨Nv, hv⟩ := hVac
  refine ⟨max Ns Nv, ?_⟩
  intro Nseed p hw hN E hE d O V A D u input s hk hr proj hFin hWindows
  have hPrepared := hs Nseed p hw ((le_max_left ..).trans hN) hFin hWindows
  exact physicalT3_nativeOrdinaryInitializer_of_seed_and_vacuumOrders (F.D.slice β) β p.ξ.val
    p.hT p.G p.frame O (S.P.cut p.i) V u hk hr Buv rate d hPrepared p.uvJetFactor_zero_ne
    (hv Nseed p ((le_max_right ..).trans hN) E hE) E

end TiltedIsing.Impl.RG.Packet3
