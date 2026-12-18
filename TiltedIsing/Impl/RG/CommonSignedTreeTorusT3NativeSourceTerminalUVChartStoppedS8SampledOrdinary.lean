-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceTerminalUVChartS8StoppedOrdinary
public import TiltedIsing.Impl.RG.JetKernelCalculusConstantChoice
import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceTerminalUVChartStoppedOrdinaryWeights
import TiltedIsing.Impl.Transfer.HmsosSampledExteriorComparisonNorm
import Mathlib.Tactic.Positivity

public section

namespace TiltedIsing.Impl.RG.Packet3

open Dimers Filter Grassmann Lozenge Transfer Weak51 PhysicalT3Successor
open scoped Classical ENNReal Topology

local notation "𝓕" => SProd.sprod (atTop : Filter ℕ) (atTop : Filter (Finset HexVertex))

/-- Lower the stopped ordinary UV chart to the regular comparison rate and
sampled calculus degree, keeping the same physical UV polynomial and error. -/
theorem S8SelectorPoint.nativeOrdinaryInitializer_at_sampledWeight_of_stoppedPreflight
    {F : Family} {W : CoefficientRgCompactLiquidWeightSet}
    (hL : FreeLiquidLawExistenceInput) (hP : HoneycombTorusParitySignInput)
    (S : S8Selection F W) {lo : ℝ} (hlo : 0 < lo)
    (hCap : S8SelectedStoppedPreflightLegacy S hL hP lo hlo)
    (C : JetFlowConstants) {κ : ℝ} (hκ : 0 ≤ κ)
    (hκS : κ ≤ S.κ.val) (hρS : C.ρ ≤ S.ρ) :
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
      let hρ : 0 < C.ρ := zero_lt_one.trans_le C.rho_ge_one
      let hρS' : 0 < S.ρ := hρ.trans_le hρS
      let proj := ExteriorAlgebra.map (p.G.projection D 0)
      input.FiniteAt S.κ S.ρ s →
      PhysicalT3NativeUVReceivingWindows 𝓕 (F.D.slice β) β p.ξ.val p.hT p.G p.frame
        O (S.P.cut p.i) V (sourceFastSetup (S.P.fast p.i) p.y) S.κ.property.le hρS' Buv rate d →
      ∃ (r : ℝ) (h₀ : input.FiniteAt κ C.ρ s)
        (U₀ : FiniteVolumeJetChart (torusFirstStepModePeriodLattice p.T)),
        let UV := physicalTorusCompensatedUVPolynomial (F.D.slice β) β p.ξ.val p.hT p.G p.frame
          O (S.P.cut p.i) r p.G.sites E 0
        r ≠ 0 ∧ GrassmannEven UV ∧ (∃ uv, grassmannScalarPart p.G.modes UV = Complex.exp uv) ∧
        WitnessGridChartBalanced U₀ ∧
        proj (physicalT3NativeRegularPrepared p.G A u UV 0) = proj (p.G.read D κ C.ρ 0 U₀) ∧
        ‖U₀ - p.G.periodize D hκ hρ 0 input h₀‖ ≤
          Buv * d * Real.exp (-rate * Real.sqrt ((p.T.scale : ℝ) * s)) := by
  intro Buv rate
  filter_upwards [S8SelectorPoint.nativeOrdinaryInitializer_of_stoppedPreflight hL hP S hlo hCap Buv rate]
    with β hβ
  obtain ⟨N, hN⟩ := hβ
  refine ⟨N, ?_⟩
  intro Nseed p hw hSize E hE d O V A D u input s hρ hρS' proj hFin hWindows
  obtain ⟨r, hWide, U, hr, hEven, hVac, hBal, hRead, hErr⟩ :=
    hN Nseed p hw hSize E hE hFin hWindows
  have hs : 0 ≤ s := div_nonneg D.shell.dStar.property.le (by positivity)
  have hSmall : input.FiniteAt κ C.ρ s :=
    ((input.normAt_le_of_spatialWeight_le hs hκS).trans
      (input.normAt_le_of_degreeWeight_le hs hρ.le hρS)).trans_lt hFin
  obtain ⟨Q, hQbal, hQread, hQerr⟩ :=
    stoppedOrdinary_read_and_error_of_lowerWeights p.G D 0 hκ hκS hρ hρS input hSmall hWide U hBal
  refine ⟨r, hSmall, Q, hr, hEven, hVac, hQbal, ?_, hQerr.trans hErr⟩
  rw [hQread]
  exact hRead

end TiltedIsing.Impl.RG.Packet3
