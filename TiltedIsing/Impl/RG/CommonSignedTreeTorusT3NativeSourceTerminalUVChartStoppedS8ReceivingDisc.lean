-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceTerminalUVChartStoppedS8SampledOrdinary
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceTerminalUVChartStoppedS8PackingVacuum
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceTerminalUVChartStoppedS8ReceivingFrame

public section

namespace TiltedIsing.Impl.RG.Packet3

open Dimers Filter Grassmann Lozenge Transfer Weak51 PhysicalT3Successor
open scoped Classical ENNReal Topology

/-- The ordinary initializer retains absolute vacuum orders on the
packing disc, at its chosen nonzero receiving radius and comparison frame. -/
theorem s8Stopped_sampledInitializer_with_uvVacuumDisc
    {F : Family} {W : CoefficientRgCompactLiquidWeightSet}
    (hL : FreeLiquidLawExistenceInput) (hP : HoneycombTorusParitySignInput)
    (S : S8Selection F W) {lo : ℝ} (hlo : 0 < lo)
    (hCap : S8SelectedStoppedPreflightLegacy S hL hP lo hlo)
    (C : JetFlowConstants) {κ : ℝ} (hκ : 0 ≤ κ)
    (hκS : κ ≤ S.κ.val) (hρS : C.ρ ≤ S.ρ) :
    ∃ K > 0, ∀ (Buv rate : ℝ), ∀ᶠ β : ℝ in atTop,
    ∀ _ : β ∈ (F.D.slice β).betaRange, ∃ N : ℕ,
    ∀ (Nseed : ℕ) (p : S8SelectorPoint S Nseed β) (hw : p.Marked), N ≤ p.T.scale →
    ∀ {Nwin : ℕ}, Nwin ≤ p.T.scale →
    ∀ (E : Finset CoefficientRgEdge), E.Nonempty → ∀ Cpack : ℝ, K ≤ Cpack →
      let d := coefficientRgMovingScale S.Cd S.cd β
      let O := S.P.O p.i p.y
      let V := p.kernel hw
      let A := movingNativeChart O
      let D := physicalNativeShellChart A
      let u := PhysicalT2BulkHistory.state A V
      let input := PhysicalT2BulkHistory.input A V 0
      let s := infraredScale D.shell 0
      let hρ : 0 < C.ρ := zero_lt_one.trans_le C.rho_ge_one
      let proj := ExteriorAlgebra.map (p.G.projection D 0)
      input.FiniteAt S.κ S.ρ s →
      S8NativeWindowsAt p.hβ p.ξ p.i p.y p.sites hw Nwin Buv rate →
      ∃ (r : ℝ) (h₀ : input.FiniteAt κ C.ρ s)
        (U₀ : FiniteVolumeJetChart (torusFirstStepModePeriodLattice p.T)),
        let UV := physicalTorusCompensatedUVPolynomial (F.D.slice β) β p.ξ.val p.hT p.G p.frame
          O (S.P.cut p.i) r p.G.sites E 0
        r ≠ 0 ∧ GrassmannEven UV ∧ (∃ uv, grassmannScalarPart p.G.modes UV = Complex.exp uv) ∧
        WitnessGridChartBalanced U₀ ∧
        proj (physicalT3NativeRegularPrepared p.G A u UV 0) = proj (p.G.read D κ C.ρ 0 U₀) ∧
        ‖U₀ - p.G.periodize D hκ hρ 0 input h₀‖ ≤
          Buv * d * Real.exp (-rate * Real.sqrt ((p.T.scale : ℝ) * s)) ∧
        ∃ Bvac ≥ 0, ∀ X : CoefficientRgFiniteSource E,
          ‖X‖ ≤ 1 / (2 * ((E.card : ℝ) + 1) * Cpack) →
          let vac := physicalTorusUVSiteLogOrder (F.D.slice β) β p.ξ.val p.hT p.G p.frame O
            (S.P.cut p.i) r p.G.sites X 0
          Summable (fun k => ‖vac k‖) ∧ (∑' k, ‖vac k‖) ≤ Bvac := by
  obtain ⟨K, hK, hVacuum⟩ := s8Stopped_uvVacuumDisc_of_preflight_at_packingRadius hCap
  refine ⟨K, hK, ?_⟩
  intro Buv rate
  filter_upwards [S8SelectorPoint.nativeOrdinaryInitializer_at_sampledWeight_of_stoppedPreflight
    hL hP S hlo hCap C hκ hκS hρS Buv rate, hVacuum] with β hOrdinary hVacuum
  intro hb
  obtain ⟨N₀, hOrdinary⟩ := hOrdinary
  obtain ⟨Nv, hVacuum⟩ := hVacuum hb
  refine ⟨max N₀ Nv, ?_⟩
  intro Nseed p hw hN Nwin hNwin E hE Cpack hPack d O V A D u input s hρ proj hFin hWin
  have hWindows := p.nativeUVReceivingWindows_of_selectedWindows hw hNwin hWin
  obtain ⟨r, h₀, U₀, hr, hEven, hVac, hBalanced, hRead, hErr⟩ :=
    hOrdinary Nseed p hw ((le_max_left _ _).trans hN) E hE hFin hWindows
  exact ⟨r, h₀, U₀, hr, hEven, hVac, hBalanced, hRead, hErr,
    hVacuum p ((le_max_right _ _).trans hN) E hE r Cpack hr hPack⟩

end TiltedIsing.Impl.RG.Packet3

end
