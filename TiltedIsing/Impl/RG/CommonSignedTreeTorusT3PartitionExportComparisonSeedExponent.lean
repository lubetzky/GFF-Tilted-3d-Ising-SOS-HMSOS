-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3PartitionExportSelectorPoint
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceTerminalUVChartStoppedS8ReceivingDisc
import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceUVRadiusTransport

public section

namespace TiltedIsing.Impl.RG.Packet3

open Dimers Filter Grassmann Lozenge Transfer Weak51
open scoped FirstSourceGaussianBanach

/-- Start the ordinary initializer on the comparison's own grid and frame.
Retain the deleted determinant and transport the ordinary stop to the
initializer's UV radius. Keep the base UV scalar exponent for the ordinary prefix. -/
theorem s8Stopped_sampledInitializer_on_comparisonFrame_withVacuumExponent
    {F : Family} {W : CoefficientRgCompactLiquidWeightSet} (S : S8Selection F W)
    (hL : FreeLiquidLawExistenceInput) (hP : HoneycombTorusParitySignInput)
    {lo : ℝ} (hlo : 0 < lo)
    (hPreflight : S8SelectedStoppedPreflightLegacy S hL hP lo hlo)
    (C : JetFlowConstants) {κ : ℝ} (hκ : 0 ≤ κ) (hκS : κ ≤ S.κ.val) (hρS : C.ρ ≤ S.ρ) :
    ∃ K > 0, ∀ (Buv rate : ℝ), ∀ᶠ β : ℝ in atTop,
    ∀ hβ : β ∈ (F.D.slice β).betaRange, ∃ Nseed : ℕ,
    ∀ (ξ : F.K) (i : W.weights) (y : DressedSourceParameter S.s.val S.b)
      (_htuned : ‖y.val‖ ≤ S.Y * coefficientRgMovingScale S.Cd S.cd β)
      (sites : ℕ ≃ HexCoord) (hw : S8MarkedAt hβ ξ i y sites)
      {I c₁ cΓ Cdet A₀ U g Cr Cu Cq K₀ L : ℝ} {N₀ Nwin : ℕ},
    S8NativeComparisonAt S hβ ξ i y sites hw lo I c₁ cΓ Cdet A₀ U g Cr Cu Cq K₀ L N₀ →
    S8NativeWindowsAt hβ ξ i y sites hw Nwin Buv rate →
    let O := S.P.O i y
    let A := movingNativeChart O
    let D := physicalNativeShellChart A
    let V := s8NativeKernel hβ ξ i y sites hw
    let u := PhysicalT2BulkHistory.state A V
    let input := PhysicalT2BulkHistory.input A V 0
    let s := infraredScale D.shell 0
    let disp := rgDressedFourierDispersion (sourceFastSetup (S.P.fast i) y)
    input.FiniteAt S.κ S.ρ s →
    ∀ {T : RGTorusShape} (hT : T ∈ (F.D.slice β).tori) (_hShape : rgTorusShapeNorm T ≤ S.H.val)
      (_hSize : max Nseed (max N₀ Nwin) ≤ T.scale) (twist : Fin 3 → ℂ) (_hTwist : IsUnitTwist twist)
      (E : Finset CoefficientRgEdge), E.Nonempty → ∀ Cpack : ℝ, K ≤ Cpack →
    ∃ (G : CoefficientRgSampledPhysicalGrid T) (frame : LastModeMovingCoordinates T G.twist)
      (hf : frame.family = S.P.fast i) (selected : Fin 2 → Fin G.modes) (r : ℝ)
      (h₀ : input.FiniteAt κ C.ρ s) (U₀ : FiniteVolumeJetChart (torusFirstStepModePeriodLattice T)),
      G.twist = twist ∧ (hf ▸ frame.member :
        DressedSourceParameter (S.P.fast i).s₀.val (S.P.fast i).bStar) = y ∧ r ≠ 0 ∧
      let mode w := rgFourierProjection (A.shell.p w + physicalT3NativeMomentum G A (selected w))
      let det := deletedDeterminant (rgKasteleynModeBasis T.basis) (rgKasteleynModeShift T G.twist)
        disp (mode 0) (mode 1)
      let size := (T.scale : ℝ)^2 * Real.exp (rgTorusVolume T * dispersionPressure disp)
      let UV X := physicalTorusCompensatedUVPolynomial (F.D.slice β) β ξ.val hT G frame O
        (S.P.cut i) r G.sites E X
      let stopped := physicalT3NativeStoppedPolynomial G A u frame.J selected (UV 0)
      PhysicalT3TerminalGeometry G A u selected frame.J lo (2 * lo) ∧
      Cdet⁻¹ * size ≤ ‖det‖ ∧ ‖det‖ ≤ Cdet * size ∧
      grassmannScalarPart 2 stopped ≠ 0 ∧
      ‖physicalT3SourceStoppedAction stopped‖ ≤
        max ‖pair (n := 2) 0 0‖ (max ‖pair (n := 2) 1 1‖
          ‖pair (n := 2) 0 0 * pair 1 1‖) * (2 * A₀ + U) ∧
      GrassmannEven (UV 0) ∧ (∃ uv, grassmannScalarPart G.modes (UV 0) = Complex.exp uv) ∧
      WitnessGridChartBalanced U₀ ∧
      ExteriorAlgebra.map (G.projection D 0) (physicalT3NativeRegularPrepared G A u (UV 0) 0) =
        ExteriorAlgebra.map (G.projection D 0) (G.read D κ C.ρ 0 U₀) ∧
      ‖U₀ - G.periodize D hκ (zero_lt_one.trans_le C.rho_ge_one) 0 input h₀‖ ≤
        Buv * coefficientRgMovingScale S.Cd S.cd β * Real.exp (-rate * Real.sqrt ((T.scale : ℝ) * s)) ∧
      ∃ Bvac ≥ 0, ∀ (X : CoefficientRgFiniteSource E),
        ‖X‖ ≤ 1 / (2 * ((E.card : ℝ) + 1) * Cpack) →
        let vac := physicalTorusUVSiteLogOrder (F.D.slice β) β ξ.val hT G frame O
          (S.P.cut i) r G.sites X 0
        Summable (fun k => ‖vac k‖) ∧ (∑' k, ‖vac k‖) ≤ Bvac := by
  obtain ⟨K, hK, hInit⟩ := s8Stopped_sampledInitializer_with_uvVacuumDisc hL hP S
    hlo hPreflight C hκ hκS hρS
  refine ⟨K, hK, fun Buv rate => (hInit Buv rate).mono ?_⟩
  intro β hInit hβ
  obtain ⟨Nseed, hInit⟩ := hInit hβ
  refine ⟨Nseed, ?_⟩
  intro ξ i y htuned sites hw I c₁ cΓ Cdet A₀ U g Cr Cu Cq K₀ L N₀ Nwin hComp hWindows
    O A D V u input s disp hFinite T hT hShape hSize twist hTwist E hE Cpack hPack
  obtain ⟨G, frame, hf, sel, oldRadius, hG, hMember, hOld, hGeo, hDet₀, hDet₁, hStop⟩ :=
    s8Stopped_frame_of_nativeComparison S hβ ξ i y sites hw hComp hT hShape
      ((le_max_left N₀ Nwin).trans ((le_max_right Nseed _).trans hSize)) twist hTwist
  let p := S8SelectorPoint.ofComparisonFrame (S := S) hβ ξ i y htuned sites hT
    ((le_max_left Nseed _).trans hSize) hShape G (hG.symm ▸ hTwist) frame hf hMember
  obtain ⟨r, h₀, U₀, hr, hEven, hExp, hBal, hRead, hClose, hVac⟩ :=
    hInit Nseed p hw p.size
      ((le_max_right N₀ Nwin).trans ((le_max_right Nseed _).trans hSize)) E hE Cpack hPack
      hFinite hWindows
  obtain ⟨hNonzero, hAction⟩ := hStop E
  have hUV := physicalTorusCompensatedUVPolynomial_eq_of_nonzero_radius (F.D.slice β) β ξ.val
    hT G frame O (S.P.cut i) oldRadius r hOld hr G.sites E 0
  rw [hUV] at hNonzero hAction
  exact ⟨G, frame, hf, sel, r, h₀, U₀, hG, hMember, hr, hGeo, hDet₀, hDet₁, hNonzero,
    hAction, hEven, hExp, hBal, hRead, hClose, hVac⟩

end TiltedIsing.Impl.RG.Packet3

end
