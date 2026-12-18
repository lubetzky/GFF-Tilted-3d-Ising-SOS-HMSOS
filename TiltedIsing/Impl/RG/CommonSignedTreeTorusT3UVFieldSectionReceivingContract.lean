-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3UVFieldSectionComparisonOnMember
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeZeroSourceSelectedWindows
import all TiltedIsing.Impl.RG.CommonSignedTreeTorusUVSiteVacuum

/-! # Use the finite-section S-8 bound in the literal receiving-window contract -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Dimers Filter Grassmann Lozenge Transfer Weak51
open scoped Classical FirstSourceGaussianBanach Topology

attribute [local instance] siteVacuumRing siteVacuumExternalSMul

local notation "Γ[" T "]" => torusFirstStepModePeriodLattice T
local notation "Q[" T "]" => Pt ⧸ Γ[T]
local notation "Window" => ℕ × Finset HexVertex
local notation "𝓕" => (SProd.sprod (atTop : Filter ℕ) (atTop : Filter (Finset HexVertex)))

/-- Apply the S-8 cap to the derivative windows on the supplied member.
The signed limits select the native radius and independent planar orders.
The section exhaustion applies at that same radius. The single S-8
input is the eventual joint mass on the finite-section comparison
before the exterior projection. -/
theorem physicalT3_nativeUVReceivingWindows_of_derivativeLimits_and_sectionS8Mass
    {Ξ : Type} [TopologicalSpace Ξ] {F : RGAdmissible Ξ}
    {β : ℝ} {hβ : β ∈ F.betaRange} {ξ : Ξ} {hξ : ξ ∈ F.parameterRange}
    (Q : RGCoefficientSplitCertificate F β hβ ξ hξ)
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {x : ℝ // 0 < x}}
    (P : VacuumPacketOneMember W support s b) (i : W.weights)
    (y : DressedSourceParameter s.val b) (sites : ℕ ≃ HexCoord)
    {T : RGTorusShape} (hT : T ∈ F.tori) (G : CoefficientRgSampledPhysicalGrid T)
    (frame : LastModeMovingCoordinates T G.twist)
    {m : ℕ} (ix : Fin m ≃ JetLeg × Q[T])
    (V : JetKernel (movingNativeChart (P.O i y)).shell.p) {κ ρ : ℝ}
    (hκ : 0 ≤ κ) (hρ : 0 < ρ) {C Buv rate δ : ℝ} (hCB : C < Buv) (hδ : 0 < δ)
    (sectionSites : Window → Finset Pt) :
    let O := P.O i y
    let D := physicalNativeShellChart (movingNativeChart O)
    let radius := infraredScale D.shell 0
    let input := PhysicalT2BulkHistory.input (movingNativeChart O) V 0
    let setup := sourceFastSetup (P.fast i) y
    let proj := ExteriorAlgebra.map (G.projection D 0)
    let X : CoefficientRgFiniteSource (∅ : Finset CoefficientRgEdge) := 0
    let planeJet := bilinearForm G.modes (Matrix.diagonal (physicalT3NativePlanarUVResidualDiagonal G O setup))
    let sectionComparison r := physicalT3UVSectionDerivativeComparison Q P i y sites hT G frame ix r sectionSites
    let window r := physicalT3UVSignedDerivativeWindow Q P i y sites hT G frame ix r
    ∀ (r : input.FiniteAt κ ρ radius → ℝ)
      (plane : input.FiniteAt κ ρ radius → ℕ → Algebra G.modes)
      (row : input.FiniteAt κ ρ radius → ℕ → FiniteVolumeJetIndex Γ[T] → ℂ),
    (∀ h₀,
      r h₀ ≠ 0 ∧
        HasSum (fun k => proj (plane h₀ k))
          (proj (G.read D κ ρ 0 (G.periodize D hκ hρ 0 input h₀) - planeJet)) ∧
        (∀ k j, Tendsto (fun t => window (r h₀) t k j) 𝓕 (𝓝 (row h₀ k j))) ∧
        (∀ k n (a : Fin (n+2) → JetLeg), ¬ InfraredBalancedLabels (fun j => (a j).1) →
          ∀ x, row h₀ k ⟨n,a,x⟩ = 0) ∧
        (∀ k, Tendsto (fun t => proj (physicalT3NativeUVReceivingRowPolynomial G D (window (r h₀) t k)))
          𝓕 (𝓝 (proj (physicalTorusUVSiteFieldLogOrder F β ξ hT G frame O (P.cut i) (r h₀) G.sites X 0 k -
            physicalTorusUVSiteLogOrder F β ξ hT G frame O (P.cut i) (r h₀) G.sites X 0 k • 1 -
            plane h₀ k))))) →
    (∀ h₀ k j, Tendsto (fun t => sectionComparison (r h₀) t k j - window (r h₀) t k j) 𝓕 (𝓝 0)) →
    (∀ h₀, PhysicalT3UVSectionS8Mass Γ[T] κ ρ radius (T.scale : ℝ) C rate δ (sectionComparison (r h₀))) →
    PhysicalT3NativeUVReceivingWindows 𝓕 F β ξ hT G frame O (P.cut i) V setup hκ hρ Buv rate δ := by
  intro O D radius input setup proj X planeJet sectionComparison window r plane row hSigned hExhaust hS8Mass
  intro h₀
  obtain ⟨hr, hSum, hCoord, hBal, hProj⟩ := hSigned h₀
  have hMass := physicalT3_uvDerivativeWindow_chartMass_le_of_S8Mass κ ρ radius (T.scale : ℝ)
    hCB hδ (sectionComparison (r h₀)) (window (r h₀)) (row h₀) hCoord (hExhaust h₀) (hS8Mass h₀)
  exact ⟨r h₀, plane h₀, row h₀, window (r h₀), hr, hSum, hCoord, hBal, hProj, hMass⟩

end TiltedIsing.Impl.RG.Packet3
