-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3UVPlaneRowChartWindow
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3UVPlaneRowChartCap
import Mathlib.Tactic

/-! # The chart mass of the readback rows of the physical window, from the patch-Gram envelope

`uvPlaneRows_chartMass_le_rate_of_patchGram` replaces the hypotheses `hCap`, `hcapδ` of
`uvPlaneRows_chartMass_le_rate_of_window` by the data of the patch-Gram envelope of the member: the Gram
representation, the determinant regularity, the exponents `hext`, `hrowexp`, and the rooted primitive
activity at radius `2 * t` of total at most `d`, with `d ≤ d₀ δ`. The cap is `ofReal (6 * externalMass * d)`.
-/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Classical Grassmann Lozenge Transfer Weak51
open scoped ENNReal

attribute [local instance] nativeUVPlanarOuterImagesOrder

local notation "Γ[" T "]" => torusFirstStepModePeriodLattice T

/-- **The chart mass of the readback rows of the physical window, from the patch-Gram envelope.** -/
theorem uvPlaneRows_chartMass_le_rate_of_patchGram
    {Ξ : Type} [TopologicalSpace Ξ]
    {D : RGAdmissible Ξ} {β : ℝ} {hβ : β ∈ D.betaRange} {ξ : Ξ} {hξ : ξ ∈ D.parameterRange}
    (Q : RGCoefficientSplitCertificate D β hβ ξ hξ)
    {W : CoefficientRgCompactLiquidWeightSet} {support : ℝ}
    {s : {x : ℝ // 0 < x}} {b : ℝ}
    (P : VacuumPacketOneMember W support s b) (i : W.weights)
    (y : DressedSourceParameter s.val b) (e : Fin 2 → CoefficientRgEdge)
    (sites : ℕ ≃ HexCoord) (patch : Finset HexVertex)
    (keep : TorusFirstTreesPlanarInput → Prop) [DecidablePred keep]
    {n d' : ℕ} (loc : HexVertex → Fin n) (x : Fin n → Pt)
    (hsite : ∀ v ∈ patch, x (loc v) = torusFirstStepModeCoordinates v.1)
    (V : Finset Pt) (hV : ∀ t ∈ V, ∃ q : Fin d', firstTreeWindowSite sites d' q = -t)
    {κ c Ci Cg Cp t : ℝ}
    (G : SourceMergerRowBounds (sourceRGRescaledPairing
        (sourceRGShellPairing (P.O i y) (movingNativeCorrectionSymbol (P.O i y))) s.val)
        (κ + 2*c) s.val Ci Cg Cp)
    (hκ : 0 ≤ κ) (hc : 0 ≤ c) (ht : 0 < t)
    (uG mg : ℝ) (Wg : HexCoord → CorrectGramSpace) (Bg : CorrectGramBlackForm → CorrectGramSpace)
    (hGram : FirstStepFamilyGramRepresentation (P.K i).covariance (P.K i).weights y
      (3 * P.C.ordinaryMass) uG Wg Bg)
    (L : ℕ+) (matching : Dimers.PlaneHoneycombMatching) (hm : 0 ≤ mg)
    (hdet : ∀ p tag, vacuumPlanarSplitCoefficient Q (P.K i).weights tag p ≠ 0 →
      (selectedPatchMatrix (vacuumPlanarInputPatch L matching tag p).2.2 (P.K i).weights).det ≠ 0)
    {η v d d₀ : ℝ} (hη : 0 < η) (hv : 0 < v) (hd : 0 ≤ d)
    (hext : (κ * Real.sqrt 2 + c) * Real.sqrt s.val ≤ P.C.externalExponent)
    (hrowexp : (κ * Real.sqrt 2 + c) * Real.sqrt s.val ≤ P.C.rowExponent)
    (hact : ∀ x', (∑' π : TorusFirstTreesPlanarInput, if x' ∈ π.support then
      uvPlaneExitActivity Q (P.K i).weights L matching Bg uG mg (2 * t) κ s.val c η
        P.C.externalMass π *
          TiltedIsing.Impl.rootedTreeExpWeight (ENNReal.ofReal v) π.support else 0) ≤
        ENNReal.ofReal d)
    (hθ : 4 * (8 * Real.exp 2 * P.C.rowMass * d / v) ≤ 1 / 4)
    (K : ℕ)
    {T : RGTorusShape} (hT : T ∈ D.tori) {H : ℝ} (hH : D.shapeConstant ≤ H)
    (root : HexCoord) (hkeep : ∀ P', UVSectionKeep D T root P' → keep P')
    (ρ₀ : ℝ) (hρ₀0 : 0 ≤ ρ₀)
    (hρ₀ : firstIntegrationLatticeLength ((0 : Pt) - torusFirstStepModeCoordinates root) ≤ ρ₀)
    (Gr : CoefficientRgSampledPhysicalGrid T) {ρ : ℝ} (hρ : 0 < ρ)
    (hr : 8 * (ρ * Real.sqrt s.val / t) < 1)
    (I : Finset (ℕ × FiniteVolumeJetIndex Γ[T])) (hI : ∀ q ∈ I, q.1 + 1 ≤ K)
    {δ Y : ℝ} (hδ : 0 ≤ δ) (hd₀ : 0 ≤ d₀) (hY : 0 ≤ Y) (hdd : d ≤ d₀ * δ)
    (hmag : ((coefficientRgCompensatingJet y.val).magnitude : ℝ) ≤ Y * δ)
    (hb : 512*(ENNReal.ofReal t)⁻¹^2*(2*((Fintype.card JetLeg : ℝ≥0∞) *
            ENNReal.ofReal (Ci/s.val)))*
          (ENNReal.ofReal (6 * P.C.externalMass * d) + (ENNReal.ofReal (t^2) *
            ENNReal.ofReal (14*s.val*((coefficientRgCompensatingJet y.val).magnitude : ℝ)))/2) ≤ 2⁻¹)
    (hg : 1024*(ENNReal.ofReal t)⁻¹^2*ENNReal.ofReal (Cg*s.val) ≤ 2⁻¹) :
    let O := P.O i y
    let g := sourceRGShellPairing O (movingNativeCorrectionSymbol O)
    let D₀ := physicalNativeShellChart (movingNativeChart O)
    let Zs := (vacuumPlanarWindowInputs patch).filter keep
    let K₀ := physicalT3NativeUVPlanarCompensatedWindowRawMask Q P i y sites
      (uvPlanarFitsIn (vacuumPlanarWindowInputs patch))
    let U (j : ℕ) := vacuumPlanarSpatialRestrict V (fun _ => K₀ j) []
    let K₀Z := physicalT3NativeUVPlanarCompensatedWindowRawMask Q P i y sites (uvPlanarFitsIn Zs)
    let UZ (j : ℕ) := vacuumPlanarSpatialRestrict V (fun _ => K₀Z j) []
    ∑ q ∈ I, finiteVolumeJetChartWeight Γ[T] κ ρ s.val q.2 *
        ‖uvFieldPlanarTaggedImageRow Gr D₀ g UZ (q.1 + 1) q.2 -
          uvFieldPlanarTaggedImageRow Gr D₀ g U (q.1 + 1) q.2‖ ≤
      (Real.exp (c * Real.sqrt (s.val * (1 + ρ₀))) *
          uvPlaneSeriesConst s.val t ρ (6 * P.C.externalMass * d₀) Y) * δ *
        Real.exp (-(c * Real.sqrt (min (1 / (144 * H)) D.cstar)) *
          Real.sqrt ((T.scale : ℝ) * s.val)) := by
  intro O g D₀ Zs K₀ U K₀Z UZ
  have hMx : 0 ≤ P.C.externalMass := P.C.externalMass_pos.le
  have hCap := uvPlane_hCap_of_patchGram Q (P.fast i) y (P.K i) (fun x' => P.covariance_eq i y x')
    uG mg Wg Bg hGram L matching hm hdet (κ := κ) (s := s.val) (c := c) (η := η) (v := v)
    (d := d) (t' := 2 * t) (by positivity) hκ s.property hc hη hv hd hext hrowexp hact hθ
  have hcapδ : ENNReal.ofReal (6 * P.C.externalMass * d) ≤
      ENNReal.ofReal ((6 * P.C.externalMass * d₀) * δ) := by
    refine ENNReal.ofReal_le_ofReal ?_
    calc 6 * P.C.externalMass * d ≤ 6 * P.C.externalMass * (d₀ * δ) :=
          mul_le_mul_of_nonneg_left hdd (by positivity)
      _ = _ := by ring
  exact uvPlaneRows_chartMass_le_rate_of_window Q P i y e sites patch keep loc x hsite V hV G hκ hc ht
    (ENNReal.ofReal (6 * P.C.externalMass * d)) hCap K hT hH root hkeep ρ₀ hρ₀0 hρ₀ Gr hρ hr I hI hδ
    (by positivity) hY hcapδ hmag hb hg

end TiltedIsing.Impl.RG.Packet3
