-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3UVPlaneRowChartConditions
import Mathlib.Tactic

/-! # The chart mass of the readback rows of the exit, packaged for a member

`UVPlaneChartMassAt F P κ c ρ t aE Cd cd Y` is the conclusion of
`uvPlaneRows_chartMass_le_rate_on_member` for the member `P`, with the constant `E₀ C` replaced by `aE`.
`uvPlaneChartMassAt_exists_of_selector`: the constants of the shell pairing (`κ₁`) come first, then, for the
exponents `p, rate, extBound, ρ, κ, c` of the provider, a scale cap, below which every member with the
selector data of `generalFamilyVacuumPacketOneMemberWithExponents_of_externalInputs` carries `t, aE, c₁`
and the bound `UVPlaneChartMassAt` for all `Cd > 0`, `0 < cd ≤ c₁` and `Y ≥ 0`.
-/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Classical Grassmann Lozenge Transfer Weak51 Filter Dimers
open scoped ENNReal Topology

attribute [local instance] nativeUVPlanarOuterImagesOrder

local notation "Γ[" T "]" => torusFirstStepModePeriodLattice T

/-- The chart mass bound of the readback rows of the exit on the member `P`, in the consumer's rate and the
factor `δ = coefficientRgMovingScale Cd cd β`, under the premise `‖y‖ ≤ Y δ`. The constant is
`exp(c √(s(1+ρ₀))) · uvPlaneSeriesConst s t ρ (6 externalMass (aE/Cd)) Y`. -/
@[expose] def UVPlaneChartMassAt {Ξ : Type} [TopologicalSpace Ξ] (F : TemperatureIndexedFamily Ξ)
    {W : CoefficientRgCompactLiquidWeightSet} {support : ℝ} {s : {x : ℝ // 0 < x}} {b : ℝ}
    (P : VacuumPacketOneMember W support s b) (κ c ρ t aE Cd cd Y : ℝ) : Prop :=
  ∀ᶠ β : ℝ in atTop, let D := F.slice β
    ∀ (hβ : β ∈ D.betaRange) (ξ : Ξ) (hξ : ξ ∈ D.parameterRange)
      (Q : RGCoefficientSplitCertificate D β hβ ξ hξ)
      (i : W.weights) (y : DressedSourceParameter s.val b) (e : Fin 2 → CoefficientRgEdge)
      (sites : ℕ ≃ HexCoord) (patch : Finset HexVertex)
      (keep : TorusFirstTreesPlanarInput → Prop) [DecidablePred keep]
      {n d' : ℕ} (loc : HexVertex → Fin n) (x : Fin n → Pt)
      (hsite : ∀ v ∈ patch, x (loc v) = torusFirstStepModeCoordinates v.1)
      (V : Finset Pt) (hV : ∀ t ∈ V, ∃ q : Fin d', firstTreeWindowSite sites d' q = -t)
      (K : ℕ) {T : RGTorusShape} (hT : T ∈ D.tori) {H : ℝ} (hH : D.shapeConstant ≤ H)
      (root : HexCoord) (hkeep : ∀ P', UVSectionKeep D T root P' → keep P')
      (ρ₀ : ℝ) (hρ₀0 : 0 ≤ ρ₀)
      (hρ₀ : firstIntegrationLatticeLength ((0 : Pt) - torusFirstStepModeCoordinates root) ≤ ρ₀)
      (Gr : CoefficientRgSampledPhysicalGrid T)
      (I : Finset (ℕ × FiniteVolumeJetIndex Γ[T])) (hI : ∀ q ∈ I, q.1 + 1 ≤ K)
      (hy : ‖y.val‖ ≤ Y * coefficientRgMovingScale Cd cd β),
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
          uvPlaneSeriesConst s.val t ρ (6 * P.C.externalMass * (aE / Cd)) Y) *
        coefficientRgMovingScale Cd cd β *
        Real.exp (-(c * Real.sqrt (min (1 / (144 * H)) D.cstar)) *
          Real.sqrt ((T.scale : ℝ) * s.val))

/-- `uvPlaneRows_chartMass_le_rate_on_member` in the packaged form. -/
theorem uvPlaneChartMassAt_of_member
    {Ξ : Type} [TopologicalSpace Ξ] (F : TemperatureIndexedFamily Ξ)
    (hexistence : FreeLiquidLawExistenceInput) (hparity : HoneycombTorusParitySignInput)
    {W : CoefficientRgCompactLiquidWeightSet} {support : ℝ} {s : {x : ℝ // 0 < x}} {b : ℝ}
    (P : VacuumPacketOneMember W support s b) {p : ℝ} (hp : 0 < p)
    (hpressure : ∀ i : W.weights, p ≤ freeDimerPressure i.val)
    {κ c η t ρ Ci Cg Cp : ℝ} (hκ : 0 ≤ κ) (hc : 0 ≤ c) (hη : 0 < η) (ht : 0 < t) (hρ : 0 < ρ)
    (hCi : 0 ≤ Ci) (hCg : 0 ≤ Cg)
    (hrad : η + 2 * (((2 * t * max 1 P.C.externalMass) * 2) * Real.exp 1) ≤ p / 8)
    (hext : (κ * Real.sqrt 2 + c) * Real.sqrt s.val ≤ P.C.externalExponent)
    (hrowexp : (κ * Real.sqrt 2 + c) * Real.sqrt s.val ≤ P.C.rowExponent)
    (hr : 8 * (ρ * Real.sqrt s.val / t) < 1) (hgR : 2048 * Cg * s.val ≤ t ^ 2)
    (hG : ∀ (i : W.weights) (y : DressedSourceParameter s.val b),
      Nonempty (SourceMergerRowBounds (sourceRGRescaledPairing
        (sourceRGShellPairing (P.O i y) (movingNativeCorrectionSymbol (P.O i y))) s.val)
        (κ + 2 * c) s.val Ci Cg Cp)) :
    ∃ aE c₁ : ℝ, 0 < aE ∧ 0 < c₁ ∧
      ∀ {Cd cd Y : ℝ}, 0 < Cd → 0 < cd → cd ≤ c₁ → 0 ≤ Y →
        UVPlaneChartMassAt F P κ c ρ t aE Cd cd Y := by
  obtain ⟨u, L, M, C, c₁, hu, hC, hc₁, h⟩ := uvPlaneRows_chartMass_le_rate_on_member F hexistence
    hparity P hp hpressure hκ hc hη ht hρ hCi hCg hrad hext hrowexp hr hgR hG
  exact ⟨Real.exp ((κ * Real.sqrt 2 + c) ^ 2 * s.val / (2 * η)) * C, c₁, by positivity, hc₁,
    fun hCd hcd hcd1 hY => h hCd hcd hcd1 hY⟩

/-- **The packaged chart mass from the selector data.** The constant `κ₁` depends on the support only; the
cap on the scale depends on `p, rate, extBound, ρ, κ, c` besides. -/
theorem uvPlaneChartMassAt_exists_of_selector
    {Ξ : Type} [TopologicalSpace Ξ] (F : TemperatureIndexedFamily Ξ)
    (hexistence : FreeLiquidLawExistenceInput) (hparity : HoneycombTorusParitySignInput)
    (W : CoefficientRgCompactLiquidWeightSet) (support : ℝ) (hsupport : 0 < support) :
    ∃ κ₁ : ℝ, 0 < κ₁ ∧
    ∀ {p rate extBound ρ κ c : ℝ}, 0 < p → 0 < ρ → 0 ≤ κ → 0 ≤ c →
      κ * Real.sqrt 2 + c ≤ rate → κ + 2 * c ≤ κ₁ →
      (∀ i : W.weights, p ≤ freeDimerPressure i.val) →
      ∃ cap : ℝ, 0 < cap ∧
      ∀ {s : {x : ℝ // 0 < x}} {b : ℝ} (P : VacuumPacketOneMember W support s b),
        s.val ≤ cap → P.C.externalMass ≤ extBound →
        (∀ i : W.weights, rate * Real.sqrt s.val ≤ P.C.externalExponent ∧
          rate * Real.sqrt s.val ≤ P.C.rowExponent) →
        ∃ t aE c₁ : ℝ, 0 < t ∧ 0 < aE ∧ 0 < c₁ ∧
          ∀ {Cd cd Y : ℝ}, 0 < Cd → 0 < cd → cd ≤ c₁ → 0 ≤ Y →
            UVPlaneChartMassAt F P κ c ρ t aE Cd cd Y := by
  obtain ⟨capG, κ₁, Ci, Cg, Cp, hcapG, hκ₁, hCi, hCg, hCp, hG⟩ :=
    uvPlane_G_of_outerCorrection support hsupport
  refine ⟨κ₁, hκ₁, ?_⟩
  intro p rate extBound ρ κ c hp hρ hκ hc hκc hκ₁c hpress
  obtain ⟨s₀, hs₀, hCond⟩ := uvPlane_member_conditions (p := p) (η := p / 16) (ρ := ρ) (κ := κ)
    (c := c) (Cg := Cg) (rate := rate) (extBound := extBound) (by positivity) (by linarith) hρ
    hCg.le hκc
  refine ⟨min capG s₀, lt_min hcapG hs₀, ?_⟩
  intro s b P hs hMx hExp
  rcases isEmpty_or_nonempty W.weights with hE | ⟨⟨i₀⟩⟩
  · refine ⟨1, 1, 1, one_pos, one_pos, one_pos, fun _ _ _ _ => ?_⟩
    refine Filter.Eventually.of_forall fun β => ?_
    intro D hβ ξ hξ Q i
    exact isEmptyElim i
  · obtain ⟨t, ht, hrad, hext, hrowexp, hr, hgR⟩ := hCond P (hs.trans (min_le_right ..)) hMx
      (hExp i₀).1 (hExp i₀).2
    obtain ⟨aE, c₁, haE, hc₁, h⟩ := uvPlaneChartMassAt_of_member F hexistence hparity P hp hpress
      hκ hc (by positivity) ht hρ hCi.le hCg.le hrad hext hrowexp hr hgR
      (fun i y => hG P (hs.trans (min_le_left ..)) i y κ c hκ hc hκ₁c)
    exact ⟨t, aE, c₁, ht, haE, hc₁, fun hCd hcd hcd1 hY => h hCd hcd hcd1 hY⟩

end TiltedIsing.Impl.RG.Packet3
