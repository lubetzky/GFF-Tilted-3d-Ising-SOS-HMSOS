-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.V2.HsLoc
public import TiltedIsing.Impl.V2.Theorem1FullFromGMT17
public import TiltedIsing.Impl.V2.Theorem2FromGMT17
public import TiltedIsing.Impl.V2.CoefficientRgFullFromGMT17

/-!
# The four packages and the reduction

`HsLoc.lean` states the identification `HsLocTheorem` and the standard-topology versions
`GffLimitsV2_2`, `RgTypicalV2_2`, `CoefficientRgTheoremV2_2` of Theorems 1, 2 and 5.1 with the
height covariance corollary. This file splits the work into four packages and proves the three
theorems from the packages and the GMT17 input (GMT17 Proposition 10).

* S (`SobolevPackageV2_2`, unconditional): `HsLocTheorem s` for every `s > 0`.
* G (`GffTransferPackageV2_2`): given S, every `LocalGffLimit` with its `HasGFFScalingLimit`
  gives the `StdLocalGffLimit`.
* C (`CellTightnessPackageV2_2`): given S, tightness of the pinned cell fields transfers.
* A (`AffineTightnessTransferPackageV2_2`): given S, tightness of the pinned affine
  interpolations transfers.

G, C and A are unconditional; only the theorems they are applied to use the GMT17 input.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal ContDiff

namespace TiltedIsing.V2

open TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Weak51 TiltedIsing.Impl.Height
open TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Transfer

local notation "Plane" => EuclideanSpace ℝ (Fin 2)
local notation "Height" => (ℤ × ℤ → ℤ)

/-- Package S: the identification of `H^{-s}_loc(ℝ²)` with `LocalField s χ`, at every order. -/
def SobolevPackageV2_2 : Prop := ∀ s : ℝ, 0 < s → HsLocTheorem s

/-- Package G: the GFF limit in `LocalField` transfers to the standard topology. -/
def GffTransferPackageV2_2 : Prop :=
  SobolevPackageV2_2 → ∀ (μ : ProbabilityMeasure Height) (σ : ℝ) (L : Plane ≃ₗ[ℝ] Plane),
    HasGFFScalingLimit μ σ L → LocalGffLimit μ σ L → StdLocalGffLimit μ σ L

/-- Package C: tightness of the pinned cell fields transfers to the standard topology. -/
def CellTightnessPackageV2_2 : Prop :=
  SobolevPackageV2_2 → ∀ μ : ProbabilityMeasure Height,
    LocalTightnessV2_1 (μ : Measure Height) (testPairing (μ : Measure Height)) →
    StdLocalTightness (μ : Measure Height) (testPairing (μ : Measure Height))

/-- Package A: tightness of the pinned affine interpolations transfers to the standard
topology. -/
def AffineTightnessTransferPackageV2_2 : Prop :=
  SobolevPackageV2_2 → ∀ ν : StationaryErgodicLozengeLaw,
    LocalTightnessV2_1 ν.measure (affinePairingV2_1 ν) →
    StdLocalTightness ν.measure (affinePairingV2_1 ν)

/-- One model of Theorem 1: the standard GFF clause from G. -/
theorem modelLimitV2_2_of_modelLimit (hS : SobolevPackageV2_2) (hG : GffTransferPackageV2_2)
    {θ₁ θ₂ : ℝ} {law : (ℕ+ → ℕ+ × ℕ+) → ℕ+ → Measure Height} (h : ModelLimit θ₁ θ₂ law) :
    ModelLimitV2_2 θ₁ θ₂ law := by
  obtain ⟨μ, h1, h2, ⟨s, hs, L, h3, h4⟩, h5⟩ := h
  exact ⟨μ, h1, h2, ⟨s, hs, L, h3, h4, hG hS μ s L h3 h4⟩, h5⟩

/-- Theorem 1 in both topologies from Theorem 1 and G. -/
theorem gffLimitsV2_2_of_v2 (hS : SobolevPackageV2_2) (hG : GffTransferPackageV2_2)
    (h : ColdUniform (fun β θ₁ θ₂ ↦
      HmsosCase β θ₁ θ₂ ∧ SosCase β θ₁ θ₂ ∧ InterfaceCase β θ₁ θ₂ ∧ IsingCase β θ₁ θ₂)) :
    GffLimitsV2_2 := by
  intro δ hδ hδ1
  obtain ⟨β₀, hβ₀⟩ := h δ hδ hδ1
  refine ⟨β₀, fun β hβ hββ₀ θ₁ θ₂ h1 h2 ↦ ?_⟩
  obtain ⟨a, b, ⟨μ, c1, c2, ⟨s, hs, L, c3, c4⟩, c5⟩, d⟩ := hβ₀ β hβ hββ₀ θ₁ θ₂ h1 h2
  exact ⟨modelLimitV2_2_of_modelLimit hS hG a, modelLimitV2_2_of_modelLimit hS hG b,
    ⟨μ, c1, c2, ⟨s, hs, L, c3, c4, hG hS μ s L c3 c4⟩, c5⟩,
    modelLimitV2_2_of_modelLimit hS hG d⟩

/-- The diagonal height clauses of Theorem 5.1(ii) and the corollary in both topologies. -/
theorem diagonalHeightV2_2_of_v2_1 (hS : SobolevPackageV2_2) (hG : GffTransferPackageV2_2)
    (hC : CellTightnessPackageV2_2) (hA : AffineTightnessTransferPackageV2_2)
    {ν : StationaryErgodicLozengeLaw} {A : Plane ≃ₗ[ℝ] Plane} (h : DiagonalHeightV2_1 ν A) :
    DiagonalHeightV2_2 ν A := by
  obtain ⟨h0, d, a, L, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ := h
  exact ⟨h0, d, a, L, h1, h2, h3, h4, h5, h6, h7, hG hS _ _ _ h6 h7, h8, h9, h10,
    hC hS _ h9.2.2, hA hS ν h10.2.2⟩

/-- `SectorHeightV2_1` gives `SectorHeightV2_2`. -/
theorem sectorHeightV2_2_of_v2_1 (hS : SobolevPackageV2_2) (hG : GffTransferPackageV2_2)
    (hC : CellTightnessPackageV2_2) (hA : AffineTightnessTransferPackageV2_2) {F : Family}
    (h : SectorHeightV2_1 F) : SectorHeightV2_2 F := by
  obtain ⟨W, C, s₀, B, q, M, hC0, hs0, hB, hq, hM, hev⟩ := h
  refine ⟨W, C, s₀, B, q, M, hC0, hs0, hB, hq, hM, hev.mono fun β hβ ↦ ?_⟩
  obtain ⟨hb, hx⟩ := hβ
  refine ⟨hb, fun x y hxy ↦ ?_⟩
  obtain ⟨ν, h1, h2, h3, h4, w, T, h5, h6, h7, h8, h9, h10⟩ := hx x y hxy
  exact ⟨ν, h1, h2, h3, h4, w, T, h5, h6, h7, h8, h9,
    diagonalHeightV2_2_of_v2_1 hS hG hC hA h10⟩

/-- Theorem 5.1 and the corollary in both topologies from the packages. -/
theorem coefficientRgTheoremV2_2_of_v2_1 (hS : SobolevPackageV2_2)
    (hG : GffTransferPackageV2_2) (hC : CellTightnessPackageV2_2)
    (hA : AffineTightnessTransferPackageV2_2) (h : CoefficientRgTheoremV2_1) :
    CoefficientRgTheoremV2_2 :=
  fun F hF ↦ ⟨sectorHeightV2_2_of_v2_1 hS hG hC hA (h F hF).1, (h F hF).2⟩

/-- Theorem 1 in both topologies, from the GMT17 input and the packages. -/
theorem gffLimitsV2_2_of_packages
    (h12 : TiltedIsing.Impl.Reference.GMT17Printed.GMT17Proposition10Input)
    (hS : SobolevPackageV2_2) (hG : GffTransferPackageV2_2) : GffLimitsV2_2 :=
  gffLimitsV2_2_of_v2 hS hG (gff_limits_v2_of_GMT17Proposition10Input h12)

/-- Theorem 2 in both topologies, from the GMT17 input and the packages. -/
theorem rgTypicalV2_2_of_packages
    (h12 : TiltedIsing.Impl.Reference.GMT17Printed.GMT17Proposition10Input)
    (hS : SobolevPackageV2_2) (hG : GffTransferPackageV2_2) : RgTypicalV2_2 := by
  intro θ₁ θ₂ c₀ h1 h2 h3 ε R hε hR c hc
  filter_upwards [rg_typical_of_GMT17Proposition10Input h12 θ₁ θ₂ c₀ h1 h2 h3 ε R hε hR c hc]
    with β hβ
  obtain ⟨hb, ν, a, b, c', s, hs, L, d, e⟩ := hβ
  exact ⟨hb, ν, a, b, c', s, hs, L, d, e, hG hS _ s L d e⟩

/-- Theorem 5.1 and the corollary in both topologies, from the GMT17 input and the packages. -/
theorem coefficientRgTheoremV2_2_of_packages
    (h12 : TiltedIsing.Impl.Reference.GMT17Printed.GMT17Proposition10Input)
    (hS : SobolevPackageV2_2) (hG : GffTransferPackageV2_2) (hC : CellTightnessPackageV2_2)
    (hA : AffineTightnessTransferPackageV2_2) : CoefficientRgTheoremV2_2 :=
  coefficientRgTheoremV2_2_of_v2_1 hS hG hC hA
    (coefficientRgTheoremV2_1_of_GMT17Proposition10Input h12)

end TiltedIsing.V2
