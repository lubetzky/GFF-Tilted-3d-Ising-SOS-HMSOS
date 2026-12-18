-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.HmsosSampledExteriorCofinalGeometry
import TiltedIsing.Impl.RG.HmsosRgAssemblyData
import Mathlib.Tactic

/-! # HMSOS planar coefficients on an auxiliary cofinal family -/

public section

namespace TiltedIsing.Impl.Transfer

open RG Lozenge Filter

/-- At a temperature admitted by both families, the planar HMSOS
coefficient does not depend on the compact slope range or slope parameter.
Only the planar coefficient is compared (§6.2.3 [`sec:hmsos-rooting`]). -/
theorem hmsosI103SampledPlanarCoefficient_eq
    {K K' : Set (ℝ × ℝ)} {hK : CompactPositiveSlopes K} {hK' : CompactPositiveSlopes K'}
    {β : ℝ} (hβ : β ∈ ((FH K hK).slice 0).betaRange)
    (hβ' : β ∈ ((FH K' hK').slice 0).betaRange)
    (ξ ξ' : ℝ × ℝ) (P : RGPlanarPattern) :
    ((FH K hK).slice 0).planarCoefficient β ξ P =
      ((FH K' hK').slice 0).planarCoefficient β ξ' P := by
  let A := hmsosRgVerifiedCore (expandedSlopes K hK) (expandedSlopes_positive K hK)
  let B := hmsosRgVerifiedCore (expandedSlopes K' hK') (expandedSlopes_positive K' hK')
  change A.betaThreshold ≤ β at hβ
  change B.betaThreshold ≤ β at hβ'
  change (HmsosRgAssemblyData.planarParts A β P).1 =
    (HmsosRgAssemblyData.planarParts B β P).1
  simp only [HmsosRgAssemblyData.planarParts, HmsosRgAssemblyData.temperature,
    max_eq_right hβ, max_eq_right hβ']

/-- A single cofinal HMSOS family provides comparison tori and the same
planar coefficients as the prescribed family, at all sufficiently large
temperatures. This includes an empty prescribed slope range.
The torus binder stays on the auxiliary family (Theorem 5.1 [`thm:coefficient-rg`]). -/
theorem hmsosI103SampledAuxiliaryTori
    (K : Set (ℝ × ℝ)) (hK : CompactPositiveSlopes K) :
    ∃ (K' : Set (ℝ × ℝ)) (hK' : CompactPositiveSlopes K')
      (ξ' : ℝ × ℝ), ξ' ∈ (FH K' hK').parameterRange ∧
      (∀ N : ℕ, ∃ T ∈ ((FH K' hK').slice 0).tori, N ≤ (T.scale : ℕ)) ∧
      ∀ᶠ β : ℝ in atTop,
        β ∈ ((FH K' hK').slice 0).betaRange ∧
          (β ∈ ((FH K hK).slice 0).betaRange → ∀ ξ P,
            ((FH K hK).slice 0).planarCoefficient β ξ P =
              ((FH K' hK').slice 0).planarCoefficient β ξ' P) := by
  let ξ' : ℝ × ℝ := (1, 1)
  let K' : Set (ℝ × ℝ) := {ξ'}
  have hne : K'.Nonempty := Set.singleton_nonempty ξ'
  have hK' : CompactPositiveSlopes K' := by
    refine ⟨isCompact_singleton, ?_⟩
    intro ξ hξ
    have h : ξ = ξ' := hξ
    rw [h]
    exact ⟨one_pos, one_pos⟩
  refine ⟨K', hK', ξ', rangeH K' hK' rfl,
    hmsosI103SampledTori_large_of_nonempty K' hK' hne 0, ?_⟩
  let D := hmsosRgVerifiedCore (expandedSlopes K' hK') (expandedSlopes_positive K' hK')
  filter_upwards [eventually_ge_atTop D.betaThreshold] with β hβ'
  exact ⟨hβ', fun hβ ξ P => hmsosI103SampledPlanarCoefficient_eq hβ hβ' ξ ξ' P⟩

end TiltedIsing.Impl.Transfer
