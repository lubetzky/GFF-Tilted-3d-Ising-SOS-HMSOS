-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorUVSectionS8Data
import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3PartitionExportVacuumWeights

public section

namespace TiltedIsing.Impl.RG.Packet3

open Filter Lozenge Transfer Weak51

/-- The native comparison on a fixed stopped member may use the Gram
cost of the sampled calculus. The vacuum density is the same on both sides. -/
theorem S8NativeComparisonAt.of_gramCost
    {F : Family} {W : CoefficientRgCompactLiquidWeightSet} {S : S8Selection F W}
    {β : ℝ} {hβ : β ∈ (F.D.slice β).betaRange} {ξ : F.K} {i : W.weights}
    {y : DressedSourceParameter S.s.val S.b} {sites : ℕ ≃ HexCoord}
    {hw : S8MarkedAt hβ ξ i y sites}
    {lo I c₁ cΓ c₁' cΓ' Cdet A U g Cr Cu Cq K L : ℝ} {N : ℕ}
    (hcΓ : 0 < cΓ) (hcΓ' : 0 < cΓ')
    (h : S8NativeComparisonAt S hβ ξ i y sites hw lo I c₁ cΓ Cdet A U g Cr Cu Cq K L N) :
    S8NativeComparisonAt S hβ ξ i y sites hw lo I c₁' cΓ' Cdet A U g Cr Cu Cq K L N := by
  have hρ : 0 < S.ρ := (by norm_num : (0 : ℝ) < 2).trans_le S.rho
  have hc : 0 < lastMode_physicalShellGramCost S.H.val I lo c₁ cΓ :=
    hcΓ.trans_le (le_max_left ..)
  have hc' : 0 < lastMode_physicalShellGramCost S.H.val I lo c₁' cΓ' :=
    hcΓ'.trans_le (le_max_left ..)
  let V := s8NativeKernel hβ ξ i y sites hw
  let u := PhysicalT2BulkHistory.state (movingNativeChart (S.P.O i y)) V
  have hDensity := physicalT3_nativeVacuumDensity_weights_eq (F.D.slice β) β ξ.val S.P i y
    V u hρ hρ hc hc'
  unfold S8NativeComparisonAt at h ⊢
  dsimp only at h ⊢
  rw [← hDensity]
  exact h

/-- Retain the original choice of comparison constants and floors when
the planar Gram cost is expressed at the sampled calculus weights. -/
theorem S8SelectedNativeComparison.of_gramCost
    {F : Family} {W : CoefficientRgCompactLiquidWeightSet} {S : S8Selection F W}
    {lo I c₁ cΓ c₁' cΓ' : ℝ} (hcΓ : 0 < cΓ) (hcΓ' : 0 < cΓ')
    (h : S8SelectedNativeComparison S lo I c₁ cΓ) :
    S8SelectedNativeComparison S lo I c₁' cΓ' := by
  intro Buv rate C r hBuv hRate hC hr
  obtain ⟨Cdet, A, U, g, Cr, Cu, Cq, K, L, hDet, hA, hU, hg, hSmall, hCr, hCu, hCq, hK, hL, hAt⟩ :=
    h Buv rate C r hBuv hRate hC hr
  refine ⟨Cdet, A, U, g, Cr, Cu, Cq, K, L, hDet, hA, hU, hg, hSmall, hCr, hCu, hCq, hK, hL, ?_⟩
  filter_upwards [hAt] with β hAt
  intro _ hβ Nseed
  obtain ⟨N, hN, hAt⟩ := hAt hβ Nseed
  refine ⟨N, hN, ?_⟩
  intro ξ i y sites hy
  obtain ⟨hw, hAt⟩ := hAt ξ i y sites hy
  exact ⟨hw, fun hMatched hWin => (hAt hMatched hWin).of_gramCost hcΓ hcΓ'⟩

end TiltedIsing.Impl.RG.Packet3
