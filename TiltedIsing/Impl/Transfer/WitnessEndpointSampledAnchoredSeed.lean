-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.BulkFirstStepDualGaussian
public import TiltedIsing.Impl.Transfer.LastModeMovingInitialGrid
public import TiltedIsing.Impl.Transfer.WitnessEndpointSampledRetainedSectorMass
public import TiltedIsing.Impl.Transfer.WitnessFirstIntegrationNorm
import TiltedIsing.Impl.RG.TorusFirstStepImageSlowClauses
import TiltedIsing.Impl.Transfer.WitnessEndpointSampledInitialRows
import TiltedIsing.Impl.Transfer.WitnessEndpointSampledRootClusterActual
import TiltedIsing.Impl.Transfer.WitnessEndpointSampledSignedSeed
import Mathlib.Tactic

/-! # The anchored physical insertion in the sampled source-jet norm -/

public section

namespace TiltedIsing.Impl.Transfer

open RG Grassmann Lozenge
open scoped Classical FirstSourceGaussianBanach

local notation "Q[" Γ "]" => (ℤ × ℤ) ⧸ Γ

set_option backward.isDefEq.respectTransparency false in
/-- Lemma 5.47 [`lem:one-insertion-rg`]. The signed grid image of
every balanced spatial insertion has a sampled site-word representative.
The anchor follows the same reflection as the dual seed. In source-jet
units its mass is at most the first-integration anchored norm divided by
the outer shell scale. This estimate includes arbitrary spatial support
and needs only a common positive lower bound on that scale. -/
theorem witnessEndpoint_sampledAnchoredSeed_of_balancedInsertion
    {T : RGTorusShape} {n d : ℕ} (y : Fin 3 → ℂ) (cut : TorusFirstStepCutoff)
    (out : Fin (2 * n) → QuotientHexVertex (rgPeriodLattice T.basis))
    (grid : Fin d ≃ FiniteVolumeBBFGrid (torusFirstStepModePeriodLattice T))
    (p : Fin 2 → ℝ × ℝ) (x : QuotientHexVertex (rgPeriodLattice T.basis))
    (Y : Algebra n) (hY : SpatialKernelColourBalanced out Y) (hd : n ≤ d)
    (a c κ ρ s sMin q : ℝ) (hκ : 0 ≤ κ) (hρ : 0 ≤ ρ)
    (hsMin : 0 < sMin) (hs : sMin ≤ s)
    (ha : 2 * κ * Real.sqrt s ≤ a) (hc : 2 * (ρ * Real.sqrt s) ≤ c)
    (hq : singleInsertionNorm out a c x Y ≤ q) :
    let Γ := torusFirstStepModePeriodLattice T
    let I := FiniteVolumeBBFSiteWordIndex Γ d
    let τ := finiteVolumeBBFFlavorTwist p (torusFirstStepOrientationCharacter y)⁻¹
    let anchor := torusFirstStepModeQuotientEquiv T x.1
    let Z := ExteriorAlgebra.map ((firstBulkDualGeneratorMap d).comp
      (lastModeSpatialGridMap y (1 / Real.sqrt cut.cutoff.d.1)
        (Real.sqrt cut.cutoff.d.1) out grid p)) Y
    let node (i : I) := ((finiteVolumeBBFSiteWord i).map (fun l =>
      ExteriorAlgebra.ι ℂ (finiteVolumeBBFSiteField Γ τ
        (finiteVolumeBBFGridField Γ grid) l.1.1 l.1.2 l.2))).prod
    ∃ m : I → ℂ,
      (∀ i, m i ≠ 0 → InfraredBalancedLabels i.2.1) ∧
      (∑ i, m i • node i) = Z - grassmannScalarPart d Z • 1 ∧
      s * (∑ i, witnessEndpointSampledRetainedAnchorWeight Γ κ ρ s anchor
        (i.1.val + 2) (finiteVolumeBBFSiteWordCoordinates Γ i.1 i.2) * ‖m i‖) ≤ q / sMin := by
  intro Γ I τ anchor Z node
  let flip (v : QuotientHexVertex (rgPeriodLattice T.basis)) :
      QuotientHexVertex (rgPeriodLattice T.basis) := (-v.1, !v.2)
  obtain ⟨Y', hY', hnorm, hZ⟩ := witnessEndpoint_sampledSignedSeed_norm_eq y cut out grid p x Y hY a c
  let m : I → ℂ := witnessEndpointSampledInitialRows y cut (flip ∘ out) Y'
  refine ⟨m, fun i hi => (witnessEndpoint_siteWordColourCharge_eq_zero_iff Γ i).mp
    (witnessEndpoint_sampledInitialRows_support y cut (flip ∘ out) Y' hY' i hi).1, ?_, ?_⟩
  · change Z = ExteriorAlgebra.map (lastModeSpatialGridMap y (1 / Real.sqrt cut.cutoff.d.1)
      (Real.sqrt cut.cutoff.d.1) (flip ∘ out) grid p) Y' at hZ
    rw [hZ, grassmannScalarPart_exteriorMap]
    exact witnessEndpoint_sampledInitialRows_readout y cut (flip ∘ out) grid p Y' hY' hd
  · have hs' : 0 < s := hsMin.trans_le hs
    let r := (flip x).1.out
    have hr : (r : HexCoord ⧸ rgPeriodLattice T.basis) = (flip x).1 := Quotient.out_eq _
    have hanchor : ((-torusFirstStepModeCoordinates r : HexCoord) : Q[Γ]) = anchor := by
      rw [QuotientAddGroup.mk_neg, ← torusFirstStepModeQuotientEquiv_mk T r, hr]
      change -torusFirstStepModeQuotientEquiv T (-x.1) = torusFirstStepModeQuotientEquiv T x.1
      rw [map_neg, neg_neg]
    have hm := witnessEndpoint_sampledInitialRows_mass_le y cut (flip ∘ out) grid p Y' hY'
      (flip x) r hr (fun i => ((flip ∘ out) i).1.out) (fun i => Quotient.out_eq ((flip ∘ out) i).1)
      a c κ ρ s hκ hρ hs' ha hc
    dsimp only at hm hnorm
    rw [hanchor, hnorm] at hm
    have hc₀ : 0 ≤ c := (by positivity : 0 ≤ 2 * (ρ * Real.sqrt s)).trans hc
    have hq₀ : 0 ≤ q := (show 0 ≤ singleInsertionNorm out a c x Y from by
      unfold singleInsertionNorm
      positivity).trans hq
    calc
      _ ≤ s * ((s ^ 2)⁻¹ * singleInsertionNorm out a c x Y) :=
        mul_le_mul_of_nonneg_left hm hs'.le
      _ ≤ s * ((s ^ 2)⁻¹ * q) := by gcongr
      _ = q / s := by field_simp [hs'.ne']
      _ ≤ q / sMin := div_le_div_of_nonneg_left hq₀ hsMin hs

end TiltedIsing.Impl.Transfer
