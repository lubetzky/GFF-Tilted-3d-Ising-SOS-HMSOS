-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.TorusFirstTreesActualIndexCoverage
public import TiltedIsing.Impl.RG.TorusFirstTreesActualCommonPiece
public import TiltedIsing.Impl.RG.TorusFirstTreesLocalSpatialWeight
public import TiltedIsing.Impl.RG.TorusFirstTreesUnrootedSeries
import Mathlib.Tactic

/-! # Uniform reserved majorant for the actual signed bulk-limit pieces -/

@[expose] public section
open Classical Filter
open scoped Topology NNReal ENNReal
namespace TiltedIsing.Impl.RG

open Grassmann Lozenge Dimers

/-- The complete source factor preserves the absolute invariance of
the compensating pair sign, uniformly at every source value. -/
theorem torusFirstTrees_patchInputSign_actualCoordinate_norm {T : RGTorusShape}
    {F : Finset (RGTorusEdgeOrbit T)} {d r : ℕ}
    (cut : TorusFirstStepCutoff) (y : Fin 3 → ℂ) (c : ℝ)
    (out : Fin (2*d) → QuotientHexVertex (rgPeriodLattice T.basis))
    (p : Fin r → TorusFirstTreesInput T F) (base : TorusFirstTreesInput T F → ℂ)
    (A : RGTorusEdgeOrbit T → ℂ) (U : Finset (Fin (2*d))) :
    ‖torusFirstTreesActualSiteTupleCoefficient cut y c out p
      (fun i => torusFirstTreesPatchInputSign (torusFirstTreesInputPattern i) * base i) A U‖ =
    ‖torusFirstTreesActualSiteTupleCoefficient cut y c out p base A U‖ := by
  rw [torusFirstTrees_actualSiteTupleCoefficient_eq,torusFirstTrees_actualSiteTupleCoefficient_eq,
    norm_mul,norm_mul,torusFirstTrees_patchInputSign_coordinate_norm]

/-- The reserved size, spatial and source estimate applies to the
same signed coefficients which occur in the actual common-index
limit. This exposes the even external profile of the selected cutoff
and leaves the threshold uniform over the source data. -/
theorem torusFirstTrees_signedFullFootprintMass_le_of_externalInputs
    {Ξ : Type} [TopologicalSpace Ξ] (D : RGAdmissible Ξ)
    (hparity : HoneycombTorusParitySignInput) (hexistence : FreeLiquidLawExistenceInput)
    (w : LiquidHoneycombWeights) (c : ℝ≥0) :
    ∃ (cut : TorusFirstStepCutoff) (a η ρ₀ K b : ℝ) (M : ℝ≥0∞),
      cut.cutoff.weights = w ∧ cut.profile = firstParametersProfile ∧
      0 < a ∧ 0 < η ∧ 0 < ρ₀ ∧ 0 < K ∧ 0 < b ∧ 0 < M ∧ M ≠ ⊤ ∧
      6 * cut.cutoff.d.1 < ‖liquidRootPlus w - liquidRootMinus w‖ ∧
      ∀ᶠ β : ℝ in atTop, ∀ hβ : β ∈ D.betaRange, ∃ N₀ : ℕ,
        ∀ (ξ : Ξ) (hξ : ξ ∈ D.parameterRange)
          (T : RGTorusShape) (hT : T ∈ D.tori), N₀ ≤ T.scale →
        ∀ (y : Fin 3 → ℂ), y 0 = 1 → ‖y 1‖ = 1 → ‖y 2‖ = 1 →
        ∀ (ρ : ℝ), 0 ≤ ρ → ρ ≤ ρ₀ →
        ∀ (F : Finset (RGTorusEdgeOrbit T)) (d : ℕ)
          (out : Fin (2*d) ≃ QuotientHexVertex (rgPeriodLattice T.basis)),
        let base (p : TorusFirstTreesInput T F) :=
          torusFirstTreesPatchInputSign (torusFirstTreesInputPattern p) *
            torusFirstTreesInputBaseScalar D β ξ hT cut.cutoff.weights y p
        let δ := ENNReal.ofReal (K * Real.exp (-b * Real.rpow β (2/5)))
        ∀ root, torusFirstTreesFullFootprintRootedMass cut y c (2*a) η ρ out base root ≤
          M * (δ + ENNReal.ofReal ρ) := by
  obtain ⟨cut,a,η,ρ₀,K,b,_,_,_,_,_,M, hw,hprofile,ha,hη,hρ₀,hK,hb,
    _,_,_,_,_,hM,hMfin,hsep,hbounds⟩ :=
    torusFirstTrees_actualSpatialSeriesBounds_of_externalInputs D hparity hexistence w c c.property
  refine ⟨cut,a,η,ρ₀,K,b,M,hw,hprofile,ha,hη,hρ₀,hK,hb,hM,hMfin,hsep,?_⟩
  filter_upwards [hbounds] with β hβbounds
  intro hβ
  obtain ⟨N₀,hN₀⟩ := hβbounds hβ
  refine ⟨N₀,?_⟩
  intro ξ hξ T hT hN y hy₀ hy₁ hy₂ ρ hρ hρR F d out base δ root
  have h := ((hN₀ ξ hξ T hT hN y hy₀ hy₁ hy₂ ρ hρ hρR).2 F d out).2.2 root
  simpa only [base,torusFirstTreesFullFootprintRootedMass,
    torusFirstTrees_patchInputSign_actualCoordinate_norm] using h

end TiltedIsing.Impl.RG
