-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.InterfaceRgLiftFirstSmallCoefficient
public import TiltedIsing.Impl.RG.InterfaceRgLiftFirstAuxiliaryPlanarContinuation
public import TiltedIsing.Impl.RG.HmsosRgPlanarCoefficients

/-! # The choice-independent planar branch of the lift-first coefficient -/

@[expose] public section
namespace TiltedIsing.Impl.RG

open Set TiltedIsing.Impl.Interface TiltedIsing.Impl.Lozenge
open scoped Classical ENNReal
noncomputable section

variable {C₀ : ℕ} (U : InterfacePerturbation C₀)

/-- The exact planar Step 4 coefficient and its absolute sum. The
containing reference is chosen only when the patch has a proper planar
continuation (Step 4 of the proof of Proposition 4.15 [`st:interface-completion-canonical`]). -/
def interfaceRgPlanarWindowValuesLiftFirst (T : Finset (HexVertex × HexVertex))
    (t β : ℝ) (L : ℕ) (R : ℝ) : ℝ × ℝ≥0∞ :=
  if h : ∃ φ : PlanarFootprintReference, (T : Set _) ⊆ φ.tiling then
    (auxiliaryLiftFirstPlanarCoefficient U h.choose T t β L R,
      auxiliaryLiftFirstPlanarAbsoluteSum U h.choose T t β L R)
  else (0, 0)

/-- On a connected patch, any proper continuation gives both values of
the planar Step 4 reader. -/
theorem interfaceRgPlanarWindowValuesLiftFirst_eq_on_continuation
    (T : Finset (HexVertex × HexVertex)) (φ : PlanarFootprintReference)
    (hφ : (T : Set _) ⊆ φ.tiling)
    (hconn : (honeycomb.induce (triangleSupport T : Set HexVertex)).Connected)
    (t β : ℝ) (L : ℕ) (R : ℝ) :
    interfaceRgPlanarWindowValuesLiftFirst U T t β L R =
      (auxiliaryLiftFirstPlanarCoefficient U φ T t β L R,
        auxiliaryLiftFirstPlanarAbsoluteSum U φ T t β L R) := by
  have h : ∃ ψ : PlanarFootprintReference, (T : Set _) ⊆ ψ.tiling := ⟨φ, hφ⟩
  unfold interfaceRgPlanarWindowValuesLiftFirst
  rw [dite_eq_left h]
  have hvalues := auxiliaryLiftFirst_planarCoefficients_eq_of_continuation U h.choose T φ
    h.choose_spec hφ hconn t β L R
  exact Prod.ext hvalues.1 hvalues.2

/-- The planar coefficient evaluated on the edges of the RG pattern in
the physical chart used by the torus projection. -/
def interfaceRgPlanarCoefficientLiftFirst (t β : ℝ) (L : ℕ) (R : ℝ) (P : RGPlanarPattern) : ℝ :=
  (interfaceRgPlanarWindowValuesLiftFirst U (hmsosRgPlanarEdges P) t β L R).1

/-- Any proper continuation in physical sorting coordinates computes the
planar RG coefficient. -/
theorem interfaceRgPlanarCoefficientLiftFirst_eq_on_continuation
    (P : RGPlanarPattern) (φ : PlanarFootprintReference)
    (hφ : (hmsosRgPlanarEdges P : Set _) ⊆ φ.tiling)
    (t β : ℝ) (L : ℕ) (R : ℝ) :
    interfaceRgPlanarCoefficientLiftFirst U t β L R P =
      auxiliaryLiftFirstPlanarCoefficient U φ (hmsosRgPlanarEdges P) t β L R := by
  exact congrArg Prod.fst (interfaceRgPlanarWindowValuesLiftFirst_eq_on_continuation U _ φ hφ
    (hmsosRgPlanarEdges_connected _) t β L R)

-- Statement (Remark 4.5 [`rem:rg-sources`]; Step 4 of the proof of Proposition 4.15 [`st:interface-completion-canonical`]).
-- The small torus branch equals the native planar reader evaluated on
-- its geometric lift, whether or not a torus continuation exists.
theorem auxiliaryLiftFirstSmallCoefficient_eq_planarWindowValues
    {n a b : ℕ+} (hn : 3 ≤ (n : ℕ))
    (W : Finset (PeriodicTile n a b)) (hW : PeriodicBlackAnchored W)
    (hc : ((honeycombTorus n a b).induce (periodicPatternSupport n a b W : Set _)).Connected)
    (center : DiagonalPoint) (D : ℝ) (hr : 6 * (D + 2) < (n : ℕ))
    (hdiam : HasFlatDiameter n a b
      (torusCoveredRegion n a b (periodicTilePattern n a b W : Set _)) D)
    (hcenter : flatTorusProjection n a b center ∈
      torusCoveredRegion n a b (periodicTilePattern n a b W : Set _))
    (t β : ℝ) (hβ : 2 * (C₀ : ℝ) ≤ interfaceHistoryBudget β)
    (L : ℕ) (hL : 2 ≤ L) (R : ℝ) (hR : 2 ≤ R) :
    auxiliaryLiftFirstSmallCoefficient U hn W hc center D hr hdiam hcenter t β hβ L hL R hR =
      (interfaceRgPlanarWindowValuesLiftFirst U (rgGeometricLift W center (D + 1)) t β L R).1 := by
  let T := rgGeometricLift W center (D + 1)
  have conn : (honeycomb.induce (triangleSupport T : Set HexVertex)).Connected :=
    rgGeometricLift_connected W hW center D hr hdiam hcenter hc
  by_cases h : ∃ M : HoneycombTorusMatching (diagonalLattice n a b), W ⊆ canonicalMatchingTiles M
  · have hex := auxiliaryLiftFirst_smallCoefficient_has_planarValue U hn W hc center D hr hdiam hcenter
      h.choose h.choose_spec t β hβ L hL R hR
    unfold auxiliaryLiftFirstSmallCoefficient
    rw [dite_eq_left h]
    exact (congrArg Prod.fst (interfaceRgPlanarWindowValuesLiftFirst_eq_on_continuation U T hex.choose
      hex.choose_spec.1 conn t β L R)).symm
  · simp only [auxiliaryLiftFirstSmallCoefficient, dite_eq_right h, interfaceRgPlanarWindowValuesLiftFirst]
    split <;> rfl

end
end TiltedIsing.Impl.RG
