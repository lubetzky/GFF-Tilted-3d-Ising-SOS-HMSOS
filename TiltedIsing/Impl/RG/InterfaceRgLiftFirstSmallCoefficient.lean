-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.InterfaceRgLiftFirstAuxiliaryEmbeddedCoefficient
public import TiltedIsing.Impl.RG.InterfaceRgLiftFirstSmallSheet

/-! # The planar evaluation of small represented torus coefficients -/

@[expose] public section
namespace TiltedIsing.Impl.RG

open Set TiltedIsing.Impl.Interface TiltedIsing.Impl.Ising TiltedIsing.Impl.Lozenge
open scoped Classical
noncomputable section

-- Statement (the proof of Lemma 3.32 [`lem:interface-perturbed-anchored-lifting`]; Step 4 of the proof of Proposition 4.15 [`st:interface-completion-canonical`]).
-- A connected quotient partial matching with a containing torus
-- matching and the stated diameter bound is evaluated on its centroid-ball
-- lift. A proper planar continuation exists, and its native coefficient
-- agrees with the torus coefficient for every containing matching.
theorem auxiliaryLiftFirst_smallCoefficient_has_planarValue {C₀ : ℕ} (U : InterfacePerturbation C₀)
    {n a b : ℕ+} (hn : 3 ≤ (n : ℕ))
    (W : Finset (PeriodicTile n a b))
    (hc : ((honeycombTorus n a b).induce (periodicPatternSupport n a b W : Set _)).Connected)
    (center : DiagonalPoint) (D : ℝ) (hr : 6 * (D + 2) < (n : ℕ))
    (hdiam : HasFlatDiameter n a b
      (torusCoveredRegion n a b (periodicTilePattern n a b W : Set _)) D)
    (hcenter : flatTorusProjection n a b center ∈
      torusCoveredRegion n a b (periodicTilePattern n a b W : Set _))
    (M : HoneycombTorusMatching (diagonalLattice n a b)) (hM : W ⊆ canonicalMatchingTiles M)
    (t β : ℝ) (hβ : 2 * (C₀ : ℝ) ≤ interfaceHistoryBudget β)
    (L : ℕ) (hL : 2 ≤ L) (R : ℝ) (hR : 2 ≤ R) :
    let T := rgGeometricLift W center (D + 1)
    ∃ φ : PlanarFootprintReference, (T : Set _) ⊆ φ.tiling ∧
      ∀ N : HoneycombTorusMatching (diagonalLattice n a b), W ⊆ canonicalMatchingTiles N →
        auxiliaryLiftFirstPlanarCoefficient U φ T t β L R =
          auxiliaryLiftFirstCoefficientOnTorus U hn N t β L hL R hR W := by
  intro T
  have hW : PeriodicBlackAnchored W :=
    fun q hq => (canonicalMatchingTiles_spec M q (hM hq)).1
  obtain ⟨P, hQ, hPM, _⟩ := auxiliaryCommonWindow_partialMatching hn M M W hM hM
  have hp : ((quotientHoneycomb _).induce P.support).Connected := hQ.symm ▸ hc
  obtain ⟨root, hs, ht⟩ := auxiliaryLiftFirst_smallSheet W hW P hQ hp center D hr hdiam hcenter
  have im : T.image (projectPeriodicTile n a b) = W := by
    have him := rgGeometricLift_image W hW center D hdiam hcenter
    convert him using 1 <;> congr 1 <;> exact Subsingleton.elim _ _
  have hmatch : T.image (projectPeriodicTile n a b) ⊆ canonicalMatchingTiles M := im.symm ▸ hM
  have hproj : P.support = periodicPatternSupport n a b (T.image (projectPeriodicTile n a b)) :=
    im.symm ▸ hQ
  have hedge (e) (he : e ∈ T) : honeycomb.Adj e.1 e.2 :=
    ((mem_rgGeometricLift W center (D + 1) e).mp he).2.2.1
  have hBlack (e) (he : e ∈ T) : e.1.2 = true :=
    ((mem_rgGeometricLift W center (D + 1) e).mp he).2.2.2.1
  have hinj : Set.InjOn (projectPeriodicTile n a b) (T : Set _) :=
    rgGeometricLift_injective W center (D + 1) (by linarith)
  obtain ⟨φ, hφ, hspin⟩ := auxiliaryLiftFirst_exists_planarReference_containing_embeddedTiles
    hn M P root T ht hs hedge hBlack hmatch
  refine ⟨φ, hφ, fun N hN => ?_⟩
  have eq := auxiliaryLiftFirst_planarCoefficient_eq_on_matching U hn M P root T φ hp hPM ht
    hs hφ hmatch hinj hspin hproj t β hβ L hL R hR N (im.symm ▸ hN)
  exact im ▸ eq

section SmallCoefficient

variable {C₀ : ℕ} (U : InterfacePerturbation C₀) {n a b : ℕ+} (hn : 3 ≤ (n : ℕ))
variable (W : Finset (PeriodicTile n a b))
variable (hc : ((honeycombTorus n a b).induce (periodicPatternSupport n a b W : Set _)).Connected)
variable (center : DiagonalPoint) (D : ℝ) (hr : 6 * (D + 2) < (n : ℕ))
variable (hdiam : HasFlatDiameter n a b
  (torusCoveredRegion n a b (periodicTilePattern n a b W : Set _)) D)
variable (hcenter : flatTorusProjection n a b center ∈
  torusCoveredRegion n a b (periodicTilePattern n a b W : Set _))
variable (t β : ℝ) (hβ : 2 * (C₀ : ℝ) ≤ interfaceHistoryBudget β)
variable (L : ℕ) (hL : 2 ≤ L) (R : ℝ) (hR : 2 ≤ R)

local notation "T" => rgGeometricLift W center (D + 1)

/-- The small-pattern branch evaluates the native planar sum on the
centroid-ball lift. If a torus matching contains the pattern, take a
continuation aligned with that matching. Otherwise use a planar
continuation when one exists. -/
def auxiliaryLiftFirstSmallCoefficient : ℝ :=
  if h : ∃ M : HoneycombTorusMatching (diagonalLattice n a b), W ⊆ canonicalMatchingTiles M then
    let eq := auxiliaryLiftFirst_smallCoefficient_has_planarValue U hn W hc center D hr hdiam hcenter
      h.choose h.choose_spec t β hβ L hL R hR
    auxiliaryLiftFirstPlanarCoefficient U eq.choose T t β L R
  else if h : ∃ φ : PlanarFootprintReference, (T : Set _) ⊆ φ.tiling then
    auxiliaryLiftFirstPlanarCoefficient U h.choose T t β L R
  else 0

-- Statement (Step 4 of the proof of Proposition 4.15 [`st:interface-completion-canonical`]).
-- When the small pattern occurs on a torus matching, its planar
-- evaluation is the exact torus group coefficient of that matching.
theorem auxiliaryLiftFirstSmallCoefficient_eq_on_matching
    (M : HoneycombTorusMatching (diagonalLattice n a b)) (hM : W ⊆ canonicalMatchingTiles M) :
    auxiliaryLiftFirstSmallCoefficient U hn W hc center D hr hdiam hcenter t β hβ L hL R hR =
      auxiliaryLiftFirstCoefficientOnTorus U hn M t β L hL R hR W := by
  have h : ∃ N : HoneycombTorusMatching (diagonalLattice n a b), W ⊆ canonicalMatchingTiles N :=
    ⟨M, hM⟩
  unfold auxiliaryLiftFirstSmallCoefficient
  rw [dite_eq_left h]
  exact (auxiliaryLiftFirst_smallCoefficient_has_planarValue U hn W hc center D hr hdiam hcenter
    h.choose h.choose_spec t β hβ L hL R hR).choose_spec.2 M hM

/-- A small pattern with no planar continuation receives zero. -/
theorem auxiliaryLiftFirstSmallCoefficient_eq_zero_of_no_continuation
    (h : ¬ ∃ φ : PlanarFootprintReference, (T : Set _) ⊆ φ.tiling) :
    auxiliaryLiftFirstSmallCoefficient U hn W hc center D hr hdiam hcenter t β hβ L hL R hR = 0 := by
  have hn' : ¬ ∃ M : HoneycombTorusMatching (diagonalLattice n a b), W ⊆ canonicalMatchingTiles M := by
    rintro ⟨M, hM⟩
    obtain ⟨φ, hφ, _⟩ := auxiliaryLiftFirst_smallCoefficient_has_planarValue U hn W hc center D hr
      hdiam hcenter M hM t β hβ L hL R hR
    exact h ⟨φ, hφ⟩
  simp only [auxiliaryLiftFirstSmallCoefficient, dite_eq_right hn', dite_eq_right h]

end SmallCoefficient

end
end TiltedIsing.Impl.RG
