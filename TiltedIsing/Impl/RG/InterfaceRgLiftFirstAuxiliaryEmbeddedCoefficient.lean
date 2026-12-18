-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.InterfaceRgLiftFirstAuxiliaryPlanarFrozenCoefficient

/-! # The coefficient on an embedded lift of a contained torus pattern -/

@[expose] public section
namespace TiltedIsing.Impl.RG

open Set TiltedIsing.Impl.Interface TiltedIsing.Impl.Ising TiltedIsing.Impl.Lozenge
open TiltedIsing.Impl.Ising.ContourTransferRegion
open scoped Classical
noncomputable section

variable {C₀ : ℕ} (U : InterfacePerturbation C₀) {n a b : ℕ+}
variable (hn : 3 ≤ (n : ℕ)) (M : HoneycombTorusMatching (diagonalLattice n a b))
variable (P : TorusPartialMatching (diagonalLattice n a b)) (root : P.liftSupport)
variable (T : Finset (HexVertex × HexVertex))

local notation "S₀" => interfaceMatchingSectorOf n a b hn M
local notation "π" => projectPeriodicTile n a b

-- Statement (the proof of Lemma 3.32 [`lem:interface-perturbed-anchored-lifting`]; Step 4 of the proof of Proposition 4.15 [`st:interface-completion-canonical`]).
-- The same exact coefficient is recovered on the embedded planar sheet
-- and every containing torus matching, in active and frozen sectors.
theorem auxiliaryLiftFirst_planarCoefficient_eq_on_matching
    (φ : PlanarFootprintReference)
    (hP : ((quotientHoneycomb _).induce P.support).Connected)
    (hM : P.ContainedIn (honeycombTorusMatchingEquiv n a b hn M))
    (ht : P.componentStabilizer root = ⊥)
    (hT : (triangleSupport T : Set HexVertex) = P.liftComponent root)
    (hTiles : (T : Set _) ⊆ φ.tiling)
    (hmatch : T.image π ⊆ canonicalMatchingTiles M)
    (hinj : Set.InjOn π (T : Set _))
    (hφ : ∀ c, MeetsW (P.liftComponent root) c → φ.spin c = auxiliaryReference S₀ c)
    (hQ : P.support = periodicPatternSupport n a b (T.image π))
    (t β : ℝ) (hβ : 2 * (C₀ : ℝ) ≤ interfaceHistoryBudget β)
    (L : ℕ) (hL : 2 ≤ L) (R : ℝ) (hR : 2 ≤ R)
    (N : HoneycombTorusMatching (diagonalLattice n a b))
    (hN : T.image π ⊆ canonicalMatchingTiles N) :
    auxiliaryLiftFirstPlanarCoefficient U φ T t β L R =
      auxiliaryLiftFirstCoefficientOnTorus U hn N t β L hL R hR (T.image π) := by
  by_cases active : AuxiliarySectorVerticalActive S₀
  · exact auxiliaryLiftFirst_planarCoefficient_eq_on_matching_of_activeReference U hn M P root φ T
      hP hM ht hT hTiles hmatch hinj hφ hQ active t β hβ L hL R hR N hN
  · have hz : lozengeCount n a b M 2 = 0 := Nat.eq_zero_of_not_pos active
    exact auxiliaryLiftFirst_planarCoefficient_eq_on_matching_of_frozenReference U hn M P root φ T
      hP hM ht hT (fun e he => φ.isPerfectMatching.1 e (hTiles he)) hmatch hinj hφ hQ hz
      t β hβ L hL R hR N hN

/-- A proper continuation agreeing with the lifted torus spins also
contains every ordered tile of the embedded matching patch. -/
theorem auxiliaryLiftFirst_exists_planarReference_containing_embeddedTiles
    (ht : P.componentStabilizer root = ⊥)
    (hT : (triangleSupport T : Set HexVertex) = P.liftComponent root)
    (hedge : ∀ e ∈ T, honeycomb.Adj e.1 e.2)
    (hBlack : ∀ e ∈ T, e.1.2 = true)
    (hmatch : T.image π ⊆ canonicalMatchingTiles M) :
    ∃ φ : PlanarFootprintReference,
      (T : Set _) ⊆ φ.tiling ∧
      ∀ c, MeetsW (P.liftComponent root) c → φ.spin c = auxiliaryReference S₀ c := by
  obtain ⟨φ, hφ⟩ := auxiliaryLiftFirst_exists_planarReference_on_component S₀ P root ht
  refine ⟨φ, ?_, hφ⟩
  intro e he
  let m := (S₀).planeMatching
  have hor : m.val e.1 = edgeOrientation e.1 e.2 := by
    have h := (canonicalMatchingTiles_spec M (π e) (hmatch (Finset.mem_image_of_mem _ he))).2
    change M.orientation (quotientHex (diagonalLattice n a b) e.1) = edgeOrientation e.1 e.2
    simpa only [projectPeriodicTile, hBlack e he, if_true] using h.symm
  have hv : e.1 = blackVertex e.1.1 := Prod.ext rfl (hBlack e he)
  let c := matchingFaceCube m e.1.1
  let i := m.val (blackVertex e.1.1)
  have heq : plaquetteEdge c i = e := by
    rw [matchingFaceCube_edge]
    exact Prod.ext hv.symm (by
      rw [← hv]
      exact (periodicMatching_mate_of_edge m (hedge e he) hor).1)
  have hface : IsWBond (P.liftComponent root) (c, i) := by
    intro v hv
    rw [mem_projectedPlaquetteTriangles_iff, heq] at hv
    rw [← hT]
    exact (mem_triangleSupport_iff _ _).mpr ⟨e, he, hv⟩
  obtain ⟨h₁, h₂⟩ := meetsW_of_face hface
  have hc : IsSurfacePlaquette (auxiliaryReference S₀) c i := matchingFaceCube_surface m e.1.1
  have hf : IsSurfacePlaquette φ.spin c i :=
    ⟨(hφ _ h₁).trans hc.1, (hφ _ h₂).trans hc.2⟩
  exact ⟨⟨(c, i), hf⟩, heq⟩

end
end TiltedIsing.Impl.RG
