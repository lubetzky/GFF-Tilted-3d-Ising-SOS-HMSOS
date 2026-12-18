-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.InterfaceRgLiftFirstAuxiliaryPlanarFinalGroups
public import TiltedIsing.Impl.RG.InterfaceRgLiftFirstAuxiliaryCoefficientAgreement

/-! # Planar and all-period coefficients of the common embedded pattern -/

@[expose] public section
namespace TiltedIsing.Impl.RG

open Set TiltedIsing.Impl.Interface TiltedIsing.Impl.Ising TiltedIsing.Impl.Lozenge
open scoped Classical
noncomputable section

private theorem tileImage_eq_mapCast {A B : InterfaceMatchingSector} (h : A = B)
    (X : Finset (PeriodicTile A.n A.Θ₁ A.Θ₂)) :
    X.map (Equiv.cast (congrArg (fun D : InterfaceMatchingSector =>
      PeriodicTile D.n D.Θ₁ D.Θ₂) h)).toEmbedding =
      cast (congrArg (fun D : InterfaceMatchingSector => Finset (PeriodicTile D.n D.Θ₁ D.Θ₂)) h) X := by
  subst B
  exact Finset.map_refl

variable {C₀ : ℕ} (U : InterfacePerturbation C₀) {n a b : ℕ+}
variable (hn : 3 ≤ (n : ℕ)) (M : HoneycombTorusMatching (diagonalLattice n a b))
variable (P : TorusPartialMatching (diagonalLattice n a b)) (root : P.liftSupport)
variable (φ : PlanarFootprintReference) (T : Finset (HexVertex × HexVertex))

local notation "S₀" => interfaceMatchingSectorOf n a b hn M
local notation "s₀" => U.sectorEquiv.symm S₀
local notation "π" => projectPeriodicTile n a b

-- Statement (the proof of Lemma 3.32 [`lem:interface-perturbed-anchored-lifting`]; Step 4 of the proof of Proposition 4.15 [`st:interface-completion-canonical`]).
-- An embedded lift is first compared on a containing active reference.
-- The torus coefficient of the exact pattern then agrees on every
-- other containing matching, with no restriction on its physical periods.
theorem auxiliaryLiftFirst_planarCoefficient_eq_on_matching_of_activeReference
    (hP : ((quotientHoneycomb _).induce P.support).Connected)
    (hM : P.ContainedIn (honeycombTorusMatchingEquiv n a b hn M))
    (ht : P.componentStabilizer root = ⊥)
    (hT : (triangleSupport T : Set HexVertex) = P.liftComponent root)
    (hTiles : (T : Set _) ⊆ φ.tiling)
    (hmatch : T.image π ⊆ canonicalMatchingTiles M)
    (hinj : Set.InjOn π (T : Set _))
    (hφ : ∀ c, MeetsW (P.liftComponent root) c → φ.spin c = auxiliaryReference S₀ c)
    (hQ : P.support = periodicPatternSupport n a b (T.image π))
    (active : AuxiliarySectorVerticalActive S₀)
    (t β : ℝ) (hβ : 2 * (C₀ : ℝ) ≤ interfaceHistoryBudget β)
    (L : ℕ) (hL : 2 ≤ L) (R : ℝ) (hR : 2 ≤ R)
    (N : HoneycombTorusMatching (diagonalLattice n a b))
    (hN : T.image π ⊆ canonicalMatchingTiles N) :
    auxiliaryLiftFirstPlanarCoefficient U φ T t β L R =
      auxiliaryLiftFirstCoefficientOnTorus U hn N t β L hL R hR (T.image π) := by
  have hc : ((honeycombTorus n a b).induce
      (periodicPatternSupport n a b (T.image π) : Set _)).Connected := by
    rw [← hQ]
    exact hP
  rw [← auxiliaryLiftFirstCoefficientOnTorus_eq_of_commonWindow U hn M N t β hβ L hL R hR
    (T.image π) hmatch hN hc]
  have hp := auxiliaryLiftFirst_planarCoefficient_eq_activeTile U hn M P root φ T
    hP hM ht hT hTiles hmatch hinj hφ hQ active t β L hL R hR
  let h := (U.sectorEquiv.apply_symm_apply S₀).symm
  have ha : AuxiliarySectorVerticalActive (U.sectorEquiv s₀) := h ▸ active
  have sub : cast (congrArg (fun D : InterfaceMatchingSector =>
      Finset (PeriodicTile D.n D.Θ₁ D.Θ₂)) h) (T.image π) ⊆
        canonicalMatchingTiles (U.sectorEquiv s₀).matching := by
    have lift {A B : InterfaceMatchingSector} (h : A = B)
        (X : Finset (PeriodicTile A.n A.Θ₁ A.Θ₂)) (hX : X ⊆ canonicalMatchingTiles A.matching) :
        cast (congrArg (fun D : InterfaceMatchingSector => Finset (PeriodicTile D.n D.Θ₁ D.Θ₂)) h) X ⊆
          canonicalMatchingTiles B.matching := by
      subst B
      exact hX
    exact lift h (T.image π) hmatch
  unfold auxiliaryLiftFirstCoefficientOnTorus
  dsimp only
  rw [ite_eq_left ha]
  let X : Finset (PeriodicTile (InterfaceMatchingSector.n S₀) (InterfaceMatchingSector.Θ₁ S₀) (InterfaceMatchingSector.Θ₂ S₀)) := T.image π
  let w (A : Finset (PeriodicTile (U.sectorEquiv s₀).n (U.sectorEquiv s₀).Θ₁
      (U.sectorEquiv s₀).Θ₂)) := ∑' B, auxiliaryLiftFirstTileSummandWeight U s₀ t β L hL R hR A B
  exact hp.trans ((auxiliaryLiftFirstActiveTileCoefficient_eq_tileSummandSum U s₀ t β L hL R hR _ sub).trans
    (congrArg w (tileImage_eq_mapCast h X).symm))

end
end TiltedIsing.Impl.RG
