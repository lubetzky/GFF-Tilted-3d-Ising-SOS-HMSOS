-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.InterfaceRgLiftFirstAuxiliaryReferenceOnly
public import TiltedIsing.Impl.RG.InterfaceRgAdmissibleSectorReferenceAgreement

/-! # Matching independence of the revised torus coefficient on contained patterns -/

@[expose] public section
namespace TiltedIsing.Impl.RG

open Set TiltedIsing.Impl.Interface TiltedIsing.Impl.Interface.MarkedGas TiltedIsing.Impl.Lozenge
open scoped Classical
noncomputable section

private abbrev TileOf (S : InterfaceMatchingSector) := PeriodicTile S.n S.Θ₁ S.Θ₂

private abbrev tileCast {A B : InterfaceMatchingSector} (h : A = B) : TileOf A ↪ TileOf B :=
  (Equiv.cast (congrArg TileOf h)).toEmbedding

variable {C₀ : ℕ} (U : InterfacePerturbation C₀)
variable {n a b : ℕ+} (hn : 3 ≤ (n : ℕ))

/-- The revised signed coefficient in fixed torus coordinates on a chosen
matching. A frozen vertical sector has only reference marks. -/
def auxiliaryLiftFirstCoefficientOnTorus
    (M : HoneycombTorusMatching (diagonalLattice n a b)) (t β : ℝ) (L : ℕ) (hL : 2 ≤ L)
    (R : ℝ) (hR : 2 ≤ R) (P : Finset (PeriodicTile n a b)) : ℝ :=
  let S := interfaceMatchingSectorOf n a b hn M
  let s := U.sectorEquiv.symm S
  let Q := P.map ((Equiv.cast (congrArg (fun T : InterfaceMatchingSector =>
    PeriodicTile T.n T.Θ₁ T.Θ₂) (U.sectorEquiv.apply_symm_apply S).symm)).toEmbedding)
  if AuxiliarySectorVerticalActive (U.sectorEquiv s) then
    ∑' B, auxiliaryLiftFirstTileSummandWeight U s t β L hL R hR Q B
  else
    auxiliaryReferenceCoefficientOnTorus U hn M t P

private theorem reference_coords_eq_map
    (M : HoneycombTorusMatching (diagonalLattice n a b)) (P : Finset (PeriodicTile n a b)) :
    (referenceWindowCoordinates U hn M).symm P =
      P.map (tileCast (U.sectorEquiv.apply_symm_apply (interfaceMatchingSectorOf n a b hn M)).symm) := by
  let S := interfaceMatchingSectorOf n a b hn M
  have he (A : InterfaceMatchingSector) (h : S = A) :
      cast (congrArg (fun T : InterfaceMatchingSector => Finset (TileOf T)) h) P =
        P.map (tileCast h) := by
    subst A
    exact Finset.map_refl.symm
  exact he _ (U.sectorEquiv.apply_symm_apply S).symm

private theorem reference_reduction_rebase (s : U.family.Sector)
    (S : InterfaceMatchingSector) (hS : U.sectorEquiv s = S)
    (active : AuxiliarySectorVerticalActive (U.sectorEquiv s))
    (t β : ℝ) (hβ : 2 * (C₀ : ℝ) ≤ interfaceHistoryBudget β)
    (L : ℕ) (hL : 2 ≤ L) (R : ℝ) (hR : 2 ≤ R)
    (N : HoneycombTorusMatching (diagonalLattice S.n S.Θ₁ S.Θ₂))
    (hz : lozengeCount S.n S.Θ₁ S.Θ₂ N 2 = 0)
    (P : Finset (TileOf S)) (hP : P ⊆ canonicalMatchingTiles N) :
    let Q := P.map (tileCast hS.symm)
    (∑' B, auxiliaryLiftFirstTileSummandWeight U s t β L hL R hR Q B) =
      auxiliaryReferenceTileCoefficient U s t Q := by
  subst S
  have hQ : P.map (tileCast (rfl : U.sectorEquiv s = U.sectorEquiv s)) = P := Finset.map_refl
  dsimp only
  rw [hQ, auxiliaryReferenceTileCoefficient_eq_groupSum]
  obtain ⟨e, he⟩ := auxiliaryLiftFirstTileSummand_equiv_reference_of_noVertical U s t β hβ L hL R hR
    active N hz P hP
  let w := auxiliaryLiftFirstTileSummandWeight U s t β L hL R hR P
  rw [← e.tsum_eq w]
  let A := {g : AuxiliaryReferenceMark U s →₀ ℕ // IsGroup (AuxiliaryReferenceMarkOverlap U s) g}
  let C := {a : A // auxiliaryReferenceGasTiles U s a.val = P}
  let D := {g : AuxiliaryReferenceMark U s →₀ ℕ //
    IsGroup (AuxiliaryReferenceMarkOverlap U s) g ∧ auxiliaryReferenceGasTiles U s g = P}
  let reindex : D ≃ C :=
    { toFun := fun g => ⟨⟨g.val, g.property.1⟩, g.property.2⟩
      invFun := fun g => ⟨g.val.val, g.val.property, g.property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  exact (tsum_congr he).trans
    (reindex.tsum_eq (fun g => auxiliaryReferenceConfigWeight U s t g.val.val))

private theorem auxiliaryLiftFirstCoefficientOnTorus_eq_reference
    (M N : HoneycombTorusMatching (diagonalLattice n a b))
    (hz : lozengeCount n a b N 2 = 0)
    (t β : ℝ) (hβ : 2 * (C₀ : ℝ) ≤ interfaceHistoryBudget β)
    (L : ℕ) (hL : 2 ≤ L) (R : ℝ) (hR : 2 ≤ R)
    (P : Finset (PeriodicTile n a b)) (hP : P ⊆ canonicalMatchingTiles N) :
    auxiliaryLiftFirstCoefficientOnTorus U hn M t β L hL R hR P =
      auxiliaryReferenceCoefficientOnTorus U hn M t P := by
  let S := interfaceMatchingSectorOf n a b hn M
  let s := U.sectorEquiv.symm S
  have hS : U.sectorEquiv s = S := U.sectorEquiv.apply_symm_apply S
  unfold auxiliaryLiftFirstCoefficientOnTorus
  dsimp only
  by_cases active : AuxiliarySectorVerticalActive (U.sectorEquiv s)
  · rw [ite_eq_left active, auxiliaryReferenceCoefficientOnTorus, reference_coords_eq_map]
    exact reference_reduction_rebase U s S hS active t β hβ L hL R hR N hz P hP
  · exact ite_eq_right active

-- Statement (Step 4 of the proof of Proposition 4.15 [`st:interface-completion-canonical`]). The two matchings contain the same
-- connected torus pattern. The threshold absorbs the size of a reference
-- mark. The exact final-overlap-group coefficient agrees for all periods,
-- including both frozen-vertical cases.
theorem auxiliaryLiftFirstCoefficientOnTorus_eq_of_commonWindow
    (M N : HoneycombTorusMatching (diagonalLattice n a b))
    (t β : ℝ) (hβ : 2 * (C₀ : ℝ) ≤ interfaceHistoryBudget β)
    (L : ℕ) (hL : 2 ≤ L) (R : ℝ) (hR : 2 ≤ R)
    (P : Finset (PeriodicTile n a b))
    (hM : P ⊆ canonicalMatchingTiles M) (hN : P ⊆ canonicalMatchingTiles N)
    (hc : ((honeycombTorus n a b).induce (periodicPatternSupport n a b P : Set _)).Connected) :
    auxiliaryLiftFirstCoefficientOnTorus U hn M t β L hL R hR P =
      auxiliaryLiftFirstCoefficientOnTorus U hn N t β L hL R hR P := by
  let s (A : HoneycombTorusMatching (diagonalLattice n a b)) :=
    U.sectorEquiv.symm (interfaceMatchingSectorOf n a b hn A)
  have frozen (A : HoneycombTorusMatching (diagonalLattice n a b))
      (h : ¬ AuxiliarySectorVerticalActive (U.sectorEquiv (s A))) :
      lozengeCount n a b A 2 = 0 := by
    apply Nat.eq_zero_of_not_pos
    intro hp
    let S := interfaceMatchingSectorOf n a b hn A
    have hs : AuxiliarySectorVerticalActive S := hp
    exact h ((U.sectorEquiv.apply_symm_apply S).symm ▸ hs)
  by_cases aM : AuxiliarySectorVerticalActive (U.sectorEquiv (s M))
  · by_cases aN : AuxiliarySectorVerticalActive (U.sectorEquiv (s N))
    · unfold auxiliaryLiftFirstCoefficientOnTorus
      dsimp only
      rw [ite_eq_left aM, ite_eq_left aN]
      exact (auxiliaryLiftFirstTileSummand_sums_eq_of_active U hn M N t β L hL R hR P hM hN hc aM aN).1
    · rw [auxiliaryLiftFirstCoefficientOnTorus_eq_reference U hn M N (frozen N aN) t β hβ L hL R hR P hN,
        auxiliaryLiftFirstCoefficientOnTorus_eq_reference U hn N N (frozen N aN) t β hβ L hL R hR P hN]
      exact auxiliaryReferenceCoefficientOnTorus_eq_of_commonWindow U hn M N P hM hN hc t
  · rw [auxiliaryLiftFirstCoefficientOnTorus_eq_reference U hn M M (frozen M aM) t β hβ L hL R hR P hM,
      auxiliaryLiftFirstCoefficientOnTorus_eq_reference U hn N M (frozen M aM) t β hβ L hL R hR P hM]
    exact auxiliaryReferenceCoefficientOnTorus_eq_of_commonWindow U hn M N P hM hN hc t

end
end TiltedIsing.Impl.RG
