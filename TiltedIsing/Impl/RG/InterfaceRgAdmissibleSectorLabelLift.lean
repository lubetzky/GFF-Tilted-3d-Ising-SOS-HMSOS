-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Interface.ContactTranslation
public import TiltedIsing.Impl.RG.InterfaceRgAdmissibleSectorMarkConnectivity
import TiltedIsing.Impl.RG.CanonicalMatchingSupport

/-! # Anchored contact carriers on the common diagonal torus -/

@[expose] public section

namespace TiltedIsing.Impl.RG

open TiltedIsing.Impl.Interface TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Tetris
open scoped Classical

noncomputable section

private def quotientCarrierTriangles (Λ : AddSubgroup HexCoord) (A : Set Bond) :
    Set (QuotientHexVertex Λ) :=
  quotientHex Λ '' {v | ∃ b ∈ A, v ∈ projectedPlaquetteTriangles b}

private theorem quotientCarrierTriangles_translate (Λ : AddSubgroup HexCoord)
    (A : Set Bond) (d : Cube) (hd : diagProj d ∈ Λ) :
    quotientCarrierTriangles Λ (interfaceTranslateBondSet d A) =
      quotientCarrierTriangles Λ A := by
  ext q
  constructor
  · rintro ⟨_, ⟨_, ⟨b, hb, rfl⟩, hv⟩, rfl⟩
    change _ ∈ (projectedPlaquetteTriangles (interfaceTranslateBond d b) : Set HexVertex) at hv
    rw [projectedPlaquetteTriangles_translateBond] at hv
    obtain ⟨v, hv, rfl⟩ := hv
    exact ⟨v, ⟨b, hb, hv⟩, (quotientHex_translate_period hd v).symm⟩
  · rintro ⟨v, ⟨b, hb, hv⟩, rfl⟩
    refine ⟨translateHex (diagProj d) v, ⟨interfaceTranslateBond d b, ⟨b, hb, rfl⟩, ?_⟩,
      quotientHex_translate_period hd v⟩
    change _ ∈ (projectedPlaquetteTriangles (interfaceTranslateBond d b) : Set HexVertex)
    rw [projectedPlaquetteTriangles_translateBond]
    exact ⟨v, hv, rfl⟩

/-- The anchored offset projects to the specified period of the diagonal torus. -/
theorem diagProj_anchoredPeriodTranslation {Λ : AddSubgroup HexCoord}
    (M : PeriodicHoneycombMatching Λ) (p : HexCoord) (height : ℤ) (d : Λ) :
    diagProj (interfaceAnchoredPeriodTranslation M p height d) = d.val := by
  unfold interfaceAnchoredPeriodTranslation matchingFaceCube
  change diagonalProjection (_ - _) = _
  simp only [map_sub, map_add]
  change diagProj (matchingCube p height) + _ + diagProj (matchingPeriodHom M d) -
    (diagProj (matchingCube p (matchingHeight M p)) + _) = d.val
  have hc (h : ℤ) : diagProj (matchingCube p h) = p := by
    ext <;> simp [matchingCube, diagProj]
  have hp : diagProj (matchingPeriodHom M d) = d.val := matchingPeriodHom_projection M d
  rw [hc, hc, hp]
  abel

/-- The actual anchored label bijection preserves the projected triangle carrier
on the diagonal torus, even when the two period maps differ away from the
stabilizer of the window (the proof of Lemma 3.32 [`lem:interface-perturbed-anchored-lifting`]). -/
theorem auxiliaryLabelLift_quotientCarrier_eq {C₀ : ℕ} (U : InterfacePerturbation C₀)
    {n a b : ℕ+} (hn : 3 ≤ (n : ℕ))
    (M N : HoneycombTorusMatching (diagonalLattice n a b))
    (P : TorusPartialMatching (diagonalLattice n a b))
    (hconn : ((quotientHoneycomb (diagonalLattice n a b)).induce P.support).Connected)
    (hM : P.ContainedIn (honeycombTorusMatchingEquiv n a b hn M))
    (hN : P.ContainedIn (honeycombTorusMatchingEquiv n a b hn N))
    (root : P.liftSupport) (height : ℤ)
    (x : InterfaceLabelsOverPattern U.family
      (U.sectorEquiv.symm (interfaceMatchingSectorOf n a b hn M))
      (U.projectedCarrier (some (U.sectorEquiv.symm (interfaceMatchingSectorOf n a b hn M))))
      P root) :
    let y := U.labelLift n a b hn M N P hconn hM hN root height x
    quotientHex (diagonalLattice n a b) ''
      U.projectedCarrier (some (U.sectorEquiv.symm (interfaceMatchingSectorOf n a b hn N))) y.val =
    quotientHex (diagonalLattice n a b) ''
      U.projectedCarrier (some (U.sectorEquiv.symm (interfaceMatchingSectorOf n a b hn M))) x.val := by
  intro y
  let Λ := diagonalLattice n a b
  let carrier := interfaceLiftedCarrierOf U.family U.sectorEquiv U.auxiliaryPlaquetteEquiv
  let lifted := interfaceAnchoredLiftedLabelCarrier U.family U.sectorEquiv U.auxiliaryPlaquetteEquiv
  let sect (A : HoneycombTorusMatching Λ) := U.sectorEquiv.symm (interfaceMatchingSectorOf n a b hn A)
  have hquot (A : HoneycombTorusMatching Λ)
      (z : InterfaceLabelsOverPattern U.family (sect A) (U.projectedCarrier (some (sect A))) P root) :
      quotientCarrierTriangles Λ (lifted n a b hn A P root height z) =
        quotientHex Λ '' U.projectedCarrier (some (sect A)) z.val := by
    change quotientCarrierTriangles Λ (interfaceTranslateBondSet
      (interfaceAnchoredPeriodTranslation (honeycombTorusMatchingEquiv n a b hn A)
        root.val.1 height (Classical.choose z.property)) (carrier (some (sect A)) z.val)) = _
    rw [quotientCarrierTriangles_translate]
    · rfl
    · rw [diagProj_anchoredPeriodTranslation]
      exact (Classical.choose z.property).property
  obtain ⟨d, hd, _⟩ := U.labelLift_carrier n a b hn M N P hconn hM hN root height x
  have hd' : diagProj (matchingPeriodHom (honeycombTorusMatchingEquiv n a b hn M) d.val) ∈ Λ := by
    change diagonalProjection (matchingPeriodHom (honeycombTorusMatchingEquiv n a b hn M) d.val) ∈ _
    rw [matchingPeriodHom_projection]
    exact d.val.property
  have he := congrArg (quotientCarrierTriangles Λ) hd
  rw [quotientCarrierTriangles_translate _ _ _ hd'] at he
  exact (hquot N y).symm.trans (he.trans (hquot M x))

/-- The projected contact closure on an actual matching, read in the
coordinates of the common diagonal torus. -/
def auxiliaryLabelClosureTiles {C₀ : ℕ} (U : InterfacePerturbation C₀)
    {n a b : ℕ+} (hn : 3 ≤ (n : ℕ)) (M : HoneycombTorusMatching (diagonalLattice n a b))
    (x : U.family.Label (some (U.sectorEquiv.symm (interfaceMatchingSectorOf n a b hn M)))) :
    Finset (PeriodicTile n a b) :=
  let S := interfaceMatchingSectorOf n a b hn M
  let s := U.sectorEquiv.symm S
  let types (R : InterfaceMatchingSector) := Finset (PeriodicTile R.n R.Θ₁ R.Θ₂)
  let Q : types (U.sectorEquiv s) :=
    (interfaceContactClosurePattern U (some s)
      (interfacePerturbedContactFaces U s (auxiliaryReference (U.sectorEquiv s))) x).map
      (auxiliaryContactReferenceTile U s)
  let e : U.sectorEquiv s = S := U.sectorEquiv.apply_symm_apply S
  let h : types (U.sectorEquiv s) = types S := congrArg types e
  show types S from cast h Q

private theorem coveredCarrier_cast {S S' : InterfaceMatchingSector} (e : S = S')
    (C : Set HexVertex) (Q : Finset (PeriodicTile S.n S.Θ₁ S.Θ₂)) :
    (quotientHex (diagonalLattice S.n S.Θ₁ S.Θ₂) '' C ⊆
        (periodicPatternSupport S.n S.Θ₁ S.Θ₂ Q : Set _)) →
      (quotientHex (diagonalLattice S'.n S'.Θ₁ S'.Θ₂) '' C ⊆
        (periodicPatternSupport S'.n S'.Θ₁ S'.Θ₂
          (cast (congrArg (fun R : InterfaceMatchingSector => Finset (PeriodicTile R.n R.Θ₁ R.Θ₂)) e)
            Q) : Set _)) := by
  cases e
  exact id

/-- Every projected carrier triangle lies in the actual closure,
in the shared quotient tile coordinates. -/
theorem auxiliaryLabelClosureTiles_covers_carrier {C₀ : ℕ} (U : InterfacePerturbation C₀)
    {n a b : ℕ+} (hn : 3 ≤ (n : ℕ)) (M : HoneycombTorusMatching (diagonalLattice n a b))
    (x : U.family.Label (some (U.sectorEquiv.symm (interfaceMatchingSectorOf n a b hn M)))) :
    let s := U.sectorEquiv.symm (interfaceMatchingSectorOf n a b hn M)
    quotientHex (diagonalLattice n a b) '' U.projectedCarrier (some s) x ⊆
      (periodicPatternSupport n a b (auxiliaryLabelClosureTiles U hn M x) : Set _) := by
  intro s
  let S := interfaceMatchingSectorOf n a b hn M
  let C := U.projectedCarrier (some s) x
  let F (R : InterfaceMatchingSector) := Finset (PeriodicTile R.n R.Θ₁ R.Θ₂)
  let Q : F (U.sectorEquiv s) :=
    (interfaceContactClosurePattern U (some s)
      (interfacePerturbedContactFaces U s (auxiliaryReference (U.sectorEquiv s))) x).map
      (auxiliaryContactReferenceTile U s)
  let h : U.sectorEquiv s = S := U.sectorEquiv.apply_symm_apply S
  have hQ : quotientHex (diagonalLattice (U.sectorEquiv s).n (U.sectorEquiv s).Θ₁
      (U.sectorEquiv s).Θ₂) '' C ⊆
      (periodicPatternSupport (U.sectorEquiv s).n (U.sectorEquiv s).Θ₁ (U.sectorEquiv s).Θ₂ Q : Set _) :=
    auxiliaryReferenceLabelClosure_covers_carrier U s x
  change quotientHex (diagonalLattice S.n S.Θ₁ S.Θ₂) '' C ⊆
    (periodicPatternSupport S.n S.Θ₁ S.Θ₂ (cast (congrArg F h) Q) : Set _)
  exact coveredCarrier_cast h C Q hQ

/-- An anchored label whose projected carrier lies in a common window
has the same actual reference-closure tiles after the source label lift. -/
theorem auxiliaryLabelLift_closureTiles_eq {C₀ : ℕ} (U : InterfacePerturbation C₀)
    {n a b : ℕ+} (hn : 3 ≤ (n : ℕ))
    (M N : HoneycombTorusMatching (diagonalLattice n a b))
    (P : TorusPartialMatching (diagonalLattice n a b))
    (hconn : ((quotientHoneycomb (diagonalLattice n a b)).induce P.support).Connected)
    (hM : P.ContainedIn (honeycombTorusMatchingEquiv n a b hn M))
    (hN : P.ContainedIn (honeycombTorusMatchingEquiv n a b hn N))
    (root : P.liftSupport) (height : ℤ)
    (W : Finset (PeriodicTile n a b))
    (hWM : W ⊆ canonicalMatchingTiles M) (hWN : W ⊆ canonicalMatchingTiles N)
    (x : InterfaceLabelsOverPattern U.family
      (U.sectorEquiv.symm (interfaceMatchingSectorOf n a b hn M))
      (U.projectedCarrier (some (U.sectorEquiv.symm (interfaceMatchingSectorOf n a b hn M))))
      P root)
    (hW : P.support ⊆ (periodicPatternSupport n a b W : Set _)) :
    let y := U.labelLift n a b hn M N P hconn hM hN root height x
    auxiliaryLabelClosureTiles U hn N y.val = auxiliaryLabelClosureTiles U hn M x.val := by
  intro y
  let Λ := diagonalLattice n a b
  let sect (A : HoneycombTorusMatching Λ) := U.sectorEquiv.symm (interfaceMatchingSectorOf n a b hn A)
  have hquot := auxiliaryLabelLift_quotientCarrier_eq U hn M N P hconn hM hN root height x
  change quotientHex Λ '' U.projectedCarrier (some (sect N)) y.val =
    quotientHex Λ '' U.projectedCarrier (some (sect M)) x.val at hquot
  have hsub : quotientHex Λ '' U.projectedCarrier (some (sect M)) x.val ⊆
      (periodicPatternSupport n a b W : Set _) := by
    obtain ⟨d, hd⟩ := x.property
    rintro _ ⟨v, hv, rfl⟩
    obtain ⟨hm, _⟩ := hd (show translateHex d.val v ∈ _ from ⟨v, hv, rfl⟩)
    apply hW
    change quotientHex Λ (translateHex d.val v) ∈ P.support at hm
    rwa [quotientHex_translate_period d.property] at hm
  have filterEq (A : HoneycombTorusMatching Λ)
      (z : U.family.Label (some (sect A))) (hA : W ⊆ canonicalMatchingTiles A)
      (hz : quotientHex Λ '' U.projectedCarrier (some (sect A)) z ⊆
        (periodicPatternSupport n a b W : Set _)) :
      auxiliaryLabelClosureTiles U hn A z =
        W.filter (fun q => ∃ v ∈ quotientHex Λ '' U.projectedCarrier (some (sect A)) z,
          v ∈ periodicTileEdge n a b q) := by
    let S := interfaceMatchingSectorOf n a b hn A
    let s := sect A
    let C := U.projectedCarrier (some s) z
    let types (R : InterfaceMatchingSector) := Finset (PeriodicTile R.n R.Θ₁ R.Θ₂)
    have transport (R : InterfaceMatchingSector) (e : R = S) (Q : types R)
        (hQ : ∀ B : types R, B ⊆ canonicalMatchingTiles R.matching →
          quotientHex (diagonalLattice R.n R.Θ₁ R.Θ₂) '' C ⊆
            (periodicPatternSupport R.n R.Θ₁ R.Θ₂ B : Set _) →
          Q = B.filter (fun q => ∃ v ∈ quotientHex (diagonalLattice R.n R.Θ₁ R.Θ₂) '' C,
            v ∈ periodicTileEdge R.n R.Θ₁ R.Θ₂ q)) :
        cast (congrArg types e) Q =
          W.filter (fun q => ∃ v ∈ quotientHex Λ '' C, v ∈ periodicTileEdge n a b q) := by
      subst R
      exact hQ W hA hz
    exact transport (U.sectorEquiv s) (U.sectorEquiv.apply_symm_apply S) _
      (fun B hB hC => auxiliaryReferenceLabelClosure_eq_filter U s z B hB hC)
  rw [filterEq M x.val hWM hsub, filterEq N y.val hWN (hquot.symm ▸ hsub), hquot]

end
end TiltedIsing.Impl.RG
