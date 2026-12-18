-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Ising.IsingAdmissiblePerturbationNorm
public import TiltedIsing.Impl.Ising.ContourKernelLocalityCovariance

import Mathlib.Tactic

/-!
# Translation covariance of the effective Ising contact labels

`def:interface-perturbation` asks the contact data to be "translation covariant"
(Definition 3.27 [`def:interface-perturbation`]). For the ordered contour clusters of
`prop:ising-admissible-perturbation` (the proof of Proposition 6.24 [`prop:ising-admissible-perturbation`]) a cube translation acts contour by contour:
on the plane by translating the zero-end filling, on `ℤ³/Γ_M` by the fixed quotient translation.
Incompatibility, masses and hence `φᵀ/k!` are preserved, and the closed edge-neighbourhood carrier
translates with the cluster.
-/

@[expose] public section

namespace TiltedIsing.Impl.Ising

open TiltedIsing.Impl.Interface
open TiltedIsing.Impl.Ising.MatchingCylinder
open TiltedIsing.Impl.Lozenge
open TiltedIsing.Impl.Tetris
open TiltedIsing.Impl.RGExternalDraft

noncomputable section

/-! ### Matching-cylinder clusters -/

theorem periodicContourTranslate_val {n Θ₁ Θ₂ : ℕ+}
    (M : HoneycombTorusMatching (diagonalLattice n Θ₁ Θ₂)) (v : Cube)
    (γ : MatchingSectorContour n Θ₁ Θ₂ M) :
    (periodicContourTranslate M v γ).1 =
      γ.1.map (matchingSectorPlaquetteTranslation M v).toEmbedding :=
  rfl

theorem periodicContourTranslate_zero {n Θ₁ Θ₂ : ℕ+}
    (M : HoneycombTorusMatching (diagonalLattice n Θ₁ Θ₂))
    (γ : MatchingSectorContour n Θ₁ Θ₂ M) :
    periodicContourTranslate M 0 γ = γ := by
  apply Subtype.ext
  rw [periodicContourTranslate_val]
  have h : (matchingSectorPlaquetteTranslation M 0).toEmbedding =
      Function.Embedding.refl _ := by
    apply Function.Embedding.ext
    intro p
    apply Prod.ext
    · change p.1 + QuotientAddGroup.mk 0 = p.1
      simp
    · rfl
  rw [h, Finset.map_refl]

theorem periodicContourTranslate_add {n Θ₁ Θ₂ : ℕ+}
    (M : HoneycombTorusMatching (diagonalLattice n Θ₁ Θ₂)) (d e : Cube)
    (γ : MatchingSectorContour n Θ₁ Θ₂ M) :
    periodicContourTranslate M (d + e) γ =
      periodicContourTranslate M d (periodicContourTranslate M e γ) := by
  apply Subtype.ext
  rw [periodicContourTranslate_val, periodicContourTranslate_val,
    periodicContourTranslate_val, Finset.map_map]
  congr 1
  apply Function.Embedding.ext
  intro p
  apply Prod.ext
  · change p.1 + QuotientAddGroup.mk (d + e) =
      p.1 + QuotientAddGroup.mk e + QuotientAddGroup.mk d
    rw [QuotientAddGroup.mk_add]
    abel
  · rfl

/-- Translating every contour of an ordered cluster preserves its Ursell coefficient. -/
theorem matchingSectorUrsellCoefficient_translate {n Θ₁ Θ₂ : ℕ+}
    (M : HoneycombTorusMatching (diagonalLattice n Θ₁ Θ₂)) (v : Cube)
    (K : MatchingSectorUrsellTuple n Θ₁ Θ₂ M) :
    matchingSectorUrsellCoefficient (matchingSectorUrsellTupleTranslate M v K) =
      matchingSectorUrsellCoefficient K := by
  have hrel : (fun a b : MatchingSectorContour n Θ₁ Θ₂ M =>
      Incompatible (periodicContourTranslate M v a) (periodicContourTranslate M v b)) =
        Incompatible := by
    funext a b
    exact propext (matchingSectorContourIncompatible_translate_iff M v a b)
  change ursellCoefficient Incompatible ((periodicContourTranslate M v) ∘ K.2) =
    ursellCoefficient Incompatible K.2
  rw [← ursellCoefficient_comp, hrel]

theorem matchingSectorUrsellTupleMass_translate {n Θ₁ Θ₂ : ℕ+}
    (M : HoneycombTorusMatching (diagonalLattice n Θ₁ Θ₂)) (v : Cube)
    (K : MatchingSectorUrsellTuple n Θ₁ Θ₂ M) :
    matchingSectorUrsellTupleMass (matchingSectorUrsellTupleTranslate M v K) =
      matchingSectorUrsellTupleMass K := by
  unfold matchingSectorUrsellTupleMass matchingSectorUrsellTupleTranslate
  exact Finset.sum_congr rfl fun i _ => periodicContourTranslate_mass M v (K.2 i)

theorem mem_closedNeighbors_quotientPlaquetteTranslate {L : AddSubgroup Cube} (v : Cube)
    (a p : Plaquette L) :
    p ∈ closedNeighbors (quotientPlaquetteTranslate v a) ↔
      quotientPlaquetteTranslate (-v) p ∈ closedNeighbors a := by
  rw [mem_closedNeighbors, mem_closedNeighbors]
  constructor
  · rintro (h | h)
    · left
      rw [← h, quotientPlaquetteTranslate_cancel_left]
    · right
      apply (matchingCylinderGraphAdj_translate v (p := a)
        (q := quotientPlaquetteTranslate (-v) p)).mp
      rwa [quotientPlaquetteTranslate_cancel]
  · rintro (h | h)
    · left
      rw [h, quotientPlaquetteTranslate_cancel]
    · right
      have h' := (matchingCylinderGraphAdj_translate v (p := a)
        (q := quotientPlaquetteTranslate (-v) p)).mpr h
      rwa [quotientPlaquetteTranslate_cancel] at h'

/-- The closed edge-neighbourhood carrier of a translated ordered cluster is the translated
carrier. -/
theorem isingMatchingClusterContactCarrier_translate {n Θ₁ Θ₂ : ℕ+}
    (M : HoneycombTorusMatching (diagonalLattice n Θ₁ Θ₂)) (v : Cube)
    (K : MatchingSectorUrsellTuple n Θ₁ Θ₂ M) :
    isingMatchingClusterContactCarrier (matchingSectorUrsellTupleTranslate M v K) =
      (isingMatchingClusterContactCarrier K).map
        (matchingSectorPlaquetteTranslation M v).toEmbedding := by
  classical
  obtain ⟨k, xs⟩ := K
  ext p
  constructor
  · intro hp
    rcases Finset.mem_biUnion.mp hp with ⟨i, _, hi⟩
    rcases Finset.mem_biUnion.mp hi with ⟨q, hq, hpq⟩
    change q ∈ (periodicContourTranslate M v (xs i)).1 at hq
    rw [periodicContourTranslate_val] at hq
    rcases Finset.mem_map.mp hq with ⟨q₀, hq₀, rfl⟩
    have hpq' := (mem_closedNeighbors_quotientPlaquetteTranslate v q₀ p).mp hpq
    refine Finset.mem_map.mpr ⟨quotientPlaquetteTranslate (-v) p, ?_, ?_⟩
    · exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _,
        Finset.mem_biUnion.mpr ⟨q₀, hq₀, hpq'⟩⟩
    · exact quotientPlaquetteTranslate_cancel v p
  · intro hp
    rcases Finset.mem_map.mp hp with ⟨a, ha, rfl⟩
    rcases Finset.mem_biUnion.mp ha with ⟨i, _, hi⟩
    rcases Finset.mem_biUnion.mp hi with ⟨q₀, hq₀, haq⟩
    refine Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, ?_⟩
    refine Finset.mem_biUnion.mpr ⟨quotientPlaquetteTranslate v q₀, ?_, ?_⟩
    · change quotientPlaquetteTranslate v q₀ ∈ (periodicContourTranslate M v (xs i)).1
      rw [periodicContourTranslate_val]
      exact Finset.mem_map.mpr ⟨q₀, hq₀, rfl⟩
    · apply (mem_closedNeighbors_quotientPlaquetteTranslate v q₀ _).mpr
      change quotientPlaquetteTranslate (-v) (quotientPlaquetteTranslate v a) ∈ _
      rwa [quotientPlaquetteTranslate_cancel_left]

/-- The cube-translation action on retained ordered clusters of one auxiliary cylinder. -/
def isingEffectiveCylinderShift (S : InterfaceMatchingSector) (d : Cube)
    (x : IsingEffectiveCylinderLabel S) : IsingEffectiveCylinderLabel S :=
  ⟨matchingSectorUrsellTupleTranslate S.matching d x.1, by
    rw [matchingSectorUrsellCoefficient_translate]
    exact x.2⟩

theorem isingEffectiveCylinderShift_zero (S : InterfaceMatchingSector)
    (x : IsingEffectiveCylinderLabel S) : isingEffectiveCylinderShift S 0 x = x := by
  apply Subtype.ext
  rcases x with ⟨⟨k, xs⟩, hx⟩
  change (⟨k, fun i => periodicContourTranslate S.matching 0 (xs i)⟩ :
    MatchingSectorUrsellTuple S.n S.Θ₁ S.Θ₂ S.matching) = ⟨k, xs⟩
  congr 1
  funext i
  exact periodicContourTranslate_zero S.matching (xs i)

theorem isingEffectiveCylinderShift_add (S : InterfaceMatchingSector) (d e : Cube)
    (x : IsingEffectiveCylinderLabel S) :
    isingEffectiveCylinderShift S (d + e) x =
      isingEffectiveCylinderShift S d (isingEffectiveCylinderShift S e x) := by
  apply Subtype.ext
  rcases x with ⟨⟨k, xs⟩, hx⟩
  change (⟨k, fun i => periodicContourTranslate S.matching (d + e) (xs i)⟩ :
    MatchingSectorUrsellTuple S.n S.Θ₁ S.Θ₂ S.matching) =
      ⟨k, fun i => periodicContourTranslate S.matching d
        (periodicContourTranslate S.matching e (xs i))⟩
  congr 1
  funext i
  exact periodicContourTranslate_add S.matching d e (xs i)

theorem isingEffectiveCylinderCarrier_shift (S : InterfaceMatchingSector) (d : Cube)
    (x : IsingEffectiveCylinderLabel S) (p : InterfaceCylinderPlaquette S) :
    p ∈ isingEffectiveCylinderCarrier S (isingEffectiveCylinderShift S d x) ↔
      ∃ q ∈ isingEffectiveCylinderCarrier S x, p = (q.1, q.2 + QuotientAddGroup.mk d) := by
  unfold isingEffectiveCylinderCarrier isingEffectiveCylinderShift
  rw [isingMatchingClusterContactCarrier_translate, Finset.map_map]
  constructor
  · intro hp
    rcases Finset.mem_map.mp hp with ⟨a, ha, rfl⟩
    exact ⟨isingEffectiveContourSectorPlaquetteEquiv S a, Finset.mem_map.mpr ⟨a, ha, rfl⟩, rfl⟩
  · rintro ⟨q, hq, rfl⟩
    rcases Finset.mem_map.mp hq with ⟨a, ha, rfl⟩
    exact Finset.mem_map.mpr ⟨a, ha, rfl⟩

/-! ### Planar clusters -/

theorem contourKernelPhysicalTranslateBond_injective' (k : Cube) :
    Function.Injective (contourKernelPhysicalTranslateBond k) := by
  intro b b' h
  have h' := congrArg (contourKernelPhysicalTranslateBond (-k)) h
  rwa [contourKernelPhysicalTranslateBond_comp, contourKernelPhysicalTranslateBond_comp] at h'

theorem planarPlaquetteGraph_adj_translate (k : Cube) (p q : Bond) :
    planarPlaquetteGraph.Adj (contourKernelPhysicalTranslateBond k p)
        (contourKernelPhysicalTranslateBond k q) ↔ planarPlaquetteGraph.Adj p q := by
  rw [contourKernelPlanarPlaquetteGraph_adj_iff, contourKernelPlanarPlaquetteGraph_adj_iff,
    contourKernelPhysicalTranslateBond_plaquetteAdj]

theorem planarFillingBoundary_translateContour (k : Cube) (γ : PlanarContour) :
    planarFillingBoundary (contourKernelPhysicalTranslatePlanarContour k γ).filling =
      contourKernelPhysicalTranslateBond k '' planarFillingBoundary γ.filling :=
  contourKernelPhysicalTranslatedBoundary k γ.filling

theorem planarContourIncompatible_translate (k : Cube) (γ δ : PlanarContour) :
    planarContourIncompatible (contourKernelPhysicalTranslatePlanarContour k γ)
        (contourKernelPhysicalTranslatePlanarContour k δ) ↔
      planarContourIncompatible γ δ := by
  unfold planarContourIncompatible
  rw [planarFillingBoundary_translateContour, planarFillingBoundary_translateContour]
  constructor
  · rintro ⟨p, ⟨p₀, hp₀, rfl⟩, q, ⟨q₀, hq₀, rfl⟩, h⟩
    refine ⟨p₀, hp₀, q₀, hq₀, ?_⟩
    rcases h with h | h
    · exact Or.inl (contourKernelPhysicalTranslateBond_injective' k h)
    · exact Or.inr ((planarPlaquetteGraph_adj_translate k p₀ q₀).mp h)
  · rintro ⟨p, hp, q, hq, h⟩
    refine ⟨_, ⟨p, hp, rfl⟩, _, ⟨q, hq, rfl⟩, ?_⟩
    rcases h with h | h
    · exact Or.inl (congrArg _ h)
    · exact Or.inr ((planarPlaquetteGraph_adj_translate k p q).mpr h)

theorem contourKernelPhysicalTranslatePlanarContour_zero (γ : PlanarContour) :
    contourKernelPhysicalTranslatePlanarContour 0 γ = γ := by
  apply contourKernelPlanarContour_ext_of_filling_eq
  funext x
  change γ.filling (x - 0) = γ.filling x
  rw [sub_zero]

theorem contourKernelPhysicalTranslatePlanarContour_add (d e : Cube) (γ : PlanarContour) :
    contourKernelPhysicalTranslatePlanarContour (d + e) γ =
      contourKernelPhysicalTranslatePlanarContour d
        (contourKernelPhysicalTranslatePlanarContour e γ) := by
  apply contourKernelPlanarContour_ext_of_filling_eq
  funext x
  change γ.filling (x - (d + e)) = γ.filling (x - d - e)
  congr 1
  abel

/-- Translate every contour of an ordered planar cluster. -/
def planarIsingClusterShift (d : Cube) (X : PlanarIsingContourCluster) :
    PlanarIsingContourCluster :=
  ⟨X.1, fun i => contourKernelPhysicalTranslatePlanarContour d (X.2 i)⟩

theorem planarIsingClusterUrsellCoefficient_shift (d : Cube) (X : PlanarIsingContourCluster) :
    planarIsingClusterUrsellCoefficient (planarIsingClusterShift d X) =
      planarIsingClusterUrsellCoefficient X := by
  have hrel : (fun a b : PlanarContour =>
      planarContourIncompatible (contourKernelPhysicalTranslatePlanarContour d a)
        (contourKernelPhysicalTranslatePlanarContour d b)) = planarContourIncompatible := by
    funext a b
    exact propext (planarContourIncompatible_translate d a b)
  change ursellCoefficient planarContourIncompatible
      ((contourKernelPhysicalTranslatePlanarContour d) ∘ X.2) =
    ursellCoefficient planarContourIncompatible X.2
  rw [← ursellCoefficient_comp, hrel]

theorem planarIsingClusterMass_shift (d : Cube) (X : PlanarIsingContourCluster) :
    planarIsingClusterMass (planarIsingClusterShift d X) = planarIsingClusterMass X := by
  unfold planarIsingClusterMass planarIsingClusterShift
  exact Finset.sum_congr rfl fun i _ =>
    contourKernelPhysicalTranslatePlanarContour_size d (X.2 i)

theorem mem_planarClosedPlaquetteNeighbors_translate (k : Cube) (a p : Bond) :
    p ∈ planarClosedPlaquetteNeighbors (contourKernelPhysicalTranslateBond k a) ↔
      contourKernelPhysicalTranslateBond (-k) p ∈ planarClosedPlaquetteNeighbors a := by
  have hback : contourKernelPhysicalTranslateBond k
      (contourKernelPhysicalTranslateBond (-k) p) = p := by
    simpa using contourKernelPhysicalTranslateBond_comp (-k) p
  rw [mem_planarClosedPlaquetteNeighbors, mem_planarClosedPlaquetteNeighbors]
  constructor
  · rintro (h | h)
    · left
      rw [← h, contourKernelPhysicalTranslateBond_comp]
    · right
      apply (planarPlaquetteGraph_adj_translate k a _).mp
      rwa [hback]
  · rintro (h | h)
    · left
      rw [h, hback]
    · right
      have h' := (planarPlaquetteGraph_adj_translate k a _).mpr h
      rwa [hback] at h'

theorem planarIsingClusterContactCarrier_shift (d : Cube) (X : PlanarIsingContourCluster)
    (p : Bond) :
    p ∈ planarIsingClusterContactCarrier (planarIsingClusterShift d X) ↔
      ∃ q ∈ planarIsingClusterContactCarrier X, p = (q.1 + d, q.2) := by
  classical
  have hT (q : Bond) : contourKernelPhysicalTranslateBond d q = (q.1 + d, q.2) := by
    apply Prod.ext
    · exact add_comm _ _
    · rfl
  constructor
  · intro hp
    rcases Finset.mem_biUnion.mp hp with ⟨i, _, hi⟩
    rcases Finset.mem_biUnion.mp hi with ⟨q, hq, hpq⟩
    have hq' : q ∈ planarFillingBoundary
        (contourKernelPhysicalTranslatePlanarContour d (X.2 i)).filling :=
      (mem_planarContourBoundarySupport _ q).mp hq
    rw [planarFillingBoundary_translateContour] at hq'
    rcases hq' with ⟨q₀, hq₀, rfl⟩
    have hpq' := (mem_planarClosedPlaquetteNeighbors_translate d q₀ p).mp hpq
    refine ⟨contourKernelPhysicalTranslateBond (-d) p, ?_, ?_⟩
    · exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _,
        Finset.mem_biUnion.mpr ⟨q₀, (mem_planarContourBoundarySupport _ q₀).mpr hq₀, hpq'⟩⟩
    · rw [← hT]
      simpa using (contourKernelPhysicalTranslateBond_comp (-d) p).symm
  · rintro ⟨a, ha, rfl⟩
    rcases Finset.mem_biUnion.mp ha with ⟨i, _, hi⟩
    rcases Finset.mem_biUnion.mp hi with ⟨q₀, hq₀, haq⟩
    refine Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, ?_⟩
    refine Finset.mem_biUnion.mpr ⟨contourKernelPhysicalTranslateBond d q₀, ?_, ?_⟩
    · apply (mem_planarContourBoundarySupport _ _).mpr
      change contourKernelPhysicalTranslateBond d q₀ ∈ planarFillingBoundary
        (contourKernelPhysicalTranslatePlanarContour d (X.2 i)).filling
      rw [planarFillingBoundary_translateContour]
      exact ⟨q₀, (mem_planarContourBoundarySupport _ q₀).mp hq₀, rfl⟩
    · apply (mem_planarClosedPlaquetteNeighbors_translate d q₀ _).mpr
      rw [← hT, contourKernelPhysicalTranslateBond_comp]
      exact haq

/-- The cube-translation action on retained ordered planar clusters. -/
def planarIsingContactLabelShift (d : Cube) (x : PlanarIsingContactLabel) :
    PlanarIsingContactLabel :=
  ⟨planarIsingClusterShift d x.1, by
    rw [planarIsingClusterUrsellCoefficient_shift]
    exact x.2⟩

theorem planarIsingContactLabelShift_zero (x : PlanarIsingContactLabel) :
    planarIsingContactLabelShift 0 x = x := by
  apply Subtype.ext
  rcases x with ⟨⟨k, xs⟩, hx⟩
  change (⟨k, fun i => contourKernelPhysicalTranslatePlanarContour 0 (xs i)⟩ :
    PlanarIsingContourCluster) = ⟨k, xs⟩
  congr 1
  funext i
  exact contourKernelPhysicalTranslatePlanarContour_zero (xs i)

theorem planarIsingContactLabelShift_add (d e : Cube) (x : PlanarIsingContactLabel) :
    planarIsingContactLabelShift (d + e) x =
      planarIsingContactLabelShift d (planarIsingContactLabelShift e x) := by
  apply Subtype.ext
  rcases x with ⟨⟨k, xs⟩, hx⟩
  change (⟨k, fun i => contourKernelPhysicalTranslatePlanarContour (d + e) (xs i)⟩ :
    PlanarIsingContourCluster) =
      ⟨k, fun i => contourKernelPhysicalTranslatePlanarContour d
        (contourKernelPhysicalTranslatePlanarContour e (xs i))⟩
  congr 1
  funext i
  exact contourKernelPhysicalTranslatePlanarContour_add d e (xs i)

/-! ### The translation record -/

/-- The cube-translation action on all contact labels of the effective interaction. -/
def isingEffectiveShiftLabel (w : Option InterfaceMatchingSector) (d : Cube)
    (x : isingEffectiveInterfaceContactFamily.Label w) :
    isingEffectiveInterfaceContactFamily.Label w :=
  match w, x with
  | none, x => planarIsingContactLabelShift d x
  | some S, x => isingEffectiveCylinderShift S d x

/-- **Translation covariance** (Definition 3.27 [`def:interface-perturbation`], for the labels of
the proof of Proposition 6.24 [`prop:ising-admissible-perturbation`]): the contact labels carry a cube-translation action which translates the carrier
by the actual planar or quotient-cylinder plaquette translation and preserves masses and
coefficients. -/
def isingEffectiveInterfaceContactTranslation :
    InterfaceContactTranslation isingEffectiveInterfaceContactFamily
      (Equiv.refl _) (fun _ => Equiv.refl _) where
  shiftLabel := isingEffectiveShiftLabel
  shiftLabel_zero := by
    intro w x
    cases w with
    | none => exact planarIsingContactLabelShift_zero x
    | some S => exact isingEffectiveCylinderShift_zero S x
  shiftLabel_add := by
    intro w d e x
    cases w with
    | none => exact planarIsingContactLabelShift_add d e x
    | some S => exact isingEffectiveCylinderShift_add S d e x
  carrier_shift := by
    intro w d x p
    cases w with
    | none => exact planarIsingClusterContactCarrier_shift d x.1 p
    | some S => exact isingEffectiveCylinderCarrier_shift S d x p
  mass_shift := by
    intro w d x
    cases w with
    | none => exact planarIsingClusterMass_shift d x.1
    | some S => exact matchingSectorUrsellTupleMass_translate S.matching d x.1
  coefficient_shift := by
    intro w d x
    cases w with
    | none =>
        change -((planarIsingClusterUrsellCoefficient (planarIsingClusterShift d x.1)).re /
            _) = -((planarIsingClusterUrsellCoefficient x.1).re / _)
        rw [planarIsingClusterUrsellCoefficient_shift]
        rfl
    | some S =>
        change -((matchingSectorUrsellCoefficient
            (matchingSectorUrsellTupleTranslate S.matching d x.1)).re / _) =
          -((matchingSectorUrsellCoefficient x.1).re / _)
        rw [matchingSectorUrsellCoefficient_translate]
        rfl

end
end TiltedIsing.Impl.Ising

end
