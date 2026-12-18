-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Ising.IsingAdmissiblePerturbationTranslation

import Mathlib.Tactic

/-!
# Contact labels depend on the cylinder, not on the matching naming it

`def:interface-perturbation` attaches a label family to every cylinder `ℤ³/Γ_M`
(Definition 3.27 [`def:interface-perturbation`]). Two torus matchings with the same period lattice name the
same cylinder. For the effective Ising interaction (Proposition 6.24 [`prop:ising-admissible-perturbation`]) the labels are ordered
zero-end contour clusters on `ℤ³/Γ_M`; the zero-end condition refers to the diagonal height
`ℓ(x) = ρ·x` of the proof of Proposition 6.25 [`prop:ising-contour-kernel`], which is the unique linear functional vanishing on `Γ_M` with
`ℓ(1,1,1) = 1`. Hence it depends on `Γ_M` only, and the label families of two matchings with the
same period lattice are canonically identified, preserving carriers, masses, coefficients and the
translation action.
-/

@[expose] public section

namespace TiltedIsing.Impl.Ising

open TiltedIsing.Impl.Interface
open TiltedIsing.Impl.Ising.MatchingCylinder
open TiltedIsing.Impl.Lozenge
open TiltedIsing.Impl.Tetris
open TiltedIsing.Impl.RGExternalDraft

noncomputable section

/-! ### The diagonal height is determined by the period lattice -/

private theorem cramer_diagonalValue (u1 u2 u3 v1 v2 v3 x1 x2 x3 r0 r1 r2 : ℝ)
    (hu : r0 * u1 + r1 * u2 + r2 * u3 = 0) (hv : r0 * v1 + r1 * v2 + r2 * v3 = 0)
    (he : r0 * 1 + r1 * 1 + r2 * 1 = 1) :
    ((u2 * v3 - u3 * v2) + (u3 * v1 - u1 * v3) + (u1 * v2 - u2 * v1)) *
        (r0 * x1 + r1 * x2 + r2 * x3) =
      (u2 * v3 - u3 * v2) * x1 + (u3 * v1 - u1 * v3) * x2 + (u1 * v2 - u2 * v1) * x3 := by
  linear_combination (x1 * (v2 - v3) - x2 * (v1 - v3) + x3 * (v1 - v2)) * hu +
    (u1 * (x2 - x3) - u2 * (x1 - x3) + u3 * (x1 - x2)) * hv +
    (u1 * (v2 * x3 - v3 * x2) - u2 * (v1 * x3 - v3 * x1) + u3 * (v1 * x2 - v2 * x1)) * he

/-- The diagonal height functional of a matching sector (the proof of Proposition 6.25 [`prop:ising-contour-kernel`]) depends only on its period lattice: it vanishes on `Γ_M`, takes the value one at
`(1,1,1)`, and `Γ_M` contains two periods whose cross product has coordinate sum `N₀ > 0`. -/
theorem diagonalHeightFunction_eq_of_periodLattice_eq (S S' : InterfaceMatchingSector)
    (h : S.periodLattice = S'.periodLattice) (x : Cube) :
    diagonalHeightFunction S.n S.Θ₁ S.Θ₂ S.matching x =
      diagonalHeightFunction S'.n S'.Θ₁ S'.Θ₂ S'.matching x := by
  let P := S.matching.lift_of_injective (quotientNeighbor_injective_positive S.n S.Θ₁ S.Θ₂)
  let t₁ : diagonalLattice S.n S.Θ₁ S.Θ₂ :=
    (diagonalPeriods S.n S.Θ₁ S.Θ₂).rangeRestrict (1, 0)
  let t₂ : diagonalLattice S.n S.Θ₁ S.Θ₂ :=
    (diagonalPeriods S.n S.Θ₁ S.Θ₂).rangeRestrict (0, 1)
  let u := matchingPeriodHom P t₁
  let v := matchingPeriodHom P t₂
  have hminor (i : Fin 3) :
      matchingPeriodMinor S.n S.Θ₁ S.Θ₂ P i = (lozengeCount S.n S.Θ₁ S.Θ₂ S.matching i : ℤ) :=
    matchingPeriodMinor_eq_lozengeCount S.n S.Θ₁ S.Θ₂ S.matching i
  have hminor0 : u.2.1 * v.2.2 - u.2.2 * v.2.1 =
      (lozengeCount S.n S.Θ₁ S.Θ₂ S.matching 0 : ℤ) := by
    simpa [matchingPeriodMinor, matchingSectorPeriods, sectorProjection, u, v, t₁, t₂]
      using hminor 0
  have hminor1 : u.2.2 * v.1 - u.1 * v.2.2 =
      (lozengeCount S.n S.Θ₁ S.Θ₂ S.matching 1 : ℤ) := by
    simpa [matchingPeriodMinor, matchingSectorPeriods, sectorProjection, u, v, t₁, t₂]
      using hminor 1
  have hminor2 : u.1 * v.2.1 - u.2.1 * v.1 =
      (lozengeCount S.n S.Θ₁ S.Θ₂ S.matching 2 : ℤ) := by
    simpa [matchingPeriodMinor, matchingSectorPeriods, sectorProjection, u, v, t₁, t₂]
      using hminor 2
  have hsum : (lozengeCount S.n S.Θ₁ S.Θ₂ S.matching 0 : ℤ) +
      lozengeCount S.n S.Θ₁ S.Θ₂ S.matching 1 + lozengeCount S.n S.Θ₁ S.Θ₂ S.matching 2 =
        (torusArea S.n S.Θ₁ S.Θ₂ : ℤ) := by
    have := lozengeCount_sum S.n S.Θ₁ S.Θ₂ S.matching
    rw [Fin.sum_univ_three] at this
    exact_mod_cast this
  have harea : (0 : ℤ) < (torusArea S.n S.Θ₁ S.Θ₂ : ℤ) := by
    unfold torusArea
    positivity
  have hD : ((u.2.1 * v.2.2 - u.2.2 * v.2.1 : ℤ) : ℝ) + ((u.2.2 * v.1 - u.1 * v.2.2 : ℤ) : ℝ) +
      ((u.1 * v.2.1 - u.2.1 * v.1 : ℤ) : ℝ) ≠ 0 := by
    rw [hminor0, hminor1, hminor2]
    have : ((lozengeCount S.n S.Θ₁ S.Θ₂ S.matching 0 : ℤ) : ℝ) +
        ((lozengeCount S.n S.Θ₁ S.Θ₂ S.matching 1 : ℤ) : ℝ) +
        ((lozengeCount S.n S.Θ₁ S.Θ₂ S.matching 2 : ℤ) : ℝ) =
          ((torusArea S.n S.Θ₁ S.Θ₂ : ℤ) : ℝ) := by
      exact_mod_cast hsum
    rw [this]
    exact_mod_cast harea.ne'
  have huS : u ∈ S.periodLattice := AddMonoidHom.mem_range.mpr ⟨t₁, rfl⟩
  have hvS : v ∈ S.periodLattice := AddMonoidHom.mem_range.mpr ⟨t₂, rfl⟩
  have huS' : u ∈ S'.periodLattice := h ▸ huS
  have hvS' : v ∈ S'.periodLattice := h ▸ hvS
  have node := diagonal_height_function_node S.n S.Θ₁ S.Θ₂ S.matching
  have node' := diagonal_height_function_node S'.n S'.Θ₁ S'.Θ₂ S'.matching
  have hu : diagonalHeightFunction S.n S.Θ₁ S.Θ₂ S.matching u = 0 := node.1 ⟨u, huS⟩
  have hv : diagonalHeightFunction S.n S.Θ₁ S.Θ₂ S.matching v = 0 := node.1 ⟨v, hvS⟩
  have hu' : diagonalHeightFunction S'.n S'.Θ₁ S'.Θ₂ S'.matching u = 0 := node'.1 ⟨u, huS'⟩
  have hv' : diagonalHeightFunction S'.n S'.Θ₁ S'.Θ₂ S'.matching v = 0 := node'.1 ⟨v, hvS'⟩
  have he := node.2.2.1
  have he' := node'.2.2.1
  unfold diagonalHeightFunction at hu hv hu' hv' he he' ⊢
  push_cast at hu hv hu' hv' he he' hD ⊢
  have h1 := cramer_diagonalValue (u.1 : ℝ) (u.2.1 : ℝ) (u.2.2 : ℝ) (v.1 : ℝ) (v.2.1 : ℝ)
    (v.2.2 : ℝ) (x.1 : ℝ) (x.2.1 : ℝ) (x.2.2 : ℝ) _ _ _ hu hv he
  have h2 := cramer_diagonalValue (u.1 : ℝ) (u.2.1 : ℝ) (u.2.2 : ℝ) (v.1 : ℝ) (v.2.1 : ℝ)
    (v.2.2 : ℝ) (x.1 : ℝ) (x.2.1 : ℝ) (x.2.2 : ℝ) _ _ _ hu' hv' he'
  apply mul_left_cancel₀ hD
  linarith

/-- Descended form: the quotient heights of two sectors with the same period lattice agree. -/
theorem contourSectorHeight_eq_of_periodLattice_eq (S S' : InterfaceMatchingSector)
    (h : S.periodLattice = S'.periodLattice) (x : Cube) :
    contourSectorHeight S.n S.Θ₁ S.Θ₂ S.matching (QuotientAddGroup.mk x) =
      contourSectorHeight S'.n S'.Θ₁ S'.Θ₂ S'.matching (QuotientAddGroup.mk x) := by
  rw [contourSectorHeight_mk, contourSectorHeight_mk]
  exact diagonalHeightFunction_eq_of_periodLattice_eq S S' h x

/-! ### Transport between two presentations of one quotient -/

/-- Plaquettes of two presentations of the same period quotient, identified canonically. -/
def cylinderPlaquetteTransport {L L' : AddSubgroup Cube} (hL : L = L') :
    Plaquette L ≃ Plaquette L' :=
  Equiv.prodCongr (interfaceCylinderPeriodEquiv hL) (Equiv.refl _)

theorem cylinderPlaquetteTransport_rfl {L : AddSubgroup Cube} :
    cylinderPlaquetteTransport (rfl : L = L) = Equiv.refl _ := by
  ext p <;> rfl

theorem cylinderPlaquetteTransport_symm_trans {L L' : AddSubgroup Cube} (hL : L = L') :
    (cylinderPlaquetteTransport hL).toEmbedding.trans
        (cylinderPlaquetteTransport hL.symm).toEmbedding = Function.Embedding.refl _ := by
  subst hL
  rw [cylinderPlaquetteTransport_rfl]
  rfl

theorem cylinderPlaquetteTransport_translate {L L' : AddSubgroup Cube} (hL : L = L')
    (d : Cube) (q : Plaquette L) :
    cylinderPlaquetteTransport hL (q.1 + QuotientAddGroup.mk d, q.2) =
      ((cylinderPlaquetteTransport hL q).1 + QuotientAddGroup.mk d,
        (cylinderPlaquetteTransport hL q).2) := by
  subst hL
  rw [cylinderPlaquetteTransport_rfl]
  rfl

theorem isContour_transport {L L' : AddSubgroup Cube} (hL : L = L')
    {height : CubeClass L → ℝ} {height' : CubeClass L' → ℝ}
    (hh : ∀ x : Cube, height (QuotientAddGroup.mk x) = height' (QuotientAddGroup.mk x))
    {S : Finset (Plaquette L)} (hS : IsContour height S) :
    IsContour height' (S.map (cylinderPlaquetteTransport hL).toEmbedding) := by
  subst hL
  have hfun : height = height' := funext fun q => QuotientAddGroup.induction_on q hh
  subst hfun
  rw [cylinderPlaquetteTransport_rfl]
  simpa using hS

/-- A zero-end contour of one presentation of a cylinder as a contour of another presentation
with the same period lattice and the same height. -/
def contourTransport {L L' : AddSubgroup Cube} (hL : L = L')
    {height : CubeClass L → ℝ} {height' : CubeClass L' → ℝ}
    (hh : ∀ x : Cube, height (QuotientAddGroup.mk x) = height' (QuotientAddGroup.mk x))
    (γ : Contour L height) : Contour L' height' :=
  ⟨γ.1.map (cylinderPlaquetteTransport hL).toEmbedding, isContour_transport hL hh γ.2⟩

theorem contourTransport_symm {L L' : AddSubgroup Cube} (hL : L = L')
    {height : CubeClass L → ℝ} {height' : CubeClass L' → ℝ}
    (hh : ∀ x : Cube, height (QuotientAddGroup.mk x) = height' (QuotientAddGroup.mk x))
    (γ : Contour L height) :
    contourTransport hL.symm (fun x => (hh x).symm) (contourTransport hL hh γ) = γ := by
  apply Subtype.ext
  change (γ.1.map (cylinderPlaquetteTransport hL).toEmbedding).map
    (cylinderPlaquetteTransport hL.symm).toEmbedding = γ.1
  rw [Finset.map_map, cylinderPlaquetteTransport_symm_trans, Finset.map_refl]

theorem contourTransport_mass {L L' : AddSubgroup Cube} (hL : L = L')
    {height : CubeClass L → ℝ} {height' : CubeClass L' → ℝ}
    (hh : ∀ x : Cube, height (QuotientAddGroup.mk x) = height' (QuotientAddGroup.mk x))
    (γ : Contour L height) : mass (contourTransport hL hh γ) = mass γ :=
  Finset.card_map _

theorem contourTransport_incompatible_iff {L L' : AddSubgroup Cube} (hL : L = L')
    {height : CubeClass L → ℝ} {height' : CubeClass L' → ℝ}
    (hh : ∀ x : Cube, height (QuotientAddGroup.mk x) = height' (QuotientAddGroup.mk x))
    (γ δ : Contour L height) :
    Incompatible (contourTransport hL hh γ) (contourTransport hL hh δ) ↔ Incompatible γ δ := by
  subst hL
  have hfun : height = height' := funext fun q => QuotientAddGroup.induction_on q hh
  subst hfun
  have hT : ∀ ε : Contour L height, contourTransport rfl hh ε = ε := by
    intro ε
    apply Subtype.ext
    change ε.1.map (cylinderPlaquetteTransport (rfl : L = L)).toEmbedding = ε.1
    rw [cylinderPlaquetteTransport_rfl]
    simp
  rw [hT, hT]

/-- Closed edge-neighbourhoods are transported with their plaquette. -/
theorem closedNeighbors_cylinderPlaquetteTransport {L L' : AddSubgroup Cube} (hL : L = L')
    (q : Plaquette L) :
    closedNeighbors (cylinderPlaquetteTransport hL q) =
      (closedNeighbors q).map (cylinderPlaquetteTransport hL).toEmbedding := by
  subst hL
  rw [cylinderPlaquetteTransport_rfl]
  simp

/-! ### The identification of cylinder labels -/

/-- The sector lattice equality behind a same-cylinder identification. -/
theorem contourSectorLattice_eq_of_periodLattice_eq (S S' : InterfaceMatchingSector)
    (h : S.periodLattice = S'.periodLattice) :
    contourSectorLattice S.n S.Θ₁ S.Θ₂ S.matching =
      contourSectorLattice S'.n S'.Θ₁ S'.Θ₂ S'.matching := h

/-- Contours of one matching sector as contours of another with the same period lattice. -/
def isingSameCylinderContour (S S' : InterfaceMatchingSector)
    (h : S.periodLattice = S'.periodLattice)
    (γ : MatchingSectorContour S.n S.Θ₁ S.Θ₂ S.matching) :
    MatchingSectorContour S'.n S'.Θ₁ S'.Θ₂ S'.matching :=
  contourTransport (contourSectorLattice_eq_of_periodLattice_eq S S' h)
    (contourSectorHeight_eq_of_periodLattice_eq S S' h) γ

theorem isingSameCylinderContour_symm (S S' : InterfaceMatchingSector)
    (h : S.periodLattice = S'.periodLattice)
    (γ : MatchingSectorContour S.n S.Θ₁ S.Θ₂ S.matching) :
    isingSameCylinderContour S' S h.symm (isingSameCylinderContour S S' h γ) = γ := by
  apply Subtype.ext
  change ((γ.1.map (cylinderPlaquetteTransport
      (contourSectorLattice_eq_of_periodLattice_eq S S' h)).toEmbedding).map
    (cylinderPlaquetteTransport
      (contourSectorLattice_eq_of_periodLattice_eq S' S h.symm)).toEmbedding) = γ.1
  rw [Finset.map_map, cylinderPlaquetteTransport_symm_trans, Finset.map_refl]

theorem matchingSectorUrsellCoefficient_sameCylinder (S S' : InterfaceMatchingSector)
    (h : S.periodLattice = S'.periodLattice)
    (K : MatchingSectorUrsellTuple S.n S.Θ₁ S.Θ₂ S.matching) :
    matchingSectorUrsellCoefficient
        (⟨K.1, fun i => isingSameCylinderContour S S' h (K.2 i)⟩ :
          MatchingSectorUrsellTuple S'.n S'.Θ₁ S'.Θ₂ S'.matching) =
      matchingSectorUrsellCoefficient K := by
  have hrel : (fun a b : MatchingSectorContour S.n S.Θ₁ S.Θ₂ S.matching =>
      Incompatible (isingSameCylinderContour S S' h a) (isingSameCylinderContour S S' h b)) =
        Incompatible := by
    funext a b
    exact propext (contourTransport_incompatible_iff _ _ a b)
  change ursellCoefficient Incompatible ((isingSameCylinderContour S S' h) ∘ K.2) =
    ursellCoefficient Incompatible K.2
  rw [← ursellCoefficient_comp, hrel]

/-- The same-cylinder identification of retained ordered clusters. -/
def isingSameCylinderLabel (S S' : InterfaceMatchingSector)
    (h : S.periodLattice = S'.periodLattice) (x : IsingEffectiveCylinderLabel S) :
    IsingEffectiveCylinderLabel S' :=
  ⟨⟨x.1.1, fun i => isingSameCylinderContour S S' h (x.1.2 i)⟩, by
    rw [matchingSectorUrsellCoefficient_sameCylinder]
    exact x.2⟩

theorem isingSameCylinderLabel_symm (S S' : InterfaceMatchingSector)
    (h : S.periodLattice = S'.periodLattice) (x : IsingEffectiveCylinderLabel S) :
    isingSameCylinderLabel S' S h.symm (isingSameCylinderLabel S S' h x) = x := by
  apply Subtype.ext
  rcases x with ⟨⟨k, xs⟩, hx⟩
  change (⟨k, fun i => isingSameCylinderContour S' S h.symm
      (isingSameCylinderContour S S' h (xs i))⟩ :
    MatchingSectorUrsellTuple S.n S.Θ₁ S.Θ₂ S.matching) = ⟨k, xs⟩
  congr 1
  funext i
  exact isingSameCylinderContour_symm S S' h (xs i)

/-- The canonical equivalence of the label families of two matchings naming one cylinder. -/
def isingSameCylinderLabelEquiv (S S' : InterfaceMatchingSector)
    (h : S.periodLattice = S'.periodLattice) :
    IsingEffectiveCylinderLabel S ≃ IsingEffectiveCylinderLabel S' where
  toFun := isingSameCylinderLabel S S' h
  invFun := isingSameCylinderLabel S' S h.symm
  left_inv := isingSameCylinderLabel_symm S S' h
  right_inv := isingSameCylinderLabel_symm S' S h.symm

theorem isingSameCylinderLabel_mass (S S' : InterfaceMatchingSector)
    (h : S.periodLattice = S'.periodLattice) (x : IsingEffectiveCylinderLabel S) :
    isingMatchingClusterMass (isingSameCylinderLabel S S' h x).1 =
      isingMatchingClusterMass x.1 := by
  unfold isingMatchingClusterMass matchingSectorUrsellTupleMass
  exact Finset.sum_congr rfl fun i _ =>
    contourTransport_mass (contourSectorLattice_eq_of_periodLattice_eq S S' h)
      (contourSectorHeight_eq_of_periodLattice_eq S S' h) _

theorem isingSameCylinderLabel_coefficient (S S' : InterfaceMatchingSector)
    (h : S.periodLattice = S'.periodLattice) (x : IsingEffectiveCylinderLabel S) :
    isingMatchingClusterCoefficient (isingSameCylinderLabel S S' h x).1 =
      isingMatchingClusterCoefficient x.1 := by
  unfold isingMatchingClusterCoefficient
  change -((matchingSectorUrsellCoefficient
      (⟨x.1.1, fun i => isingSameCylinderContour S S' h (x.1.2 i)⟩ :
        MatchingSectorUrsellTuple S'.n S'.Θ₁ S'.Θ₂ S'.matching)).re / _) = _
  rw [matchingSectorUrsellCoefficient_sameCylinder]
  rfl

theorem isingMatchingClusterContactCarrier_sameCylinder (S S' : InterfaceMatchingSector)
    (h : S.periodLattice = S'.periodLattice) (x : IsingEffectiveCylinderLabel S) :
    isingMatchingClusterContactCarrier (isingSameCylinderLabel S S' h x).1 =
      (isingMatchingClusterContactCarrier x.1).map
        (cylinderPlaquetteTransport
          (contourSectorLattice_eq_of_periodLattice_eq S S' h)).toEmbedding := by
  classical
  obtain ⟨⟨k, xs⟩, hx⟩ := x
  have hN := closedNeighbors_cylinderPlaquetteTransport
    (contourSectorLattice_eq_of_periodLattice_eq S S' h)
  ext p
  constructor
  · intro hp
    rcases Finset.mem_biUnion.mp hp with ⟨i, _, hi⟩
    rcases Finset.mem_biUnion.mp hi with ⟨q, hq, hpq⟩
    change q ∈ (xs i).1.map (cylinderPlaquetteTransport
      (contourSectorLattice_eq_of_periodLattice_eq S S' h)).toEmbedding at hq
    rcases Finset.mem_map.mp hq with ⟨q₀, hq₀, rfl⟩
    change p ∈ closedNeighbors (cylinderPlaquetteTransport
      (contourSectorLattice_eq_of_periodLattice_eq S S' h) q₀) at hpq
    rw [hN] at hpq
    rcases Finset.mem_map.mp hpq with ⟨a, ha, rfl⟩
    exact Finset.mem_map.mpr ⟨a, Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _,
      Finset.mem_biUnion.mpr ⟨q₀, hq₀, ha⟩⟩, rfl⟩
  · intro hp
    rcases Finset.mem_map.mp hp with ⟨a, ha, rfl⟩
    rcases Finset.mem_biUnion.mp ha with ⟨i, _, hi⟩
    rcases Finset.mem_biUnion.mp hi with ⟨q₀, hq₀, haq⟩
    refine Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _,
      Finset.mem_biUnion.mpr ⟨cylinderPlaquetteTransport
        (contourSectorLattice_eq_of_periodLattice_eq S S' h) q₀, ?_, ?_⟩⟩
    · change cylinderPlaquetteTransport
          (contourSectorLattice_eq_of_periodLattice_eq S S' h) q₀ ∈
        (xs i).1.map (cylinderPlaquetteTransport
          (contourSectorLattice_eq_of_periodLattice_eq S S' h)).toEmbedding
      exact Finset.mem_map.mpr ⟨q₀, hq₀, rfl⟩
    · rw [hN]
      exact Finset.mem_map.mpr ⟨a, haq, rfl⟩

theorem isingSameCylinderLabel_carrier (S S' : InterfaceMatchingSector)
    (h : S.periodLattice = S'.periodLattice) (x : IsingEffectiveCylinderLabel S)
    (p : InterfaceCylinderPlaquette S') :
    p ∈ isingEffectiveCylinderCarrier S' (isingSameCylinderLabel S S' h x) ↔
      ∃ q ∈ isingEffectiveCylinderCarrier S x,
        p = interfaceSameCylinderPlaquetteEquiv isingEffectiveInterfaceContactFamily
          (Equiv.refl _) (fun _ => Equiv.refl _) S S' h q := by
  unfold isingEffectiveCylinderCarrier
  rw [isingMatchingClusterContactCarrier_sameCylinder, Finset.map_map]
  constructor
  · intro hp
    rcases Finset.mem_map.mp hp with ⟨a, ha, rfl⟩
    exact ⟨isingEffectiveContourSectorPlaquetteEquiv S a, Finset.mem_map.mpr ⟨a, ha, rfl⟩, rfl⟩
  · rintro ⟨q, hq, rfl⟩
    rcases Finset.mem_map.mp hq with ⟨a, ha, rfl⟩
    exact Finset.mem_map.mpr ⟨a, ha, rfl⟩

theorem isingSameCylinderLabel_shift (S S' : InterfaceMatchingSector)
    (h : S.periodLattice = S'.periodLattice) (d : Cube) (x : IsingEffectiveCylinderLabel S) :
    isingSameCylinderLabel S S' h (isingEffectiveCylinderShift S d x) =
      isingEffectiveCylinderShift S' d (isingSameCylinderLabel S S' h x) := by
  apply Subtype.ext
  rcases x with ⟨⟨k, xs⟩, hx⟩
  change (⟨k, fun i => isingSameCylinderContour S S' h
      (periodicContourTranslate S.matching d (xs i))⟩ :
    MatchingSectorUrsellTuple S'.n S'.Θ₁ S'.Θ₂ S'.matching) =
      ⟨k, fun i => periodicContourTranslate S'.matching d (isingSameCylinderContour S S' h (xs i))⟩
  congr 1
  funext i
  apply Subtype.ext
  change ((xs i).1.map (matchingSectorPlaquetteTranslation S.matching d).toEmbedding).map
      (cylinderPlaquetteTransport
        (contourSectorLattice_eq_of_periodLattice_eq S S' h)).toEmbedding =
    ((xs i).1.map (cylinderPlaquetteTransport
        (contourSectorLattice_eq_of_periodLattice_eq S S' h)).toEmbedding).map
      (matchingSectorPlaquetteTranslation S'.matching d).toEmbedding
  rw [Finset.map_map, Finset.map_map]
  congr 1
  apply Function.Embedding.ext
  intro q
  exact cylinderPlaquetteTransport_translate _ d q

end
end TiltedIsing.Impl.Ising

end
