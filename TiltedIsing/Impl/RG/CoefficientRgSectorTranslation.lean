-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CoefficientRgSectorOrientationCount

/-! # Translation of the exact-sector matching law -/

public section

namespace TiltedIsing.Impl.RG

open Lozenge
open scoped BigOperators Classical

noncomputable section

private theorem rgTranslateTorusVertex_neighbor (L : AddSubgroup HexCoord)
    (d : HexCoord ⧸ L) (v : QuotientHexVertex L) (i : Fin 3) :
    rgTranslateTorusVertex L d (quotientNeighbor L v i) =
      quotientNeighbor L (rgTranslateTorusVertex L d v) i := by
  rcases v with ⟨x, b⟩
  cases b <;> simp [rgTranslateTorusVertex, quotientNeighbor, add_right_comm]

/-- Quotient translation preserves the honeycomb graph and each neighbor label. -/
@[expose] def rgTorusTranslateGraph (L : AddSubgroup HexCoord) (d : HexCoord ⧸ L) :
    quotientHoneycomb L ≃g quotientHoneycomb L where
  toEquiv := (Equiv.addRight d).prodCongr (Equiv.refl Bool)
  map_rel_iff' := by
    intro v w
    change (∃ i, rgTranslateTorusVertex L d w =
      quotientNeighbor L (rgTranslateTorusVertex L d v) i) ↔
      ∃ i, w = quotientNeighbor L v i
    have hinj : Function.Injective (rgTranslateTorusVertex L d) :=
      ((Equiv.addRight d).prodCongr (Equiv.refl Bool)).injective
    constructor
    · rintro ⟨i, hi⟩
      exact ⟨i, hinj (hi.trans (rgTranslateTorusVertex_neighbor L d v i).symm)⟩
    · rintro ⟨i, rfl⟩
      exact ⟨i, rgTranslateTorusVertex_neighbor L d v i⟩

/-- Quotient translation of edge orbits preserves their orientation labels. -/
@[expose] def rgTorusTranslateOrbit (T : RGTorusShape) (d : HexCoord ⧸ rgPeriodLattice T.basis) :
    RGTorusEdgeOrbit T ≃ RGTorusEdgeOrbit T :=
  ((rgTorusTranslateGraph _ d).toEquiv.subtypeEquiv (p := fun v => v.2 = true)
    (q := fun v => v.2 = true) (fun _ => Iff.rfl)).prodCongr (Equiv.refl _)

private theorem rgTorusTranslateOrbit_support {T : RGTorusShape}
    (d : HexCoord ⧸ rgPeriodLattice T.basis) (e : RGTorusEdgeOrbit T) :
    rgTorusEdgeOrbitSupport (rgTorusTranslateOrbit T d e) =
      (rgTorusEdgeOrbitSupport e).map (rgTorusTranslateGraph _ d).toEquiv.toEmbedding := by
  rw [rgTorusEdgeOrbitSupport, rgTorusEdgeOrbitSupport, Finset.map_insert, Finset.map_singleton]
  change {rgTranslateTorusVertex _ d e.1.1,
    quotientNeighbor _ (rgTranslateTorusVertex _ d e.1.1) e.2} =
    {rgTranslateTorusVertex _ d e.1.1, rgTranslateTorusVertex _ d (quotientNeighbor _ e.1.1 e.2)}
  rw [rgTranslateTorusVertex_neighbor]

private theorem rgTorusTranslateOrbit_familySupport {T : RGTorusShape}
    (d : HexCoord ⧸ rgPeriodLattice T.basis) (E : Finset (RGTorusEdgeOrbit T)) :
    rgTorusEdgeFamilySupport (E.map (rgTorusTranslateOrbit T d).toEmbedding) =
      (rgTorusEdgeFamilySupport E).map (rgTorusTranslateGraph _ d).toEquiv.toEmbedding := by
  ext v
  simp only [rgTorusEdgeFamilySupport, Finset.mem_biUnion, Finset.mem_map,
    Equiv.toEmbedding_apply]
  constructor
  · rintro ⟨_, ⟨e, he, rfl⟩, hv⟩
    rw [rgTorusTranslateOrbit_support, Finset.mem_map] at hv
    exact ⟨_, ⟨e, he, hv.choose_spec.1⟩, hv.choose_spec.2⟩
  · rintro ⟨u, ⟨e, he, hu⟩, rfl⟩
    refine ⟨rgTorusTranslateOrbit T d e, ⟨e, he, rfl⟩, ?_⟩
    rw [rgTorusTranslateOrbit_support]
    exact Finset.mem_map.mpr ⟨u, hu, rfl⟩

private theorem rgTorusTranslateOrbit_isMatching_iff {T : RGTorusShape}
    (d : HexCoord ⧸ rgPeriodLattice T.basis) (E : Finset (RGTorusEdgeOrbit T)) :
    IsRGTorusEdgeMatching (E.map (rgTorusTranslateOrbit T d).toEmbedding) ↔
      IsRGTorusEdgeMatching E := by
  let f := rgTorusTranslateOrbit T d
  constructor
  · intro h e he g hg hne
    have hd := h (f e) (Finset.mem_map.mpr ⟨e, he, rfl⟩)
      (f g) (Finset.mem_map.mpr ⟨g, hg, rfl⟩) (f.injective.ne hne)
    rwa [rgTorusTranslateOrbit_support, rgTorusTranslateOrbit_support, Finset.disjoint_map] at hd
  · intro h e he g hg hne
    obtain ⟨e, heE, rfl⟩ := Finset.mem_map.mp he
    obtain ⟨g, hgE, rfl⟩ := Finset.mem_map.mp hg
    simp only [Equiv.toEmbedding_apply] at hne ⊢
    rw [rgTorusTranslateOrbit_support, rgTorusTranslateOrbit_support, Finset.disjoint_map]
    exact h e heE g hgE (fun h => hne (congrArg f h))

/-- Translating every occupied edge orbit is a permutation of finite patterns. -/
@[expose] def rgTorusTranslatePattern (T : RGTorusShape)
    (d : HexCoord ⧸ rgPeriodLattice T.basis) : RGTorusPattern T ≃ RGTorusPattern T :=
  (Equiv.finsetCongr (rgTorusTranslateOrbit T d)).subtypeEquiv fun E => by
    let G := quotientHoneycomb (rgPeriodLattice T.basis)
    let f := rgTorusTranslateGraph (rgPeriodLattice T.basis) d
    let E' := E.map (rgTorusTranslateOrbit T d).toEmbedding
    change (E.Nonempty ∧ IsRGTorusEdgeMatching E ∧
      (G.induce (rgTorusEdgeFamilySupport E : Set _)).Connected) ↔
      (E'.Nonempty ∧ IsRGTorusEdgeMatching E' ∧
        (G.induce (rgTorusEdgeFamilySupport E' : Set _)).Connected)
    have hconn : (G.induce (rgTorusEdgeFamilySupport E : Set _)).Connected ↔
        (G.induce (rgTorusEdgeFamilySupport E' : Set _)).Connected := by
      rw [show rgTorusEdgeFamilySupport E' = (rgTorusEdgeFamilySupport E).map
        f.toEquiv.toEmbedding from rgTorusTranslateOrbit_familySupport d E]
      have hb : Set.BijOn f (rgTorusEdgeFamilySupport E : Set _)
          (↑((rgTorusEdgeFamilySupport E).map f.toEquiv.toEmbedding) : Set _) := by
        rw [Finset.coe_map]
        exact f.toEquiv.injective.bijOn_image
      exact (f.induce hb).connected_iff
    exact and_congr Finset.map_nonempty.symm
      (and_congr (rgTorusTranslateOrbit_isMatching_iff d E).symm hconn)

/-- Translating every occupied edge orbit is a permutation of perfect matchings. -/
@[expose] def rgTorusTranslateMatching (T : RGTorusShape)
    (d : HexCoord ⧸ rgPeriodLattice T.basis) :
    RGTorusPerfectEdgeMatching T ≃ RGTorusPerfectEdgeMatching T :=
  (Equiv.finsetCongr (rgTorusTranslateOrbit T d)).subtypeEquiv fun E => by
    change IsRGTorusPerfectEdgeMatching E ↔
      IsRGTorusPerfectEdgeMatching (E.map (rgTorusTranslateOrbit T d).toEmbedding)
    unfold IsRGTorusPerfectEdgeMatching
    rw [rgTorusTranslateOrbit_isMatching_iff, rgTorusTranslateOrbit_familySupport]
    refine and_congr_right fun _ => ⟨?_, ?_⟩
    · intro h v
      let f := (rgTorusTranslateGraph (rgPeriodLattice T.basis) d).toEquiv
      exact Finset.mem_map.mpr ⟨f.symm v, h _, f.apply_symm_apply v⟩
    · intro h v
      let f := (rgTorusTranslateGraph (rgPeriodLattice T.basis) d).toEquiv
      simpa only [f.symm_apply_apply] using
        (Finset.mem_map_equiv.mp (h (f v)) : f.symm (f v) ∈ rgTorusEdgeFamilySupport E)

private theorem rgTorusTranslatePattern_support {T : RGTorusShape}
    (d : HexCoord ⧸ rgPeriodLattice T.basis) (P : RGTorusPattern T) :
    rgTorusPatternSupport (rgTorusTranslatePattern T d P) =
      (rgTorusPatternSupport P).map (rgTorusTranslateGraph _ d).toEquiv.toEmbedding :=
  rgTorusTranslateOrbit_familySupport d P.1

private theorem rgTorusTranslatePattern_related {T : RGTorusShape}
    (d : HexCoord ⧸ rgPeriodLattice T.basis) (P : RGTorusPattern T) :
    rgTorusTranslationRelated T P (rgTorusTranslatePattern T d P) := by
  refine ⟨d, ?_⟩
  change P.1.map (rgTorusTranslateOrbit T d).toEmbedding =
    P.1.image (rgTorusTranslateOrbit T d)
  exact Finset.map_eq_image _ _

private theorem rgTorusTranslateFamily_allowed_iff {T : RGTorusShape}
    (d : HexCoord ⧸ rgPeriodLattice T.basis) (M : RGTorusPerfectEdgeMatching T)
    (C : Finset (RGTorusPattern T)) :
    IsAllowedRGFamily (rgTorusTranslateMatching T d M).1
      (C.map (rgTorusTranslatePattern T d).toEmbedding) ↔ IsAllowedRGFamily M.1 C := by
  let f := rgTorusTranslatePattern T d
  constructor
  · intro h P hP
    have hp := h (f P) (Finset.mem_map.mpr ⟨P, hP, rfl⟩)
    refine ⟨Finset.map_subset_map.mp hp.1, ?_⟩
    intro Q hQ hPQ
    have hd := hp.2 (f Q) (Finset.mem_map.mpr ⟨Q, hQ, rfl⟩) (f.injective.ne hPQ)
    rwa [rgTorusTranslatePattern_support, rgTorusTranslatePattern_support,
      Finset.disjoint_map] at hd
  · intro h P hP
    obtain ⟨P, hPC, rfl⟩ := Finset.mem_map.mp hP
    refine ⟨Finset.map_subset_map.mpr (h P hPC).1, ?_⟩
    intro Q hQ hPQ
    obtain ⟨Q, hQC, rfl⟩ := Finset.mem_map.mp hQ
    simp only [Equiv.toEmbedding_apply] at hPQ ⊢
    rw [rgTorusTranslatePattern_support, rgTorusTranslatePattern_support, Finset.disjoint_map]
    exact (h P hPC).2 Q hQC (fun h => hPQ (congrArg f h))

/-- Translation preserves the actual completed matching weight. The map on
allowed families preserves pattern activities and all triangle incidences
(Definition 4.3 [`def:rg-admissible`]; the proof of Theorem 5.44 [`thm:fixed-sector-limit`]). -/
theorem rgTorusPatternCompletion_translate_matching
    {Ξ : Type} [TopologicalSpace Ξ] (F : RGAdmissible Ξ)
    {β : ℝ} (hβ : β ∈ F.betaRange) {ξ : Ξ} (hξ : ξ ∈ F.parameterRange)
    {T : RGTorusShape} (hT : T ∈ F.tori)
    (d : HexCoord ⧸ rgPeriodLattice T.basis) (M : RGTorusPerfectEdgeMatching T) :
    rgTorusPatternCompletion (F.torusCoefficient β ξ T hT) M.1 =
      rgTorusPatternCompletion (F.torusCoefficient β ξ T hT)
        (rgTorusTranslateMatching T d M).1 := by
  classical
  simp only [rgTorusPatternCompletion]
  apply Finset.sum_equiv (Equiv.finsetCongr (rgTorusTranslatePattern T d))
  · intro C
    rw [show Equiv.finsetCongr (rgTorusTranslatePattern T d) C =
      C.map (rgTorusTranslatePattern T d).toEmbedding from rfl]
    simpa only [Finset.mem_filter, Finset.mem_univ, true_and] using
      (rgTorusTranslateFamily_allowed_iff d M C).symm
  · intro C _
    rw [show Equiv.finsetCongr (rgTorusTranslatePattern T d) C =
      C.map (rgTorusTranslatePattern T d).toEmbedding from rfl, Finset.prod_map]
    exact Finset.prod_congr rfl fun P _ =>
      F.torus_translation_invariant β hβ ξ hξ T hT P _ (rgTorusTranslatePattern_related d P)

/-- Each exact-sector probability is unchanged by a quotient translation
(the proof of Theorem 5.44 [`thm:fixed-sector-limit`]). -/
theorem coefficientRgSectorLaw_translate_matching
    {Ξ : Type} [TopologicalSpace Ξ] (F : RGAdmissible Ξ)
    {β : ℝ} (hβ : β ∈ F.betaRange) {ξ : Ξ} (hξ : ξ ∈ F.parameterRange)
    {T : RGTorusShape} (hT : T ∈ F.tori) (k : Fin 3 → ℕ)
    (hk : ∃ M : RGTorusPerfectEdgeMatching T, rgTorusPerfectMatchingOrientationCounts M = k)
    (d : HexCoord ⧸ rgPeriodLattice T.basis) (M : RGTorusPerfectEdgeMatching T) :
    coefficientRgSectorLaw F hβ hξ T hT k hk (rgTorusTranslateMatching T d M) =
      coefficientRgSectorLaw F hβ hξ T hT k hk M := by
  have he : rgTorusPerfectMatchingOrientationCounts (rgTorusTranslateMatching T d M) =
      rgTorusPerfectMatchingOrientationCounts M := by
    funext i
    change ((M.1.map (rgTorusTranslateOrbit T d).toEmbedding).filter
      fun e => e.2 = i).card = (M.1.filter fun e => e.2 = i).card
    rw [Finset.filter_map, Finset.card_map]
    rfl
  rw [coefficientRgSectorLaw_apply, coefficientRgSectorLaw_apply]
  simp only [coefficientRgSectorWeight, he, ← rgTorusPatternCompletion_translate_matching F hβ hξ hT d M]

/-- The translated matching has the original direction at the translated
black site (the proof of Theorem 5.44 [`thm:fixed-sector-limit`]). -/
theorem rgTorusTranslateMatching_orientation_black {T : RGTorusShape}
    (d x : HexCoord ⧸ rgPeriodLattice T.basis) (M : RGTorusPerfectEdgeMatching T) :
    rgTorusPerfectMatchingOrientationAt (rgTorusTranslateMatching T d M) (x + d, true) =
      rgTorusPerfectMatchingOrientationAt M (x, true) := by
  let e := rgTorusPerfectMatchingIncidentEdge M (x, true)
  let N := rgTorusTranslateMatching T d M
  let v := (x + d, true)
  have hs := rgTorusPerfectMatchingIncidentEdge_mem N v
  have he := rgTorusPerfectMatchingIncidentEdge_mem M (x, true)
  have hm : rgTorusTranslateOrbit T d e ∈ N.1 := Finset.mem_map.mpr ⟨e, he.1, rfl⟩
  have hv : v ∈ rgTorusEdgeOrbitSupport (rgTorusTranslateOrbit T d e) := by
    rw [rgTorusTranslateOrbit_support]
    exact Finset.mem_map.mpr ⟨(x, true), he.2, rfl⟩
  have hi := rgTorusPerfectMatching_incident_edge_unique N hs.1 hm hs.2 hv
  change (rgTorusPerfectMatchingIncidentEdge N v).2 = e.2
  rw [hi]
  rfl

/-- The marginal probability of an orientation at any black site in an
attainable sector is its prescribed count divided by the number of black
sites (the proof of Theorem 5.44 [`thm:fixed-sector-limit`]). -/
theorem coefficientRgSectorLaw_blackSiteMarginal
    {Ξ : Type} [TopologicalSpace Ξ] (F : RGAdmissible Ξ)
    {β : ℝ} (hβ : β ∈ F.betaRange) {ξ : Ξ} (hξ : ξ ∈ F.parameterRange)
    (T : RGTorusShape) [Fintype (HexCoord ⧸ rgPeriodLattice T.basis)]
    [Fintype (RGTorusPerfectEdgeMatching T)] (hT : T ∈ F.tori)
    (k : Fin 3 → ℕ)
    (hk : ∃ M : RGTorusPerfectEdgeMatching T, rgTorusPerfectMatchingOrientationCounts M = k)
    (i : Fin 3) (x : HexCoord ⧸ rgPeriodLattice T.basis) :
    let p := coefficientRgSectorLaw F hβ hξ T hT k hk
    (∑ M : RGTorusPerfectEdgeMatching T,
      if rgTorusPerfectMatchingOrientationAt M (x, true) = i then (p M).toReal else 0) =
      (k i : ℝ) / Fintype.card (HexCoord ⧸ rgPeriodLattice T.basis) := by
  classical
  intro p
  let mass (y : HexCoord ⧸ rgPeriodLattice T.basis) : ℝ :=
    ∑ M : RGTorusPerfectEdgeMatching T,
      if rgTorusPerfectMatchingOrientationAt M (y, true) = i then (p M).toReal else 0
  change mass x = _
  have ht (y : HexCoord ⧸ rgPeriodLattice T.basis) : mass x = mass y := by
    let d := y - x
    have hd : x + d = y := by dsimp [d]; abel
    unfold mass
    apply Fintype.sum_equiv (rgTorusTranslateMatching T d)
    intro M
    rw [← hd, rgTorusTranslateMatching_orientation_black]
    rw [coefficientRgSectorLaw_translate_matching F hβ hξ hT k hk d M]
  have hs : ∑ y, mass y = k i :=
    coefficientRgSectorLaw_sum_blackSiteMarginals F hβ hξ T hT k hk i
  simp only [← ht, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hs
  apply (eq_div_iff (by positivity)).mpr
  rwa [mul_comm]

end

end TiltedIsing.Impl.RG
