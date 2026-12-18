-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.OverlappingWitnessBerezinForcedMatching
public import TiltedIsing.Impl.RG.OverlappingWitnessInsertion

import Mathlib.Tactic

/-!
# Berezin identity for the marked-union monomial

This module combines the source expansion of `e^{V_β}` with labelled forced-edge completion
(the proof of Lemma 5.45 [`lem:overlapping-witness-insertion`]).
-/

@[expose] public section

namespace TiltedIsing.Impl.RG

open TiltedIsing.Impl.Grassmann
open TiltedIsing.Impl.Dimers
open TiltedIsing.Impl.Lozenge
open Classical

/-- The labelled edge list of a selected finite family of torus patterns. -/
noncomputable def rgInsertedPatternFamilyEdgeList {T : RGTorusShape}
    (C : Finset (RGTorusPattern T)) : List (RGTorusEdgeOrbit T) :=
  (((Finset.univ : Finset (RGTorusPattern T)).toList.filter (fun P => P ∈ C)).flatMap
    fun P => P.1.toList)

/-- Flattening a pattern family before recording its edge labels gives the pair list used in the
source monomial. -/
theorem rgInsertedPatternFamilyPairList_eq_edgeList_map {T : RGTorusShape}
    (C : Finset (RGTorusPattern T)) :
    rgInsertedPatternFamilyPairList C =
      (rgInsertedPatternFamilyEdgeList C).map rgBerezinOrbitPair := by
  simp [rgInsertedPatternFamilyPairList, rgInsertedPatternFamilyEdgeList,
    rgInsertedPatternPairList, List.map_flatMap]

/-- The coefficient product of a selected pattern family, without its edge weights. -/
noncomputable def rgInsertedPatternFamilyActivity {Ξ : Type} [TopologicalSpace Ξ]
    {T : RGTorusShape} (D : RGAdmissible Ξ) (β : ℝ) (ξ : Ξ)
    (hT : T ∈ D.tori) (C : Finset (RGTorusPattern T)) : ℂ :=
  ∏ P ∈ C, (D.torusCoefficient β ξ T hT P : ℂ)

/-- The selected-family scalar separates into its source activities and one coefficient for each
labelled edge, including distinct labels for parallel quotient edges. -/
theorem rgInsertedPatternFamilyScalar_eq_activity_mul_edgeWeights {Ξ : Type}
    [TopologicalSpace Ξ] {T : RGTorusShape} (D : RGAdmissible Ξ)
    (β : ℝ) (ξ : Ξ) (hT : T ∈ D.tori) (w : LiquidHoneycombWeights)
    (y : Fin 3 → ℂ) (C : Finset (RGTorusPattern T)) :
    rgInsertedPatternFamilyScalar D β ξ hT w y C =
      rgInsertedPatternFamilyActivity D β ξ hT C *
        ((rgInsertedPatternFamilyEdgeList C).map
          (rgBerezinEdgeCoefficient T w y)).prod := by
  classical
  unfold rgInsertedPatternFamilyScalar rgInsertedPatternFamilyActivity
  let ps := (Finset.univ : Finset (RGTorusPattern T)).toList.filter (fun P => P ∈ C)
  change (ps.map (rgInsertedPatternScalar D β ξ hT w y)).prod = _
  unfold rgInsertedPatternScalar
  rw [List.prod_map_mul]
  have hnodup : ps.Nodup := by
    exact (Finset.nodup_toList _).filter _
  have hset : ps.toFinset = C := by
    ext P
    simp [ps]
  have hcoeff : (ps.map fun P => (D.torusCoefficient β ξ T hT P : ℂ)).prod =
      ∏ P ∈ C, (D.torusCoefficient β ξ T hT P : ℂ) := by
    rw [← List.prod_toFinset _ hnodup, hset]
  have hedgeEach (P : RGTorusPattern T) :
      (∏ e ∈ P.1, rgBerezinEdgeCoefficient T w y e) =
        (P.1.toList.map (rgBerezinEdgeCoefficient T w y)).prod := by
    rw [← List.prod_toFinset _ (Finset.nodup_toList P.1)]
    simp only [Finset.toList_toFinset]
  have hedgeList :
      (ps.map fun P => (P.1.toList.map (rgBerezinEdgeCoefficient T w y)).prod).prod =
        ((ps.flatMap fun P => P.1.toList).map (rgBerezinEdgeCoefficient T w y)).prod := by
    induction ps with
    | nil => simp
    | cons P ps ih =>
        simp only [List.map_cons, List.prod_cons, List.flatMap_cons, List.map_append,
          List.prod_append]
        rw [ih]
  rw [hcoeff]
  simp only [rgInsertedPatternFamilyEdgeList]
  rw [← hedgeList]
  apply congrArg (fun z : ℂ => (∏ P ∈ C, (D.torusCoefficient β ξ T hT P : ℂ)) * z)
  apply congrArg List.prod
  apply List.map_congr_left
  intro P hP
  exact hedgeEach P

/-- A matching and selected family complete the inserted monomial when their concatenated
labelled edge list has distinct black rows and every listed edge belongs to the matching. This
is the finite Grassmann nilpotency and matching-extension condition in the proof of Lemma 5.45 [`lem:overlapping-witness-insertion`]. -/
def IsRGBerezinInsertionCompletion {T : RGTorusShape}
    (U : Finset (RGTorusEdgeOrbit T)) (C : Finset (RGTorusPattern T))
    (M : RGTorusPerfectEdgeMatching T) : Prop :=
  let l := U.toList ++ rgInsertedPatternFamilyEdgeList C
  ((l.map rgBerezinOrbitPair).map Prod.fst).Nodup ∧ ∀ e ∈ l, e ∈ M.1

/-- The inserted marked-union monomial followed by one selected interaction family is the scalar
activity times the ordered labelled-edge monomial for their concatenated edge list. -/
theorem rgBerezin_markedMonomial_family_factor {Ξ : Type} [TopologicalSpace Ξ]
    {T : RGTorusShape} (D : RGAdmissible Ξ) (β : ℝ) (ξ : Ξ)
    (hT : T ∈ D.tori) (w : LiquidHoneycombWeights) (y : Fin 3 → ℂ)
    (b : ℂ) (U : Finset (RGTorusEdgeOrbit T))
    (C : Finset (RGTorusPattern T)) :
    (b • (U.toList.map (rgBerezinEdgeTerm T w y (fun _ => 0))).prod) *
        rgInsertedPatternFamilyTerm D β ξ hT w y (fun _ => 0) C =
      ((b * rgInsertedPatternFamilyActivity D β ξ hT C) *
        ((U.toList ++ rgInsertedPatternFamilyEdgeList C).map
          (rgBerezinEdgeCoefficient T w y)).prod) •
        (((U.toList ++ rgInsertedPatternFamilyEdgeList C).map rgBerezinOrbitPair).map
          (fun p => pair p.1 p.2)).prod := by
  classical
  let u := U.toList
  let v := rgInsertedPatternFamilyEdgeList C
  let l := u ++ v
  let a := rgBerezinEdgeCoefficient T w y
  let pairProduct (q : List (RGTorusEdgeOrbit T)) :=
    ((q.map rgBerezinOrbitPair).map fun p => pair p.1 p.2).prod
  have hu : (u.map (rgBerezinEdgeTerm T w y (fun _ => 0))).prod =
      (u.map a).prod • pairProduct u := by
    rw [rgBerezinEdgeTermList_factor]
    simp only [Complex.exp_zero, mul_one]
    rw [← List.prod_toFinset (rgBerezinEdgeCoefficient T w y)
      (Finset.nodup_toList U)]
    congr 1
    change (List.map (fun e => pair
        ((rgBerezinCoordinateIndex T).symm (rgBerezinBlackEndpoint e).1)
        ((rgBerezinCoordinateIndex T).symm (rgBerezinWhiteEndpoint e).1)) u).prod =
      (List.map (fun p => pair p.1 p.2)
        (List.map rgBerezinOrbitPair u)).prod
    rw [List.map_map]
    apply congrArg List.prod
    apply List.map_congr_left
    intro e he
    rfl
  have hv : rgInsertedPatternFamilyTerm D β ξ hT w y (fun _ => 0) C =
      rgInsertedPatternFamilyScalar D β ξ hT w y C • pairProduct v := by
    rw [rgInsertedPatternFamilyTerm_eq_scalar_pairProduct,
      rgInsertedPatternFamilyPairList_eq_edgeList_map]
  rw [hu, hv, rgInsertedPatternFamilyScalar_eq_activity_mul_edgeWeights]
  have hpair : pairProduct u * pairProduct v = pairProduct l := by
    simp [pairProduct, l, List.map_append, List.prod_append]
  have hweights : (u.map a).prod * (v.map a).prod = (l.map a).prod := by
    simp [l, List.map_append, List.prod_append]
  change (b • ((u.map a).prod • pairProduct u)) *
      ((rgInsertedPatternFamilyActivity D β ξ hT C * (v.map a).prod) • pairProduct v) = _
  calc
    (b • ((u.map a).prod • pairProduct u)) *
        ((rgInsertedPatternFamilyActivity D β ξ hT C * (v.map a).prod) • pairProduct v) =
      ((b * (u.map a).prod) • pairProduct u) *
        ((rgInsertedPatternFamilyActivity D β ξ hT C * (v.map a).prod) • pairProduct v) := by
          rw [smul_smul]
    _ = (b * (u.map a).prod) •
        (pairProduct u * ((rgInsertedPatternFamilyActivity D β ξ hT C *
          (v.map a).prod) • pairProduct v)) := by
          rw [smul_mul_assoc]
    _ = (b * (u.map a).prod) •
        ((rgInsertedPatternFamilyActivity D β ξ hT C * (v.map a).prod) •
          (pairProduct u * pairProduct v)) := by
          rw [mul_smul_comm]
    _ = ((b * rgInsertedPatternFamilyActivity D β ξ hT C) *
        (l.map a).prod) • pairProduct l := by
          rw [smul_smul, hpair]
          apply congrArg (fun c : ℂ => c • pairProduct l)
          calc
            (b * (u.map a).prod) *
                (rgInsertedPatternFamilyActivity D β ξ hT C * (v.map a).prod) =
              (b * rgInsertedPatternFamilyActivity D β ξ hT C) *
                ((u.map a).prod * (v.map a).prod) := by ring
            _ = (b * rgInsertedPatternFamilyActivity D β ξ hT C) * (l.map a).prod := by
              rw [hweights]

/-- The unnormalized Berezin integral with the marked-union monomial is the sum over labelled
perfect matchings and selected pattern families whose forced edges complete that monomial
(the proof of Lemma 5.45 [`lem:overlapping-witness-insertion`]). -/
theorem overlappingWitnessInsertion_berezinInsertion {Ξ : Type} [TopologicalSpace Ξ]
    (D : RGAdmissible Ξ) (marked : RGMarkedWitnessBounds D)
    (β : ℝ) (hβ : β ∈ D.betaRange) (ξ : Ξ) (hξ : ξ ∈ D.parameterRange)
    (T : RGTorusShape) (hT : T ∈ D.tori)
    (x : QuotientHexVertex (rgPeriodLattice T.basis)) (s : ℕ) (hs : 1 ≤ s)
    (w : LiquidHoneycombWeights) (y : Fin 3 → ℂ)
    (U : Finset (RGTorusEdgeOrbit T)) (hU : IsConnectedRGPartialMatching U) :
    berezin (Fintype.card (HexCoord ⧸ rgPeriodLattice T.basis))
        ((((markedUnionCoefficient D marked β hβ ξ hξ T hT x s hs U hU : ℝ) : ℂ) •
          (U.toList.map (rgBerezinEdgeTerm T w y (fun _ => 0))).prod) *
          IsNilpotent.exp
            (rgBerezinFreeSource T w y (fun _ => 0) +
              rgBerezinPatternPotential D β ξ T hT w y (fun _ => 0))) =
      ∑ M : RGTorusPerfectEdgeMatching T,
        ∑ C : Finset (RGTorusPattern T),
          if IsRGBerezinInsertionCompletion U C M then
            ((markedUnionCoefficient D marked β hβ ξ hξ T hT x s hs U hU : ℝ) : ℂ) *
              rgInsertedPatternFamilyActivity D β ξ hT C *
                rgBerezinMatchingSign M * rgBerezinMatchingEdgeWeight w y M
          else 0 := by
  classical
  let n := Fintype.card (HexCoord ⧸ rgPeriodLattice T.basis)
  let b : ℂ := (markedUnionCoefficient D marked β hβ ξ hξ T hT x s hs U hU : ℝ)
  let a : RGTorusEdgeOrbit T → ℂ := rgBerezinEdgeCoefficient T w y
  let K := rgBerezinWeightedKernel a
  let I := b • (U.toList.map (rgBerezinEdgeTerm T w y (fun _ => 0))).prod
  have hK : rgBerezinTorusKernel w y = K := by
    ext row col
    rw [rgBerezinTorusKernel_apply_eq_directions]
    rfl
  have hsource := rgBerezin_fixedInsertion_source_expansion D β ξ hT w y K hK I
  change berezin n
      ((b • (U.toList.map (rgBerezinEdgeTerm T w y (fun _ => 0))).prod) *
        IsNilpotent.exp
          (rgBerezinFreeSource T w y (fun _ => 0) +
            rgBerezinPatternPotential D β ξ T hT w y (fun _ => 0))) = _
  rw [hsource]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro C hC
  simp only [IsRGBerezinInsertionCompletion]
  rw [show (b • (U.toList.map (rgBerezinEdgeTerm T w y (fun _ => 0))).prod) *
      rgInsertedPatternFamilyTerm D β ξ hT w y (fun _ => 0) C =
        ((b * rgInsertedPatternFamilyActivity D β ξ hT C) *
          ((U.toList ++ rgInsertedPatternFamilyEdgeList C).map a).prod) •
          (((U.toList ++ rgInsertedPatternFamilyEdgeList C).map rgBerezinOrbitPair).map
            (fun p => pair p.1 p.2)).prod by
    simpa [b, a] using
      rgBerezin_markedMonomial_family_factor D β ξ hT w y b U C]
  rw [rgBerezin_forcedEdgeList_integral]
  apply Finset.sum_congr rfl
  intro M hM
  by_cases hc :
      (((((U.toList ++ rgInsertedPatternFamilyEdgeList C).map rgBerezinOrbitPair).map
        Prod.fst).Nodup) ∧
        ∀ e ∈ U.toList ++ rgInsertedPatternFamilyEdgeList C, e ∈ M.1)
  · simp [hc, b, a, rgBerezinMatchingSign, rgBerezinMatchingEdgeWeight]
  · simp [hc, b, a, rgBerezinMatchingSign, rgBerezinMatchingEdgeWeight]

/-! ### Statement — `lem:overlapping-witness-insertion#berezin-insertion`

Lean statement, verbatim:

```lean
theorem overlappingWitnessInsertion_berezinInsertion {Ξ : Type} [TopologicalSpace Ξ]
    (D : RGAdmissible Ξ) (marked : RGMarkedWitnessBounds D)
    (β : ℝ) (hβ : β ∈ D.betaRange) (ξ : Ξ) (hξ : ξ ∈ D.parameterRange)
    (T : RGTorusShape) (hT : T ∈ D.tori)
    (x : QuotientHexVertex (rgPeriodLattice T.basis)) (s : ℕ) (hs : 1 ≤ s)
    (w : LiquidHoneycombWeights) (y : Fin 3 → ℂ)
    (U : Finset (RGTorusEdgeOrbit T)) (hU : IsConnectedRGPartialMatching U) :
    berezin (Fintype.card (HexCoord ⧸ rgPeriodLattice T.basis))
        ((((markedUnionCoefficient D marked β hβ ξ hξ T hT x s hs U hU : ℝ) : ℂ) •
          (U.toList.map (rgBerezinEdgeTerm T w y (fun _ => 0))).prod) *
          IsNilpotent.exp
            (rgBerezinFreeSource T w y (fun _ => 0) +
              rgBerezinPatternPotential D β ξ T hT w y (fun _ => 0))) =
      ∑ M : RGTorusPerfectEdgeMatching T,
        ∑ C : Finset (RGTorusPattern T),
          if IsRGBerezinInsertionCompletion U C M then
            ((markedUnionCoefficient D marked β hβ ξ hξ T hT x s hs U hU : ℝ) : ℂ) *
              rgInsertedPatternFamilyActivity D β ξ hT C *
                rgBerezinMatchingSign M * rgBerezinMatchingEdgeWeight w y M
          else 0
```

- Source coefficient family `c(P)` is independent of edge weights and sources: `D` is an
  `RGAdmissible` family whose `torusCoefficient` has no `w` or `y` argument (the proof of Lemma 5.45 [`lem:overlapping-witness-insertion`]).
- The coefficient `b_{x,s}(U)`: the left scalar is `markedUnionCoefficient` with fixed `x,s`
  and connected `U` (the proof of Lemma 5.45 [`lem:overlapping-witness-insertion`], using the definition at eq. (5.58) [`eq:marked-union-coefficient`]).
- Quantification over every matching and connected partial matching: `M` is summed over all
  labelled perfect matchings, while `U` and `hU` are arbitrary connected partial-match data
  (the proof of Lemma 5.45 [`lem:overlapping-witness-insertion`]).
- The unnormalized integral of `e^{free+V_β} b(U) Ψ_U`: the left side is the Berezin integral
  of the zero-source forced edge monomial times the nilpotent exponential (the proof of Lemma 5.45 [`lem:overlapping-witness-insertion`]).
- Pattern families missing `S(U)` and each other: `C` is summed over every finite family, and
  `IsRGBerezinInsertionCompletion` retains it exactly when its labelled edges together with `U`
  have distinct black rows and lie in `M`; this is the finite forced-pair completion condition
  for the surviving nilpotent monomials (the proof of Lemma 5.45 [`lem:overlapping-witness-insertion`]).
- Product of pattern activities, one Kasteleyn coefficient per edge of `M`, and matching sign:
  the right side factors the family activity, labelled matching edge product, and determinant
  sign (the proof of Lemma 5.45 [`lem:overlapping-witness-insertion`]).
- Singular twists: the statement has no determinant inverse or nonsingularity premise, as the
  source says the identity is a polynomial identity valid at singular twists (the proof of Lemma 5.45 [`lem:overlapping-witness-insertion`]).
-/

end TiltedIsing.Impl.RG
