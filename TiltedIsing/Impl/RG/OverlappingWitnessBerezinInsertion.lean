-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Dimers.PatternAlgebraBerezin
public import TiltedIsing.Impl.Dimers.PatternAlgebraIdentity
public import TiltedIsing.Impl.RG.OverlappingWitnessInsertion
public import TiltedIsing.Impl.RG.RGBerezin
public import TiltedIsing.Impl.RG.PropFermionInput

import Mathlib.Tactic

/-!
# Berezin insertion for overlapping witnesses

This module extends the finite pair-insertion calculation to the torus-labelled pattern family
used by `lem:overlapping-witness-insertion` (the proof of Lemma 5.45 [`lem:overlapping-witness-insertion`]).
-/

@[expose] public section

namespace TiltedIsing.Impl.RG

open TiltedIsing.Impl.Grassmann
open TiltedIsing.Impl.Dimers
open TiltedIsing.Impl.Lozenge
open Classical

private theorem rgList_prod_one_add_eq_powerset {α R : Type*} [DecidableEq α] [Ring R]
    (l : List α) (hl : l.Nodup) (f : α → R) :
    (l.map fun a => 1 + f a).prod =
      ∑ C ∈ l.toFinset.powerset, ((l.filter fun a => a ∈ C).map f).prod := by
  induction l with
  | nil => simp
  | cons a l ih =>
      have ha : a ∉ l.toFinset := by
        intro h
        exact (List.nodup_cons.mp hl).1 (List.mem_toFinset.mp h)
      have htail := ih (List.nodup_cons.mp hl).2
      simp only [List.map_cons, List.prod_cons, List.toFinset_cons] at htail ⊢
      rw [Finset.sum_powerset_insert ha]
      simp only [List.filter_cons]
      have hleft : ∀ C ∈ l.toFinset.powerset,
          ((if a ∈ C then a :: l.filter (fun x => x ∈ C) else
            l.filter (fun x => x ∈ C)).map f).prod =
          ((l.filter (fun x => x ∈ C)).map f).prod := by
        intro C hC
        have hac : a ∉ C := fun hac => ha (Finset.mem_powerset.mp hC hac)
        simp [hac]
      have hright : ∀ C ∈ l.toFinset.powerset,
          ((if a ∈ insert a C then a :: l.filter (fun x => x ∈ insert a C) else
            l.filter (fun x => x ∈ insert a C)).map f).prod =
          f a * ((l.filter (fun x => x ∈ C)).map f).prod := by
        intro C hC
        have hac : a ∉ C := fun hac => ha (Finset.mem_powerset.mp hC hac)
        have hfilter : l.filter (fun x => x = a ∨ x ∈ C) =
            l.filter (fun x => x ∈ C) := by
          apply List.filter_congr
          intro x hx
          have hxa : x ≠ a := by
            intro hxa
            subst x
            exact ha (List.mem_toFinset.mpr hx)
          simp [hxa]
        rw [if_pos (Finset.mem_insert_self a C)]
        simp only [List.map_cons, List.prod_cons, Finset.mem_insert]
        rw [hfilter]
      have hs₁ := Finset.sum_congr rfl hleft
      have hs₂ := Finset.sum_congr rfl hright
      simp only [decide_eq_true_eq] at hs₁ hs₂ ⊢
      calc
        (1 + f a) * (l.map fun a => 1 + f a).prod =
            (l.map fun a => 1 + f a).prod +
              f a * (l.map fun a => 1 + f a).prod := by
                rw [add_mul, one_mul]
        _ = (∑ C ∈ l.toFinset.powerset,
              ((l.filter fun a => a ∈ C).map f).prod) +
              f a * (∑ C ∈ l.toFinset.powerset,
                ((l.filter fun a => a ∈ C).map f).prod) := by rw [htail]
        _ = (∑ C ∈ l.toFinset.powerset,
              ((l.filter fun a => a ∈ C).map f).prod) +
              ∑ C ∈ l.toFinset.powerset,
                f a * ((l.filter fun a => a ∈ C).map f).prod := by rw [Finset.mul_sum]
        _ = _ := by rw [← hs₁, ← hs₂]

/-- The interaction monomial attached to one orientation-labelled torus pattern. Its edge list
retains parallel edge-orbit labels (the proof of Lemma 5.45 [`lem:overlapping-witness-insertion`]). -/
noncomputable def rgInsertedPatternTerm {Ξ : Type} [TopologicalSpace Ξ]
    {T : RGTorusShape} (D : RGAdmissible Ξ) (β : ℝ) (ξ : Ξ)
    (hT : T ∈ D.tori) (w : LiquidHoneycombWeights) (y : Fin 3 → ℂ)
    (A : RGTorusEdgeOrbit T → ℂ) (P : RGTorusPattern T) :
    Algebra (Fintype.card (HexCoord ⧸ rgPeriodLattice T.basis)) :=
  ((D.torusCoefficient β ξ T hT P : ℝ) : ℂ) •
    (P.1.toList.map (rgBerezinEdgeTerm T w y A)).prod

/-- The ordered Grassmann product selected by a finite family of torus patterns. -/
noncomputable def rgInsertedPatternFamilyTerm {Ξ : Type} [TopologicalSpace Ξ]
    {T : RGTorusShape} (D : RGAdmissible Ξ) (β : ℝ) (ξ : Ξ)
    (hT : T ∈ D.tori) (w : LiquidHoneycombWeights) (y : Fin 3 → ℂ)
    (A : RGTorusEdgeOrbit T → ℂ) (C : Finset (RGTorusPattern T)) :
    Algebra (Fintype.card (HexCoord ⧸ rgPeriodLattice T.basis)) :=
  (((Finset.univ : Finset (RGTorusPattern T)).toList.filter (fun P => P ∈ C)).map
    (rgInsertedPatternTerm D β ξ hT w y A)).prod

private theorem rgBerezinEdgeTerm_commute {T : RGTorusShape}
    (w : LiquidHoneycombWeights) (y : Fin 3 → ℂ)
    (A : RGTorusEdgeOrbit T → ℂ) (e : RGTorusEdgeOrbit T)
    (F : Algebra (Fintype.card (HexCoord ⧸ rgPeriodLattice T.basis))) :
    Commute (rgBerezinEdgeTerm T w y A e) F := by
  unfold rgBerezinEdgeTerm
  exact (pair_commute _ _ F).smul_left _

private theorem rgBerezinEdgeTerm_sq_zero {T : RGTorusShape}
    (w : LiquidHoneycombWeights) (y : Fin 3 → ℂ)
    (A : RGTorusEdgeOrbit T → ℂ) (e : RGTorusEdgeOrbit T) :
    (rgBerezinEdgeTerm T w y A e) ^ 2 = 0 := by
  change ((rgBerezinEdgeCoefficient T w y e * Complex.exp (A e)) •
    pair ((rgBerezinCoordinateIndex T).symm (rgBerezinBlackEndpoint e).1)
      ((rgBerezinCoordinateIndex T).symm (rgBerezinWhiteEndpoint e).1)) ^ 2 = 0
  rw [pow_two]
  have hp := bipartitePair_sq_zero ((rgBerezinCoordinateIndex T).symm
    (rgBerezinBlackEndpoint e).1, (rgBerezinCoordinateIndex T).symm
    (rgBerezinWhiteEndpoint e).1)
  have hp' : (pair ((rgBerezinCoordinateIndex T).symm
      (rgBerezinBlackEndpoint e).1)
      ((rgBerezinCoordinateIndex T).symm (rgBerezinWhiteEndpoint e).1) :
      Algebra (Fintype.card (HexCoord ⧸ rgPeriodLattice T.basis))) ^ 2 = 0 := by
    simpa using hp
  calc
    _ = ((rgBerezinEdgeCoefficient T w y e * Complex.exp (A e)) ^ 2) •
          (pair ((rgBerezinCoordinateIndex T).symm (rgBerezinBlackEndpoint e).1)
            ((rgBerezinCoordinateIndex T).symm (rgBerezinWhiteEndpoint e).1) *
            pair ((rgBerezinCoordinateIndex T).symm (rgBerezinBlackEndpoint e).1)
              ((rgBerezinCoordinateIndex T).symm (rgBerezinWhiteEndpoint e).1)) := by
            simp only [smul_mul_assoc, mul_smul_comm, smul_smul]
            ring_nf
    _ = 0 := by rw [← pow_two, hp']; simp

private theorem rgBerezinEdgeTermList_commute {T : RGTorusShape}
    (w : LiquidHoneycombWeights) (y : Fin 3 → ℂ)
    (A : RGTorusEdgeOrbit T → ℂ) (l : List (RGTorusEdgeOrbit T))
    (F : Algebra (Fintype.card (HexCoord ⧸ rgPeriodLattice T.basis))) :
    Commute ((l.map (rgBerezinEdgeTerm T w y A)).prod) F := by
  induction l with
  | nil => simp
  | cons e l ih =>
      simp only [List.map_cons, List.prod_cons]
      exact (rgBerezinEdgeTerm_commute w y A e F).mul_left ih

private theorem rgInsertedPatternTerm_commute {Ξ : Type} [TopologicalSpace Ξ]
    {T : RGTorusShape} (D : RGAdmissible Ξ) (β : ℝ) (ξ : Ξ)
    (hT : T ∈ D.tori) (w : LiquidHoneycombWeights) (y : Fin 3 → ℂ)
    (A : RGTorusEdgeOrbit T → ℂ) (P : RGTorusPattern T)
    (F : Algebra (Fintype.card (HexCoord ⧸ rgPeriodLattice T.basis))) :
    Commute (rgInsertedPatternTerm D β ξ hT w y A P) F := by
  unfold rgInsertedPatternTerm
  exact (rgBerezinEdgeTermList_commute w y A P.1.toList F).smul_left _

private theorem rgInsertedPatternTerm_sq_zero {Ξ : Type} [TopologicalSpace Ξ]
    {T : RGTorusShape} (D : RGAdmissible Ξ) (β : ℝ) (ξ : Ξ)
    (hT : T ∈ D.tori) (w : LiquidHoneycombWeights) (y : Fin 3 → ℂ)
    (A : RGTorusEdgeOrbit T → ℂ) (P : RGTorusPattern T) :
    (rgInsertedPatternTerm D β ξ hT w y A P) ^ 2 = 0 := by
  have hne : P.1.toList ≠ [] := by
    intro h
    exact P.2.1.ne_empty (Finset.toList_eq_nil.mp h)
  cases hlist : P.1.toList with
  | nil => exact (hne hlist).elim
  | cons e l =>
      have hterm := rgBerezinEdgeTerm_sq_zero w y A e
      have hcentral := rgBerezinEdgeTerm_commute w y A e
        ((l.map (rgBerezinEdgeTerm T w y A)).prod)
      unfold rgInsertedPatternTerm
      simp only [hlist, List.map_cons, List.prod_cons]
      have hprod : (rgBerezinEdgeTerm T w y A e *
          (l.map (rgBerezinEdgeTerm T w y A)).prod) ^ 2 = 0 := by
        rw [pow_two]
        calc
          (rgBerezinEdgeTerm T w y A e * (l.map (rgBerezinEdgeTerm T w y A)).prod) *
              (rgBerezinEdgeTerm T w y A e * (l.map (rgBerezinEdgeTerm T w y A)).prod) =
              rgBerezinEdgeTerm T w y A e *
                ((l.map (rgBerezinEdgeTerm T w y A)).prod *
                  rgBerezinEdgeTerm T w y A e) *
                (l.map (rgBerezinEdgeTerm T w y A)).prod := by noncomm_ring
          _ = rgBerezinEdgeTerm T w y A e *
                (rgBerezinEdgeTerm T w y A e *
                  (l.map (rgBerezinEdgeTerm T w y A)).prod) *
                (l.map (rgBerezinEdgeTerm T w y A)).prod := by
                  rw [← hcentral.eq]
          _ = (rgBerezinEdgeTerm T w y A e * rgBerezinEdgeTerm T w y A e) *
                ((l.map (rgBerezinEdgeTerm T w y A)).prod *
                  (l.map (rgBerezinEdgeTerm T w y A)).prod) := by noncomm_ring
          _ = 0 := by rw [← pow_two, hterm, zero_mul]
      let c : ℂ := (D.torusCoefficient β ξ T hT P : ℝ)
      let v : Algebra (Fintype.card (HexCoord ⧸ rgPeriodLattice T.basis)) :=
        rgBerezinEdgeTerm T w y A e * (l.map (rgBerezinEdgeTerm T w y A)).prod
      have hv : v * v = 0 := by simpa [v, pow_two] using hprod
      change (c • v) ^ 2 = 0
      rw [pow_two]
      calc
        (c • v) * (c • v) = (c * c) • (v * v) := by
          simp only [smul_mul_assoc, mul_smul_comm, smul_smul]
        _ = 0 := by rw [hv]; simp

private theorem rgFactorialInv_smul_eq_complex {n : ℕ} (k : ℕ) (x : Algebra n) :
    ((Nat.factorial k : ℚ)⁻¹) • x = ((Nat.factorial k : ℂ)⁻¹) • x := by
  let q : ℚ := (Nat.factorial k : ℚ)⁻¹
  have hcast : (q : ℂ) = (Nat.factorial k : ℂ)⁻¹ := by
    simp [q]
  calc
    ((Nat.factorial k : ℚ)⁻¹) • x = q • x := by rfl
    _ = (q : ℂ) • x := (grassmann_rat_smul q x).symm
    _ = ((Nat.factorial k : ℂ)⁻¹) • x := by rw [hcast]

/-- The interaction potential exponent expands into finite torus-pattern families. The proof
uses only the even, square-zero pattern monomials and is valid for labelled parallel edge-orbits. -/
theorem rgBerezinPatternPotential_eq_family_sum {Ξ : Type} [TopologicalSpace Ξ]
    {T : RGTorusShape} (D : RGAdmissible Ξ) (β : ℝ) (ξ : Ξ)
    (hT : T ∈ D.tori) (w : LiquidHoneycombWeights) (y : Fin 3 → ℂ)
    (A : RGTorusEdgeOrbit T → ℂ) :
    IsNilpotent.exp (rgBerezinPatternPotential D β ξ T hT w y A) =
      ∑ C : Finset (RGTorusPattern T),
        rgInsertedPatternFamilyTerm D β ξ hT w y A C := by
  classical
  let patterns := (Finset.univ : Finset (RGTorusPattern T)).toList
  let l := patterns.map (rgInsertedPatternTerm D β ξ hT w y A)
  have hsum : l.sum = rgBerezinPatternPotential D β ξ T hT w y A := by
    dsimp [l, patterns]
    rw [Finset.sum_map_toList]
    rfl
  have hcomm : ∀ x ∈ l, ∀ z ∈ l, Commute x z := by
    intro x hx z hz
    obtain ⟨P, hP, rfl⟩ := List.mem_map.mp hx
    exact rgInsertedPatternTerm_commute D β ξ hT w y A P _
  have hsq : ∀ x ∈ l, x ^ 2 = 0 := by
    intro x hx
    obtain ⟨P, hP, rfl⟩ := List.mem_map.mp hx
    exact rgInsertedPatternTerm_sq_zero D β ξ hT w y A P
  have hpow : l.sum ^ (l.length + 1) = 0 := list_sum_sq_zero_pow l hcomm hsq
  have hexp : IsNilpotent.exp l.sum = finiteExp (l.length + 1) l.sum := by
    unfold finiteExp
    rw [IsNilpotent.exp_eq_sum hpow]
    apply Finset.sum_congr rfl
    intro k hk
    exact rgFactorialInv_smul_eq_complex k (l.sum ^ k)
  calc
    IsNilpotent.exp (rgBerezinPatternPotential D β ξ T hT w y A) =
        IsNilpotent.exp l.sum := by rw [hsum]
    _ = finiteExp (l.length + 1) l.sum := hexp
    _ = (l.map fun x => 1 + x).prod := finiteExp_list_sum_sq_zero l hcomm hsq
    _ = ∑ C : Finset (RGTorusPattern T),
        rgInsertedPatternFamilyTerm D β ξ hT w y A C := by
      rw [show l = patterns.map (rgInsertedPatternTerm D β ξ hT w y A) from rfl]
      simp only [List.map_map, Function.comp_def]
      rw [rgList_prod_one_add_eq_powerset (Finset.univ.toList)
        (Finset.nodup_toList _) (rgInsertedPatternTerm D β ξ hT w y A)]
      simp [rgInsertedPatternFamilyTerm, Finset.powerset_univ]

/-- Berezin integration is linear across the finite pattern-family expansion, even with an
arbitrary forced monomial already multiplied into the integrand. -/
theorem rgBerezin_fixedInsertion_patternFamily_expansion {Ξ : Type} [TopologicalSpace Ξ]
    {T : RGTorusShape} (D : RGAdmissible Ξ) (β : ℝ) (ξ : Ξ)
    (hT : T ∈ D.tori) (w : LiquidHoneycombWeights) (y : Fin 3 → ℂ)
    (A : RGTorusEdgeOrbit T → ℂ)
    (K : Matrix (Fin (Fintype.card (HexCoord ⧸ rgPeriodLattice T.basis)))
      (Fin (Fintype.card (HexCoord ⧸ rgPeriodLattice T.basis))) ℂ)
    (I : Algebra (Fintype.card (HexCoord ⧸ rgPeriodLattice T.basis))) :
    berezin (Fintype.card (HexCoord ⧸ rgPeriodLattice T.basis))
        (I * IsNilpotent.exp (rgBerezinPatternPotential D β ξ T hT w y A) *
          bilinearExp _ K) =
      ∑ C : Finset (RGTorusPattern T),
        berezin (Fintype.card (HexCoord ⧸ rgPeriodLattice T.basis))
          (I * rgInsertedPatternFamilyTerm D β ξ hT w y A C * bilinearExp _ K) := by
  rw [rgBerezinPatternPotential_eq_family_sum]
  rw [Finset.mul_sum, Finset.sum_mul, map_sum]

/-- The black and white coordinate indices of a labelled edge orbit in the torus Berezin
algebra. The orientation label remains on the original edge-orbit carrier. -/
noncomputable def rgBerezinOrbitPair {T : RGTorusShape} (e : RGTorusEdgeOrbit T) :
    Fin (Fintype.card (HexCoord ⧸ rgPeriodLattice T.basis)) ×
      Fin (Fintype.card (HexCoord ⧸ rgPeriodLattice T.basis)) :=
  ((rgBerezinCoordinateIndex T).symm (rgBerezinBlackEndpoint e).1,
    (rgBerezinCoordinateIndex T).symm (rgBerezinWhiteEndpoint e).1)

/-- The matrix kernel sums all orientation-labelled edge orbits with the same quotient
black-white endpoints. Thus short-period parallel edges add in a matrix entry while remaining
distinct labels in the later matching expansion. -/
noncomputable def rgBerezinTorusKernel {T : RGTorusShape}
    (w : LiquidHoneycombWeights) (y : Fin 3 → ℂ) :
    Matrix (Fin (Fintype.card (HexCoord ⧸ rgPeriodLattice T.basis)))
      (Fin (Fintype.card (HexCoord ⧸ rgPeriodLattice T.basis))) ℂ :=
  fun b v => ∑ e : RGTorusEdgeOrbit T,
    if rgBerezinOrbitPair e = (b, v) then rgBerezinEdgeCoefficient T w y e else 0

/-- Source scalar carried by one zero-source pattern insertion: its interaction coefficient times
the product of its labelled edge weights. -/
noncomputable def rgInsertedPatternScalar {Ξ : Type} [TopologicalSpace Ξ]
    {T : RGTorusShape} (D : RGAdmissible Ξ) (β : ℝ) (ξ : Ξ)
    (hT : T ∈ D.tori) (w : LiquidHoneycombWeights) (y : Fin 3 → ℂ)
    (P : RGTorusPattern T) : ℂ :=
  ((D.torusCoefficient β ξ T hT P : ℝ) : ℂ) *
    ∏ e ∈ P.1, rgBerezinEdgeCoefficient T w y e

/-- Ordered list of quotient black-white pairs in a labelled torus pattern. -/
noncomputable def rgInsertedPatternPairList {T : RGTorusShape}
    (P : RGTorusPattern T) : List
      (Fin (Fintype.card (HexCoord ⧸ rgPeriodLattice T.basis)) ×
        Fin (Fintype.card (HexCoord ⧸ rgPeriodLattice T.basis))) :=
  P.1.toList.map rgBerezinOrbitPair

/-- Flattened pair list of a selected family, preserving its pattern and edge ordering. -/
noncomputable def rgInsertedPatternFamilyPairList {T : RGTorusShape}
    (C : Finset (RGTorusPattern T)) : List
      (Fin (Fintype.card (HexCoord ⧸ rgPeriodLattice T.basis)) ×
        Fin (Fintype.card (HexCoord ⧸ rgPeriodLattice T.basis))) :=
  (((Finset.univ : Finset (RGTorusPattern T)).toList.filter (fun P => P ∈ C)).flatMap
    rgInsertedPatternPairList)

/-- Scalar product of all interaction coefficients and labelled edge weights in a selected
pattern family. -/
noncomputable def rgInsertedPatternFamilyScalar {Ξ : Type} [TopologicalSpace Ξ]
    {T : RGTorusShape} (D : RGAdmissible Ξ) (β : ℝ) (ξ : Ξ)
    (hT : T ∈ D.tori) (w : LiquidHoneycombWeights) (y : Fin 3 → ℂ)
    (C : Finset (RGTorusPattern T)) : ℂ :=
  (((Finset.univ : Finset (RGTorusPattern T)).toList.filter (fun P => P ∈ C)).map
    (rgInsertedPatternScalar D β ξ hT w y)).prod

/-- A single zero-source pattern monomial separates into its scalar activity and its ordered
paired-generator product. -/
theorem rgInsertedPatternTerm_eq_scalar_pairProduct {Ξ : Type} [TopologicalSpace Ξ]
    {T : RGTorusShape} (D : RGAdmissible Ξ) (β : ℝ) (ξ : Ξ)
    (hT : T ∈ D.tori) (w : LiquidHoneycombWeights) (y : Fin 3 → ℂ)
    (P : RGTorusPattern T) :
    rgInsertedPatternTerm D β ξ hT w y (fun _ => 0) P =
      rgInsertedPatternScalar D β ξ hT w y P •
        ((rgInsertedPatternPairList P).map fun e => pair e.1 e.2).prod := by
  unfold rgInsertedPatternTerm rgInsertedPatternScalar rgInsertedPatternPairList
  rw [rgBerezinEdgeTermList_factor]
  simp only [Complex.exp_zero, mul_one, smul_smul]
  rw [← Finset.prod_map_toList]
  congr 1
  apply congrArg List.prod
  rw [List.map_map]
  apply List.map_congr_left
  intro e he
  rfl

/-- A selected pattern family is a scalar times the ordered product over its labelled edge-pair
list; no quotient operation collapses parallel edge-orbit labels. -/
theorem rgInsertedPatternFamilyTerm_eq_scalar_pairProduct {Ξ : Type} [TopologicalSpace Ξ]
    {T : RGTorusShape} (D : RGAdmissible Ξ) (β : ℝ) (ξ : Ξ)
    (hT : T ∈ D.tori) (w : LiquidHoneycombWeights) (y : Fin 3 → ℂ)
    (C : Finset (RGTorusPattern T)) :
    rgInsertedPatternFamilyTerm D β ξ hT w y (fun _ => 0) C =
      rgInsertedPatternFamilyScalar D β ξ hT w y C •
        ((rgInsertedPatternFamilyPairList C).map fun e => pair e.1 e.2).prod := by
  classical
  unfold rgInsertedPatternFamilyTerm rgInsertedPatternFamilyScalar
    rgInsertedPatternFamilyPairList rgInsertedPatternPairList
  let l := (Finset.univ : Finset (RGTorusPattern T)).toList.filter (fun P => P ∈ C)
  change (l.map (rgInsertedPatternTerm D β ξ hT w y (fun _ => 0))).prod =
    (l.map (rgInsertedPatternScalar D β ξ hT w y)).prod •
      ((List.map (fun e => pair e.1 e.2)
        (l.flatMap fun P => P.1.toList.map rgBerezinOrbitPair)).prod)
  rw [List.map_flatMap]
  have hmap : l.map (rgInsertedPatternTerm D β ξ hT w y (fun _ => 0)) =
      l.map (fun P => rgInsertedPatternScalar D β ξ hT w y P •
        ((rgInsertedPatternPairList P).map fun e => pair e.1 e.2).prod) := by
    apply List.map_congr_left
    intro P hP
    exact rgInsertedPatternTerm_eq_scalar_pairProduct D β ξ hT w y P
  rw [hmap]
  rw [rgBerezin_list_prod_smul]
  simp only [rgInsertedPatternPairList]
  congr 1
  induction l with
  | nil => simp
  | cons P l ih =>
      simp only [List.map_cons, List.prod_cons, List.flatMap_cons]
      rw [List.prod_append, ih]

/-- The source free quadratic is the bilinear form of the labelled-orbit kernel at zero source. -/
theorem rgBerezinFreeSource_eq_bilinearForm {T : RGTorusShape}
    (w : LiquidHoneycombWeights) (y : Fin 3 → ℂ) :
    rgBerezinFreeSource T w y (fun _ => 0) =
      bilinearForm (Fintype.card (HexCoord ⧸ rgPeriodLattice T.basis))
        (rgBerezinTorusKernel w y) := by
  classical
  unfold rgBerezinFreeSource rgBerezinEdges rgBerezinTorusKernel bilinearForm
  simp only [Finset.sum_smul]
  conv_rhs =>
    arg 2
    ext b
    rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  simp [rgBerezinEdgeTerm, rgBerezinOrbitPair, Complex.exp_zero,
    ite_and, Finset.sum_ite_eq, Finset.sum_ite_eq']

private theorem rgBerezin_whiteEndpoint_color {T : RGTorusShape}
    (e : RGTorusEdgeOrbit T) :
    (rgTorusEdgeWhiteEndpoint e).2 = false := by
  simp [rgTorusEdgeWhiteEndpoint, quotientNeighbor, e.1.2]

/-- Coverage of a black coordinate in a perfect labelled-edge matching selects an incident
edge orbit. -/
theorem rgBerezinMatching_edge_exists {T : RGTorusShape}
    (M : RGTorusPerfectEdgeMatching T)
    (b : Fin (Fintype.card (HexCoord ⧸ rgPeriodLattice T.basis))) :
    ∃ e ∈ M.1, (rgBerezinOrbitPair e).1 = b := by
  let v : QuotientHexVertex (rgPeriodLattice T.basis) :=
    (rgBerezinCoordinateIndex T b, true)
  have hv : v ∈ rgTorusEdgeFamilySupport M.1 := M.2.2 v
  have hv' : v ∈ M.1.biUnion rgTorusEdgeOrbitSupport := by
    simpa [rgTorusEdgeFamilySupport] using hv
  obtain ⟨e, he, hmem⟩ := Finset.mem_biUnion.mp hv'
  have hmem' : v = e.1.1 ∨ v = rgTorusEdgeWhiteEndpoint e := by
    simpa [rgTorusEdgeOrbitSupport] using hmem
  rcases hmem' with hblack | hwhite
  · refine ⟨e, he, ?_⟩
    have hc := congrArg (fun z : QuotientHexVertex (rgPeriodLattice T.basis) => z.1) hblack
    have hi := congrArg (rgBerezinCoordinateIndex T).symm hc.symm
    simpa [rgBerezinOrbitPair, rgBerezinBlackEndpoint, v] using hi
  · have hc := congrArg (fun z : QuotientHexVertex (rgPeriodLattice T.basis) => z.2) hwhite
    rw [rgBerezin_whiteEndpoint_color] at hc
    simp [v] at hc

private theorem rgBerezinMatching_edge_unique_of_black {T : RGTorusShape}
    (M : RGTorusPerfectEdgeMatching T) {e f : RGTorusEdgeOrbit T}
    (he : e ∈ M.1) (hf : f ∈ M.1)
    (hblack : (rgBerezinOrbitPair e).1 = (rgBerezinOrbitPair f).1) : e = f := by
  by_contra hne
  have hdisj := M.2.1 e he f hf hne
  have hcoord : e.1.1.1 = f.1.1.1 := by
    have h := congrArg (rgBerezinCoordinateIndex T) hblack
    simpa [rgBerezinOrbitPair, rgBerezinBlackEndpoint] using h
  have hvertex : e.1.1 = f.1.1 :=
    Prod.ext hcoord (e.1.2.trans f.1.2.symm)
  have heV : e.1.1 ∈ rgTorusEdgeOrbitSupport e := by
    simp [rgTorusEdgeOrbitSupport]
  have hfV : e.1.1 ∈ rgTorusEdgeOrbitSupport f := by
    rw [hvertex]
    simp [rgTorusEdgeOrbitSupport]
  exact (Finset.disjoint_left.mp hdisj) heV hfV

/-- The selected labelled edge at each black coordinate of a perfect matching. -/
noncomputable def rgBerezinMatchingEdgeChoice {T : RGTorusShape}
    (M : RGTorusPerfectEdgeMatching T)
    (b : Fin (Fintype.card (HexCoord ⧸ rgPeriodLattice T.basis))) : RGTorusEdgeOrbit T :=
  Classical.choose (rgBerezinMatching_edge_exists M b)

theorem rgBerezinMatchingEdgeChoice_spec {T : RGTorusShape}
    (M : RGTorusPerfectEdgeMatching T)
    (b : Fin (Fintype.card (HexCoord ⧸ rgPeriodLattice T.basis))) :
    rgBerezinMatchingEdgeChoice M b ∈ M.1 ∧
      (rgBerezinOrbitPair (rgBerezinMatchingEdgeChoice M b)).1 = b :=
  Classical.choose_spec (rgBerezinMatching_edge_exists M b)

/-- The white coordinate matched to a black coordinate. -/
noncomputable def rgBerezinMatchingWhiteMap {T : RGTorusShape}
    (M : RGTorusPerfectEdgeMatching T)
    (b : Fin (Fintype.card (HexCoord ⧸ rgPeriodLattice T.basis))) :
    Fin (Fintype.card (HexCoord ⧸ rgPeriodLattice T.basis)) :=
  (rgBerezinOrbitPair (rgBerezinMatchingEdgeChoice M b)).2

theorem rgBerezinMatchingWhiteMap_injective {T : RGTorusShape}
    (M : RGTorusPerfectEdgeMatching T) :
    Function.Injective (rgBerezinMatchingWhiteMap M) := by
  intro b b' hwhite
  let e := rgBerezinMatchingEdgeChoice M b
  let f := rgBerezinMatchingEdgeChoice M b'
  have he : e ∈ M.1 := by simpa [e] using (rgBerezinMatchingEdgeChoice_spec M b).1
  have hf : f ∈ M.1 := by simpa [f] using (rgBerezinMatchingEdgeChoice_spec M b').1
  have hcoord : (rgTorusEdgeWhiteEndpoint e).1 = (rgTorusEdgeWhiteEndpoint f).1 := by
    change (rgBerezinCoordinateIndex T).symm (rgTorusEdgeWhiteEndpoint e).1 =
      (rgBerezinCoordinateIndex T).symm (rgTorusEdgeWhiteEndpoint f).1 at hwhite
    have h := congrArg (rgBerezinCoordinateIndex T) hwhite
    simpa using h
  have hvertex : rgTorusEdgeWhiteEndpoint e = rgTorusEdgeWhiteEndpoint f := by
    apply Prod.ext hcoord
    simp [rgBerezin_whiteEndpoint_color]
  by_contra hbb
  have hne : e ≠ f := by
    intro hef
    apply hbb
    have hbe := (rgBerezinMatchingEdgeChoice_spec M b).2
    have hbf := (rgBerezinMatchingEdgeChoice_spec M b').2
    calc
      b = (rgBerezinOrbitPair e).1 := hbe.symm
      _ = (rgBerezinOrbitPair f).1 := by rw [hef]
      _ = b' := hbf
  have hd := M.2.1 e he f hf hne
  have hleft : rgTorusEdgeWhiteEndpoint e ∈ rgTorusEdgeOrbitSupport e := by
    simp [rgTorusEdgeOrbitSupport]
  have hright : rgTorusEdgeWhiteEndpoint e ∈ rgTorusEdgeOrbitSupport f := by
    rw [hvertex]
    simp [rgTorusEdgeOrbitSupport]
  exact (Finset.disjoint_left.mp hd) hleft hright

/-- The determinant permutation induced by an edge-orbit perfect matching. -/
noncomputable def rgBerezinMatchingPermutation {T : RGTorusShape}
    (M : RGTorusPerfectEdgeMatching T) :
    Equiv.Perm (Fin (Fintype.card (HexCoord ⧸ rgPeriodLattice T.basis))) :=
  Equiv.ofBijective (rgBerezinMatchingWhiteMap M)
    ⟨rgBerezinMatchingWhiteMap_injective M,
      Finite.surjective_of_injective (rgBerezinMatchingWhiteMap_injective M)⟩

theorem rgBerezinMatchingPermutation_apply {T : RGTorusShape}
    (M : RGTorusPerfectEdgeMatching T)
    (b : Fin (Fintype.card (HexCoord ⧸ rgPeriodLattice T.basis))) :
    rgBerezinMatchingPermutation M b = rgBerezinMatchingWhiteMap M b := rfl

/-- Every edge in a perfect matching is the selected edge at its black coordinate. -/
theorem rgBerezinMatchingEdgeChoice_surjective {T : RGTorusShape}
    (M : RGTorusPerfectEdgeMatching T) (e : RGTorusEdgeOrbit T) (he : e ∈ M.1) :
    ∃ b, rgBerezinMatchingEdgeChoice M b = e := by
  let b := (rgBerezinCoordinateIndex T).symm e.1.1.1
  have hb : (rgBerezinOrbitPair e).1 = b := by
    simp [b, rgBerezinOrbitPair, rgBerezinBlackEndpoint]
  have hs := rgBerezinMatchingEdgeChoice_spec M b
  refine ⟨b, ?_⟩
  exact rgBerezinMatching_edge_unique_of_black M hs.1 he (hs.2.trans hb.symm)

/-- A labelled torus matching is exactly the image of its selected edge at every black
coordinate. -/
theorem rgBerezinMatchingEdgeChoice_image {T : RGTorusShape}
    (M : RGTorusPerfectEdgeMatching T) :
    Finset.univ.image (rgBerezinMatchingEdgeChoice M) = M.1 := by
  ext e
  simp only [Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨b, rfl⟩
    exact (rgBerezinMatchingEdgeChoice_spec M b).1
  · intro he
    obtain ⟨b, hb⟩ := rgBerezinMatchingEdgeChoice_surjective M e he
    exact ⟨b, hb⟩

/-- The unique direction-labelled edge orbit with a given black coordinate and direction. -/
noncomputable def rgBerezinEdgeAt {T : RGTorusShape}
    (b : Fin (Fintype.card (HexCoord ⧸ rgPeriodLattice T.basis))) (r : Fin 3) :
    RGTorusEdgeOrbit T :=
  (⟨((rgBerezinCoordinateIndex T) b, true), rfl⟩, r)

/-- Every labelled edge orbit is represented by its black coordinate and direction. -/
noncomputable def rgBerezinEdgeCoordinates {T : RGTorusShape} :
    RGTorusEdgeOrbit T ≃
      Fin (Fintype.card (HexCoord ⧸ rgPeriodLattice T.basis)) × Fin 3 where
  toFun e := ((rgBerezinCoordinateIndex T).symm e.1.1.1, e.2)
  invFun p := rgBerezinEdgeAt p.1 p.2
  left_inv e := by
    apply Prod.ext
    · apply Subtype.ext
      apply Prod.ext
      · simp [rgBerezinEdgeAt]
      · exact e.1.2.symm
    · rfl
  right_inv p := by
    simp [rgBerezinEdgeAt]

/-- The edge-orbit pair has its prescribed black row. -/
theorem rgBerezinEdgeAt_black {T : RGTorusShape}
    (b : Fin (Fintype.card (HexCoord ⧸ rgPeriodLattice T.basis))) (r : Fin 3) :
    (rgBerezinOrbitPair (rgBerezinEdgeAt b r)).1 = b := by
  simp [rgBerezinOrbitPair, rgBerezinEdgeAt, rgBerezinBlackEndpoint]

/-- An edge orbit is the edge at its row coordinate and its orientation label. -/
theorem rgBerezinEdgeAt_eq_of_black {T : RGTorusShape}
    (e : RGTorusEdgeOrbit T)
    (b : Fin (Fintype.card (HexCoord ⧸ rgPeriodLattice T.basis)))
    (h : (rgBerezinOrbitPair e).1 = b) :
    e = rgBerezinEdgeAt b e.2 := by
  have hcoord : e.1.1.1 = (rgBerezinCoordinateIndex T) b := by
    have hh := congrArg (rgBerezinCoordinateIndex T) h
    simpa [rgBerezinOrbitPair, rgBerezinBlackEndpoint] using hh
  apply Prod.ext
  · apply Subtype.ext
    apply Prod.ext
    · exact hcoord
    · exact e.1.2
  · rfl

/-- A torus-kernel entry is the sum of the labelled edge weights at that black row that reach
the prescribed white column. -/
theorem rgBerezinTorusKernel_apply_eq_directions {T : RGTorusShape}
    (w : LiquidHoneycombWeights) (y : Fin 3 → ℂ)
    (b v : Fin (Fintype.card (HexCoord ⧸ rgPeriodLattice T.basis))) :
    rgBerezinTorusKernel w y b v =
      ∑ r : Fin 3,
        if (rgBerezinOrbitPair (rgBerezinEdgeAt b r)).2 = v then
          rgBerezinEdgeCoefficient T w y (rgBerezinEdgeAt b r) else 0 := by
  classical
  unfold rgBerezinTorusKernel
  let f : RGTorusEdgeOrbit T → ℂ := fun e =>
    if rgBerezinOrbitPair e = (b, v) then rgBerezinEdgeCoefficient T w y e else 0
  have hsum : (∑ e : RGTorusEdgeOrbit T, f e) =
      ∑ p : Fin (Fintype.card (HexCoord ⧸ rgPeriodLattice T.basis)) × Fin 3,
        f (rgBerezinEdgeAt p.1 p.2) := by
    exact (Equiv.sum_comp (rgBerezinEdgeCoordinates (T := T)).symm f).symm
  rw [hsum, Fintype.sum_prod_type]
  dsimp only [f]
  have hpair (x : Fin (Fintype.card (HexCoord ⧸ rgPeriodLattice T.basis))) (r : Fin 3) :
      rgBerezinOrbitPair (rgBerezinEdgeAt x r) =
        (x, (rgBerezinCoordinateIndex T).symm
          (rgTorusEdgeWhiteEndpoint (rgBerezinEdgeAt x r)).1) := by
    apply Prod.ext
    · exact rgBerezinEdgeAt_black x r
    · rfl
  simp_rw [hpair, Prod.mk.injEq]
  rw [Finset.sum_eq_single b]
  · simp
  · intro x hx hxb
    simp [hxb]
  · simp

/-- The white-coordinate map selected by one direction at each black vertex. -/
noncomputable def rgBerezinDirectionWhiteMap {T : RGTorusShape}
    (d : Fin (Fintype.card (HexCoord ⧸ rgPeriodLattice T.basis)) → Fin 3) :
    Fin (Fintype.card (HexCoord ⧸ rgPeriodLattice T.basis)) →
      Fin (Fintype.card (HexCoord ⧸ rgPeriodLattice T.basis)) :=
  fun b => (rgBerezinOrbitPair (rgBerezinEdgeAt b (d b))).2

/-- The labelled edge set induced by a direction at every black vertex. -/
noncomputable def rgBerezinDirectionEdges {T : RGTorusShape}
    (d : Fin (Fintype.card (HexCoord ⧸ rgPeriodLattice T.basis)) → Fin 3) :
    Finset (RGTorusEdgeOrbit T) :=
  Finset.univ.image (fun b => rgBerezinEdgeAt b (d b))

/-- A direction assignment whose white-coordinate map is bijective is a perfect labelled-edge
matching on the quotient honeycomb. -/
theorem rgBerezinDirectionEdges_perfect {T : RGTorusShape}
    (d : Fin (Fintype.card (HexCoord ⧸ rgPeriodLattice T.basis)) → Fin 3)
    (hd : Function.Bijective (rgBerezinDirectionWhiteMap d)) :
    IsRGTorusPerfectEdgeMatching (rgBerezinDirectionEdges d) := by
  constructor
  · intro e he f hf hef
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp he
    obtain ⟨b', hb', rfl⟩ := Finset.mem_image.mp hf
    have hbb : b ≠ b' := by
      intro h
      subst b'
      exact hef rfl
    apply Finset.disjoint_left.mpr
    intro v hv hv'
    simp only [rgTorusEdgeOrbitSupport, Finset.mem_insert, Finset.mem_singleton] at hv hv'
    rcases hv with hbv | hwv <;> rcases hv' with hbv' | hwv'
    · have hcoord := congrArg (fun z : QuotientHexVertex
        (rgPeriodLattice T.basis) => (rgBerezinCoordinateIndex T).symm z.1)
          (hbv.symm.trans hbv')
      have : b = b' := by
        simpa [rgBerezinEdgeAt, rgBerezinBlackEndpoint] using hcoord
      exact hbb this
    · have hcolor := congrArg (fun z : QuotientHexVertex
        (rgPeriodLattice T.basis) => z.2) (hbv.symm.trans hwv')
      have hbad : (true : Bool) = false := by
        simpa [rgBerezinEdgeAt, rgBerezinBlackEndpoint, rgTorusEdgeWhiteEndpoint,
          quotientNeighbor] using hcolor
      exact Bool.noConfusion hbad
    · have hcolor := congrArg (fun z : QuotientHexVertex
        (rgPeriodLattice T.basis) => z.2) (hwv.symm.trans hbv')
      have hbad : (false : Bool) = true := by
        simpa [rgBerezinEdgeAt, rgBerezinBlackEndpoint, rgTorusEdgeWhiteEndpoint,
          quotientNeighbor] using hcolor
      exact Bool.noConfusion hbad
    · have hcoord := congrArg (fun z : QuotientHexVertex
        (rgPeriodLattice T.basis) => (rgBerezinCoordinateIndex T).symm z.1)
          (hwv.symm.trans hwv')
      have hwhite : rgBerezinDirectionWhiteMap d b =
          rgBerezinDirectionWhiteMap d b' := by
        simpa [rgBerezinDirectionWhiteMap, rgBerezinOrbitPair, rgBerezinEdgeAt,
          rgTorusEdgeWhiteEndpoint, rgBerezinWhiteEndpoint] using hcoord
      exact hbb (hd.1 hwhite)
  · intro v
    rcases v with ⟨q, color⟩
    cases color with
    | true =>
        let b := (rgBerezinCoordinateIndex T).symm q
        have hb : (rgBerezinCoordinateIndex T) b = q := by simp [b]
        refine Finset.mem_biUnion.mpr ⟨rgBerezinEdgeAt b (d b), ?_, ?_⟩
        · simp [rgBerezinDirectionEdges]
        · simp [rgTorusEdgeOrbitSupport, rgBerezinEdgeAt, rgBerezinBlackEndpoint, hb]
    | false =>
        let w := (rgBerezinCoordinateIndex T).symm q
        obtain ⟨b, hb⟩ := hd.2 w
        have hw : (rgBerezinCoordinateIndex T)
            (rgBerezinDirectionWhiteMap d b) = q := by
          rw [hb]
          simp [w]
        let e := rgBerezinEdgeAt b (d b)
        have hwcoord : (rgBerezinCoordinateIndex T).symm (rgTorusEdgeWhiteEndpoint e).1 = w := by
          simpa [e, rgBerezinDirectionWhiteMap, rgBerezinOrbitPair,
            rgBerezinWhiteEndpoint] using hb
        have hcoord : (rgTorusEdgeWhiteEndpoint e).1 = q := by
          calc
            (rgTorusEdgeWhiteEndpoint e).1 =
                (rgBerezinCoordinateIndex T) w := by
                  rw [← hwcoord]
                  simp
            _ = q := by simpa [w]
        have hwhite : rgTorusEdgeWhiteEndpoint e = (q, false) := by
          apply Prod.ext hcoord
          exact rgBerezin_whiteEndpoint_color e
        refine Finset.mem_biUnion.mpr ⟨rgBerezinEdgeAt b (d b), ?_, ?_⟩
        · simp [rgBerezinDirectionEdges]
        · simp [rgTorusEdgeOrbitSupport, e, hwhite]

/-- Direction functions with a bijective white map are equivalent to perfect labelled torus
matchings. This makes the determinant permutation and parallel-edge labels explicit. -/
noncomputable def rgBerezinDirectionMatchingEquiv {T : RGTorusShape} :
    {d : Fin (Fintype.card (HexCoord ⧸ rgPeriodLattice T.basis)) → Fin 3 //
      Function.Bijective (rgBerezinDirectionWhiteMap d)} ≃
      RGTorusPerfectEdgeMatching T where
  toFun d := ⟨rgBerezinDirectionEdges d.1,
    rgBerezinDirectionEdges_perfect d.1 d.2⟩
  invFun M := ⟨fun b => (rgBerezinMatchingEdgeChoice M b).2, by
    have hmap : rgBerezinDirectionWhiteMap (fun b =>
        (rgBerezinMatchingEdgeChoice M b).2) = rgBerezinMatchingWhiteMap M := by
      funext b
      have heq := rgBerezinEdgeAt_eq_of_black
        (rgBerezinMatchingEdgeChoice M b) b
        (rgBerezinMatchingEdgeChoice_spec M b).2
      change (rgBerezinOrbitPair (rgBerezinEdgeAt b
        (rgBerezinMatchingEdgeChoice M b).2)).2 =
          (rgBerezinOrbitPair (rgBerezinMatchingEdgeChoice M b)).2
      exact (congrArg (fun e : RGTorusEdgeOrbit T =>
        (rgBerezinOrbitPair e).2) heq).symm
    rw [hmap]
    exact (rgBerezinMatchingPermutation M).bijective⟩
  left_inv d := by
    apply Subtype.ext
    funext b
    let M : RGTorusPerfectEdgeMatching T :=
      ⟨rgBerezinDirectionEdges d.1, rgBerezinDirectionEdges_perfect d.1 d.2⟩
    let e := rgBerezinEdgeAt b (d.1 b)
    have he : e ∈ M.1 := by
      change e ∈ rgBerezinDirectionEdges d.1
      exact Finset.mem_image.mpr ⟨b, Finset.mem_univ b, rfl⟩
    have hc : rgBerezinMatchingEdgeChoice M b ∈ M.1 :=
      (rgBerezinMatchingEdgeChoice_spec M b).1
    have hblack : (rgBerezinOrbitPair
        (rgBerezinMatchingEdgeChoice M b)).1 = (rgBerezinOrbitPair e).1 := by
      rw [(rgBerezinMatchingEdgeChoice_spec M b).2, rgBerezinEdgeAt_black]
    have hEq := rgBerezinMatching_edge_unique_of_black M hc he hblack
    exact congrArg Prod.snd hEq
  right_inv M := by
    apply Subtype.ext
    calc
      rgBerezinDirectionEdges (fun b => (rgBerezinMatchingEdgeChoice M b).2) =
          Finset.univ.image (rgBerezinMatchingEdgeChoice M) := by
            apply Finset.image_congr
            intro b hb
            exact (rgBerezinEdgeAt_eq_of_black
              (rgBerezinMatchingEdgeChoice M b) b
              (rgBerezinMatchingEdgeChoice_spec M b).2).symm
      _ = M.1 := rgBerezinMatchingEdgeChoice_image M

private theorem rgBerezinPatternPotential_even_scalar {Ξ : Type} [TopologicalSpace Ξ]
    {T : RGTorusShape} (D : RGAdmissible Ξ) (β : ℝ) (ξ : Ξ)
    (hT : T ∈ D.tori) (w : LiquidHoneycombWeights) (y : Fin 3 → ℂ)
    (A : RGTorusEdgeOrbit T → ℂ) :
    GrassmannEven (rgBerezinPatternPotential D β ξ T hT w y A) ∧
      grassmannScalarPart (Fintype.card (HexCoord ⧸ rgPeriodLattice T.basis))
        (rgBerezinPatternPotential D β ξ T hT w y A) = 0 := by
  constructor
  · unfold rgBerezinPatternPotential
    exact GrassmannEven.finset_sum Finset.univ _ (by
      intro P hP
      exact (rgBerezinPatternTerm_even_scalar D β ξ hT w y A P).1)
  · unfold rgBerezinPatternPotential
    exact grassmannScalarPart_finset_sum_eq_zero Finset.univ _ (by
      intro P hP
      exact (rgBerezinPatternTerm_even_scalar D β ξ hT w y A P).2)

/-- The zero-source free exponential is the ordinary bilinear Gaussian exponential, and the
full nilpotent exponential factors into that Gaussian and the interaction exponential. -/
theorem rgBerezin_source_exponential_factorization {Ξ : Type} [TopologicalSpace Ξ]
    {T : RGTorusShape} (D : RGAdmissible Ξ) (β : ℝ) (ξ : Ξ)
    (hT : T ∈ D.tori) (w : LiquidHoneycombWeights) (y : Fin 3 → ℂ)
    (K : Matrix (Fin (Fintype.card (HexCoord ⧸ rgPeriodLattice T.basis)))
      (Fin (Fintype.card (HexCoord ⧸ rgPeriodLattice T.basis))) ℂ)
    (hK : rgBerezinTorusKernel w y = K) :
    IsNilpotent.exp
        (rgBerezinFreeSource T w y (fun _ => 0) +
          rgBerezinPatternPotential D β ξ T hT w y (fun _ => 0)) =
      IsNilpotent.exp (rgBerezinPatternPotential D β ξ T hT w y (fun _ => 0)) *
        bilinearExp _ K := by
  classical
  let n := Fintype.card (HexCoord ⧸ rgPeriodLattice T.basis)
  let free := rgBerezinFreeSource T w y (fun _ => 0)
  let pot := rgBerezinPatternPotential D β ξ T hT w y (fun _ => 0)
  change IsNilpotent.exp (free + pot) = IsNilpotent.exp pot * bilinearExp n K
  have hf := rgBerezinFreeSource_even_scalar (T := T) w y (fun _ => 0)
  have hp := rgBerezinPatternPotential_even_scalar D β ξ hT w y (fun _ => 0)
  have hfreeEq : free = bilinearForm n K := by
    change rgBerezinFreeSource T w y (fun _ => 0) = bilinearForm n K
    rw [rgBerezinFreeSource_eq_bilinearForm w y, hK]
  have hfK : GrassmannEven (bilinearForm n K) := by
    rw [← hfreeEq]
    exact hf.1
  have hsK : grassmannScalarPart n (bilinearForm n K) = 0 := by
    rw [← hfreeEq]
    exact hf.2
  have hfreeExpK : grassmannExp (bilinearForm n K) hfK hsK = bilinearExp n K := by
    rw [grassmannExp_eq_nilpotent_exp]
    rw [IsNilpotent.exp_eq_sum (bilinearForm_pow_eq_zero K)]
    unfold bilinearExp finiteExp
    apply Finset.sum_congr rfl
    intro k hk
    symm
    calc
      ((Nat.factorial k : ℂ)⁻¹) • bilinearForm n K ^ k =
          (((Nat.factorial k : ℚ)⁻¹ : ℂ) • bilinearForm n K ^ k) := by
            congr 1
      _ = ((Nat.factorial k : ℚ)⁻¹) • bilinearForm n K ^ k := by
            rw [← Rat.cast_inv]
            exact grassmann_rat_smul _ _
  have hfreeExp : grassmannExp free hf.1 hf.2 = bilinearExp n K := by
    simpa only [hfreeEq] using hfreeExpK
  have hsplit := grassmannExp_add_of_commute free pot hf.1 hf.2 hp.1 hp.2
    (by simpa only [hfreeEq] using bilinearForm_commute K pot)
  calc
    IsNilpotent.exp (free + pot) =
        grassmannExp (free + pot) (GrassmannEven.add hf.1 hp.1)
          (grassmannScalarPart_add_eq_zero hf.2 hp.2) :=
        (grassmannExp_eq_nilpotent_exp _ (GrassmannEven.add hf.1 hp.1)
          (grassmannScalarPart_add_eq_zero hf.2 hp.2)).symm
    _ = grassmannExp free hf.1 hf.2 * grassmannExp pot hp.1 hp.2 := hsplit
    _ = bilinearExp n K * IsNilpotent.exp pot := by
      rw [hfreeExp, ← grassmannExp_eq_nilpotent_exp pot hp.1 hp.2]
    _ = IsNilpotent.exp pot * bilinearExp n K :=
      (bilinearExp_commute K (IsNilpotent.exp pot)).eq

/-- Inserting any fixed Grassmann monomial commutes with the zero-source Gaussian factorization;
the resulting unnormalized Berezin integral is the finite sum over labelled pattern families
(the proof of Lemma 5.45 [`lem:overlapping-witness-insertion`]). -/
theorem rgBerezin_fixedInsertion_source_expansion {Ξ : Type} [TopologicalSpace Ξ]
    {T : RGTorusShape} (D : RGAdmissible Ξ) (β : ℝ) (ξ : Ξ)
    (hT : T ∈ D.tori) (w : LiquidHoneycombWeights) (y : Fin 3 → ℂ)
    (K : Matrix (Fin (Fintype.card (HexCoord ⧸ rgPeriodLattice T.basis)))
      (Fin (Fintype.card (HexCoord ⧸ rgPeriodLattice T.basis))) ℂ)
    (hK : rgBerezinTorusKernel w y = K)
    (I : Algebra (Fintype.card (HexCoord ⧸ rgPeriodLattice T.basis))) :
    berezin (Fintype.card (HexCoord ⧸ rgPeriodLattice T.basis))
        (I * IsNilpotent.exp
          (rgBerezinFreeSource T w y (fun _ => 0) +
            rgBerezinPatternPotential D β ξ T hT w y (fun _ => 0))) =
      ∑ C : Finset (RGTorusPattern T),
        berezin (Fintype.card (HexCoord ⧸ rgPeriodLattice T.basis))
          (I * rgInsertedPatternFamilyTerm D β ξ hT w y (fun _ => 0) C *
            bilinearExp _ K) := by
  rw [rgBerezin_source_exponential_factorization D β ξ hT w y K hK]
  simpa only [mul_assoc] using
    rgBerezin_fixedInsertion_patternFamily_expansion D β ξ hT w y (fun _ => 0) K I

/-! The next source step, the proof of Lemma 5.45 [`lem:overlapping-witness-insertion`], reindexes these terms by completed labelled torus
matchings and identifies their determinant signs. -/

/- The torus pattern-family expansion preserves the label of every edge orbit in each family
monomial; the following integration lemma applies it before Gaussian completion in the proof of Lemma 5.45 [`lem:overlapping-witness-insertion`]. -/

/-- Integrating a prescribed paired list against a free quadratic exponential leaves exactly the
permutations extending the prescribed edges. The scalar `z` is independent of the edge weights;
this form permits a labelled multigraph to assign distinct weights to parallel edge orbits. -/
theorem berezin_pairList_customScalar_expansion {n : ℕ}
    (l : List (Fin n × Fin n)) (K : Matrix (Fin n) (Fin n) ℂ) (z : ℂ) :
    berezin n (z • (l.map fun e => pair e.1 e.2).prod * bilinearExp n K) =
      ∑ σ : Equiv.Perm (Fin n),
        if (l.map Prod.fst).Nodup ∧ (∀ e ∈ l, σ e.1 = e.2) then
          z * (Equiv.Perm.sign σ : ℂ) *
            ∏ b, pairRows l K b (σ b)
        else 0 := by
  classical
  by_cases hnd : (l.map Prod.fst).Nodup
  · rw [smul_mul_assoc, map_smul, berezin_pair_list l hnd K, smul_eq_mul,
      bipartite_det_eq_sum, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro σ hσ
    by_cases hext : ∀ e ∈ l, σ e.1 = e.2
    · rw [if_pos ⟨hnd, hext⟩]
      ring
    · rw [if_neg (by intro hh; exact hext hh.2)]
      push Not at hext
      obtain ⟨e, he, hbad⟩ := hext
      have hprod : ∏ b, pairRows l K b (σ b) = 0 := by
        apply Finset.prod_eq_zero (Finset.mem_univ e.1)
        rw [pairRows_apply_of_mem l hnd K e he]
        simp [hbad]
      simp [hprod]
  · rw [bipartitePairList_eq_zero_of_not_nodup l hnd]
    simp [hnd]

/-- The Berezin integral of a forced paired list times one labelled torus pattern family reduces
to the permutations completing that combined pair list. Parallel edge-orbit labels remain in the
family scalar and are not collapsed by endpoint identification. -/
theorem rgBerezin_fixedInsertion_family_permutation_expansion {Ξ : Type}
    [TopologicalSpace Ξ] {T : RGTorusShape} (D : RGAdmissible Ξ)
    (β : ℝ) (ξ : Ξ) (hT : T ∈ D.tori) (w : LiquidHoneycombWeights) (y : Fin 3 → ℂ)
    (K : Matrix (Fin (Fintype.card (HexCoord ⧸ rgPeriodLattice T.basis)))
      (Fin (Fintype.card (HexCoord ⧸ rgPeriodLattice T.basis))) ℂ)
    (u : List (Fin (Fintype.card (HexCoord ⧸ rgPeriodLattice T.basis)) ×
      Fin (Fintype.card (HexCoord ⧸ rgPeriodLattice T.basis)))) (z : ℂ)
    (C : Finset (RGTorusPattern T)) :
    berezin (Fintype.card (HexCoord ⧸ rgPeriodLattice T.basis))
      ((z • (u.map fun e => pair e.1 e.2).prod) *
        rgInsertedPatternFamilyTerm D β ξ hT w y (fun _ => 0) C * bilinearExp _ K) =
      ∑ σ : Equiv.Perm
          (Fin (Fintype.card (HexCoord ⧸ rgPeriodLattice T.basis))),
        if ((u ++ rgInsertedPatternFamilyPairList C).map Prod.fst).Nodup ∧
            (∀ e ∈ u ++ rgInsertedPatternFamilyPairList C, σ e.1 = e.2) then
          z * rgInsertedPatternFamilyScalar D β ξ hT w y C *
            (Equiv.Perm.sign σ : ℂ) *
              ∏ b, pairRows (u ++ rgInsertedPatternFamilyPairList C) K b (σ b)
        else 0 := by
  classical
  let monU := (u.map fun e => pair e.1 e.2).prod
  let monC := ((rgInsertedPatternFamilyPairList C).map
    fun e => pair e.1 e.2).prod
  let monAll := ((u ++ rgInsertedPatternFamilyPairList C).map
    fun e => pair e.1 e.2).prod
  let cC := rgInsertedPatternFamilyScalar D β ξ hT w y C
  have hAppend : monU * monC = monAll := by
    dsimp [monU, monC, monAll]
    rw [List.map_append, List.prod_append]
  have hFactor : (z • monU) *
      rgInsertedPatternFamilyTerm D β ξ hT w y (fun _ => 0) C =
        (z * cC) • monAll := by
    rw [rgInsertedPatternFamilyTerm_eq_scalar_pairProduct]
    calc
      (z • monU) * (cC • monC) = z • (monU * (cC • monC)) := by
        rw [smul_mul_assoc]
      _ = z • (cC • (monU * monC)) := by rw [mul_smul_comm]
      _ = (z * cC) • (monU * monC) := by rw [smul_smul]
      _ = (z * cC) • monAll := by rw [hAppend]
  calc
    berezin _ ((z • monU) *
        rgInsertedPatternFamilyTerm D β ξ hT w y (fun _ => 0) C * bilinearExp _ K) =
      berezin _ ((z * cC) • monAll * bilinearExp _ K) := by
        rw [← hFactor]
    _ = _ := berezin_pairList_customScalar_expansion
      (u ++ rgInsertedPatternFamilyPairList C) K (z * cC)

/-- The forced list and the family edges survive in a matching exactly when the inserted
monomial can be completed by that matching. This deliberately retains the source's list order,
so the condition also records repeated black endpoints. -/
def BipartiteInsertedFamilySurvives {n : ℕ} {G : FiniteBipartiteGraph n}
    (U : Finset (Fin n × Fin n)) (C : Finset (BipartitePattern G))
    (M : BipartitePerfectMatching G) : Prop :=
  ((U.toList ++ bipartiteFamilyEdges C).map Prod.fst).Nodup ∧
    (∀ e ∈ U.toList ++ bipartiteFamilyEdges C, M.1 e.1 = e.2)

/-- The finite bipartite Berezin identity with a forced paired monomial. The pattern-family
factor and the forced edge list are inserted before the Gaussian completion, exactly as required
for the merged-monomial step in the proof of Lemma 5.45 [`lem:overlapping-witness-insertion`]. -/
theorem bipartiteInsertedFamily_integral {n : ℕ} {G : FiniteBipartiteGraph n}
    (c : BipartitePattern G → ℂ) (K A : Fin n × Fin n → ℂ)
    (U : Finset (Fin n × Fin n)) (C : Finset (BipartitePattern G)) :
    berezin n
        (bipartiteWeightedPairs (bipartiteSourceKernel G K A) U.toList *
          bipartitePatternFamilyTerm c K A C *
            bilinearExp n (bipartiteSourceKernel G K A)) =
      (∏ P ∈ C, c P) *
        ∑ M : BipartitePerfectMatching G,
          if BipartiteInsertedFamilySurvives U C M then
            bipartiteMatchingTerm K A M else 0 := by
  classical
  let W := bipartiteSourceKernel G K A
  let l := U.toList ++ bipartiteFamilyEdges C
  have hfactor : bipartiteWeightedPairs W U.toList *
        bipartitePatternFamilyTerm c K A C =
      (∏ P ∈ C, c P) • bipartiteWeightedPairs W l := by
    rw [bipartitePatternFamilyTerm_eq_weightedPairs]
    change bipartiteWeightedPairs W U.toList *
        ((∏ P ∈ C, c P) • bipartiteWeightedPairs W (bipartiteFamilyEdges C)) = _
    rw [mul_smul_comm, ← bipartiteWeightedPairs_append]
  let test := fun σ : Equiv.Perm (Fin n) =>
    ((l.map Prod.fst).Nodup ∧ ∀ e ∈ l, σ e.1 = e.2)
  calc
    berezin n (bipartiteWeightedPairs (bipartiteSourceKernel G K A) U.toList *
        bipartitePatternFamilyTerm c K A C *
          bilinearExp n (bipartiteSourceKernel G K A)) =
      berezin n ((∏ P ∈ C, c P) •
        (bipartiteWeightedPairs W l * bilinearExp n W)) := by
          rw [hfactor, smul_mul_assoc]
    _ = (∏ P ∈ C, c P) *
        berezin n (bipartiteWeightedPairs W l * bilinearExp n W) := by
          rw [map_smul, smul_eq_mul]
    _ = (∏ P ∈ C, c P) *
        ∑ σ : Equiv.Perm (Fin n),
          if (l.map Prod.fst).Nodup ∧ (∀ e ∈ l, σ e.1 = e.2) then
            (Equiv.Perm.sign σ : ℂ) * ∏ b, W b (σ b) else 0 := by
          rw [bipartiteWeightedPairs, bipartiteWeightedInsertion]
    _ = (∏ P ∈ C, c P) *
        ∑ M : BipartitePerfectMatching G,
          if BipartiteInsertedFamilySurvives U C M then
            bipartiteMatchingTerm K A M else 0 := by
          have hperm := bipartitePermSum_eq_matchingSum G K A
            (fun σ => if test σ then 1 else 0)
          simp only [test, mul_ite, mul_one, mul_zero] at hperm
          rw [hperm]
          congr 2
          funext M
          simp [BipartiteInsertedFamilySurvives, l, test]

/-! ### Helper statement — inserted finite family

Its forced edges are `U`; its disjoint expansion family is `C`; the Gaussian kernel is the
zero-extended Kasteleyn/source kernel `bipartiteSourceKernel G K A`. The surviving-matching
condition says the concatenated forced and family edge list has distinct black endpoints and
every listed edge agrees with the permutation of the perfect matching. This is the finite simple
bipartite version of the insertion algebra; the torus edge-orbit transfer remains separate.
-/

end TiltedIsing.Impl.RG

