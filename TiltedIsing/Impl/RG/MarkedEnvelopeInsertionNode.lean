-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.MarkedEnvelopeInsertion
public import TiltedIsing.Impl.RG.OverlappingWitnessBerezinInsertionNode

import Mathlib.Tactic

/-!
# The overlapping witness insertion for a condition-(W) record: the Berezin insertion and the node

Lemma 5.45 [`lem:overlapping-witness-insertion`]. Counterpart of
`OverlappingWitnessBerezinInsertionNode.lean` and a module not included in this release with the
record `RGMarkedEnvelopeBounds` in place of `RGMarkedWitnessBounds`. The
proofs are those of the old files; the old statements use the record only through the family
`marked.marked` and the size bound (`marked.overlap_fat_size`, here `marked.marked_size`).
-/

@[expose] public section
namespace TiltedIsing.Impl.RG

open TiltedIsing.Impl.Grassmann
open TiltedIsing.Impl.Lozenge
open TiltedIsing.Impl.Dimers
open Classical
noncomputable section

/-- The unnormalized Berezin integral with the marked-union monomial is the sum over labelled
perfect matchings and selected pattern families whose forced edges complete that monomial
(the proof of Lemma 5.45 [`lem:overlapping-witness-insertion`]). -/
theorem overlappingWitnessInsertion_berezinInsertion_of_envelopeBounds {Ξ : Type} [TopologicalSpace Ξ]
    (D : RGAdmissible Ξ) (marked : RGMarkedEnvelopeBounds D)
    (β : ℝ) (hβ : β ∈ D.betaRange) (ξ : Ξ) (hξ : ξ ∈ D.parameterRange)
    (T : RGTorusShape) (hT : T ∈ D.tori)
    (x : QuotientHexVertex (rgPeriodLattice T.basis)) (s : ℕ) (hs : 1 ≤ s)
    (w : LiquidHoneycombWeights) (y : Fin 3 → ℂ)
    (U : Finset (RGTorusEdgeOrbit T)) (hU : IsConnectedRGPartialMatching U) :
    berezin (Fintype.card (HexCoord ⧸ rgPeriodLattice T.basis))
        ((((markedUnionCoefficientEnv D marked β hβ ξ hξ T hT x s hs U hU : ℝ) : ℂ) •
          (U.toList.map (rgBerezinEdgeTerm T w y (fun _ => 0))).prod) *
          IsNilpotent.exp
            (rgBerezinFreeSource T w y (fun _ => 0) +
              rgBerezinPatternPotential D β ξ T hT w y (fun _ => 0))) =
      ∑ M : RGTorusPerfectEdgeMatching T,
        ∑ C : Finset (RGTorusPattern T),
          if IsRGBerezinInsertionCompletion U C M then
            ((markedUnionCoefficientEnv D marked β hβ ξ hξ T hT x s hs U hU : ℝ) : ℂ) *
              rgInsertedPatternFamilyActivity D β ξ hT C *
                rgBerezinMatchingSign M * rgBerezinMatchingEdgeWeight w y M
          else 0 := by
  classical
  let n := Fintype.card (HexCoord ⧸ rgPeriodLattice T.basis)
  let b : ℂ := (markedUnionCoefficientEnv D marked β hβ ξ hξ T hT x s hs U hU : ℝ)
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

/-- The source polynomial `B_{x,s}(ψ) = ∑_U b_{x,s}(U) Ψ_U`, Lemma 5.45 [`lem:overlapping-witness-insertion`]. Only connected
partial matchings contribute, as in the source definition of `b_{x,s}(U)`. -/
noncomputable def overlappingWitnessInsertionPolynomialEnv {Ξ : Type} [TopologicalSpace Ξ]
    (D : RGAdmissible Ξ) (marked : RGMarkedEnvelopeBounds D)
    (β : ℝ) (hβ : β ∈ D.betaRange) (ξ : Ξ) (hξ : ξ ∈ D.parameterRange)
    (T : RGTorusShape) (hT : T ∈ D.tori)
    (x : QuotientHexVertex (rgPeriodLattice T.basis)) (s : ℕ) (hs : 1 ≤ s)
    (w : LiquidHoneycombWeights) (y : Fin 3 → ℂ) :
    Algebra (Fintype.card (HexCoord ⧸ rgPeriodLattice T.basis)) :=
  ∑ U : Finset (RGTorusEdgeOrbit T),
    if hU : IsConnectedRGPartialMatching U then
      ((markedUnionCoefficientEnv D marked β hβ ξ hξ T hT x s hs U hU : ℝ) : ℂ) •
        (U.toList.map (rgBerezinEdgeTerm T w y (fun _ => 0))).prod
    else 0

private theorem overlappingWitnessInsertion_familyEdgeList_mem {T : RGTorusShape}
    (C : Finset (RGTorusPattern T)) (e : RGTorusEdgeOrbit T) :
    e ∈ rgInsertedPatternFamilyEdgeList C ↔ ∃ P ∈ C, e ∈ P.1 := by
  simp [rgInsertedPatternFamilyEdgeList, List.mem_flatMap]

/-- For a partial matching `U` and a perfect matching `M`, the Berezin completion test says
exactly that `U` is contained in `M` and the remaining interaction patterns form an allowed
family in `M \ U`. -/
private theorem overlappingWitnessInsertion_completion_iff_allowed {T : RGTorusShape}
    (U : Finset (RGTorusEdgeOrbit T)) (C : Finset (RGTorusPattern T))
    (M : RGTorusPerfectEdgeMatching T) (hU : IsRGTorusEdgeMatching U) :
    IsRGBerezinInsertionCompletion U C M ↔
      U ⊆ M.1 ∧ IsAllowedRGFamily (M.1 \ U) C := by
  classical
  let row : RGTorusEdgeOrbit T → Fin (Fintype.card (HexCoord ⧸ rgPeriodLattice T.basis)) :=
    Prod.fst ∘ rgBerezinOrbitPair
  let ps : List (RGTorusPattern T) :=
    (Finset.univ : Finset (RGTorusPattern T)).toList.filter (fun P => P ∈ C)
  let fs : List (RGTorusEdgeOrbit T) := ps.flatMap fun P => P.1.toList
  have hpsnodup : ps.Nodup := by
    dsimp [ps]
    exact (Finset.nodup_toList _).filter _
  have hpsmem (P : RGTorusPattern T) : P ∈ ps ↔ P ∈ C := by simp [ps]
  have hfs : fs = rgInsertedPatternFamilyEdgeList C := by
    simp [fs, ps, rgInsertedPatternFamilyEdgeList]
  have hfsMem (e : RGTorusEdgeOrbit T) : e ∈ fs ↔ ∃ P ∈ C, e ∈ P.1 := by
    rw [hfs]
    exact overlappingWitnessInsertion_familyEdgeList_mem C e
  have hblack (e : RGTorusEdgeOrbit T) :
      e.1.1 ∈ rgTorusEdgeOrbitSupport e := by
    simp [rgTorusEdgeOrbitSupport]
  have hrow_injective (M : RGTorusPerfectEdgeMatching T) :
      ∀ ⦃e f : RGTorusEdgeOrbit T⦄, e ∈ M.1 → f ∈ M.1 → row e = row f → e = f := by
    intro e f he hf hrow
    have hcoord : e.1.1.1 = f.1.1.1 := by
      have h := congrArg (rgBerezinCoordinateIndex T) hrow
      simpa [row, rgBerezinOrbitPair, rgBerezinBlackEndpoint] using h
    have hend : e.1.1 = f.1.1 := by
      apply Prod.ext
      · exact hcoord
      · exact e.1.2.trans f.1.2.symm
    by_contra hne
    have hdis := M.2.1 e he f hf hne
    have hcommon : e.1.1 ∈ rgTorusEdgeOrbitSupport e ∧
        e.1.1 ∈ rgTorusEdgeOrbitSupport f := by
      constructor
      · exact hblack e
      · simpa [hend] using hblack f
    exact (Finset.disjoint_left.mp hdis) hcommon.1 hcommon.2
  constructor
  · intro hcomp
    simp only [IsRGBerezinInsertionCompletion, List.map_map] at hcomp
    have hcomp' : List.Nodup (List.map row (U.toList ++ fs)) ∧
        (∀ e ∈ U.toList ++ fs, e ∈ M.1) := by
      simpa [row, hfs] using hcomp
    have hcomp := hcomp'
    have hrowAppend : List.Nodup (List.map row (U.toList) ++ List.map row fs) := by
      simpa only [List.map_append] using hcomp.1
    have hparts := List.nodup_append'.mp hrowAppend
    have hUsub : U ⊆ M.1 := by
      intro e he
      exact hcomp.2 e (by simp [he])
    have hFamilySub : ∀ P ∈ C, P.1 ⊆ M.1 := by
      intro P hP e he
      have heF : e ∈ fs := (hfsMem e).2 ⟨P, hP, he⟩
      exact hcomp.2 e (by simp [heF])
    have hfsNodup : fs.Nodup := List.Nodup.of_map row hparts.2.1
    have hflat := List.nodup_flatMap.mp (by simpa [fs] using hfsNodup)
    have hpatterns_disjoint : ∀ P ∈ C, ∀ Q ∈ C, P ≠ Q →
        Disjoint (rgTorusPatternSupport P) (rgTorusPatternSupport Q) := by
      intro P hP Q hQ hne
      apply Finset.disjoint_left.mpr
      intro v hvP hvQ
      obtain ⟨e, heP, hevP⟩ := Finset.mem_biUnion.mp hvP
      obtain ⟨f, hfQ, hevQ⟩ := Finset.mem_biUnion.mp hvQ
      have hPle : P ∈ ps := (hpsmem P).2 hP
      have hQle : Q ∈ ps := (hpsmem Q).2 hQ
      have hPle' : P.1 ∈ ps.unattach := by
        exact List.mem_unattach.mpr ⟨P.2, by simpa using hPle⟩
      have hQle' : Q.1 ∈ ps.unattach := by
        exact List.mem_unattach.mpr ⟨Q.2, by simpa using hQle⟩
      have hne' : P.1 ≠ Q.1 := by
        intro heq
        exact hne (Subtype.ext heq)
      have hdisLists : List.Disjoint P.1.toList Q.1.toList :=
        List.Pairwise.forall hflat.2 hPle' hQle' hne'
      by_cases hef : e = f
      · subst f
        have heList : e ∈ P.1.toList := Finset.mem_toList.mpr heP
        have hfList : e ∈ Q.1.toList := Finset.mem_toList.mpr hfQ
        exact (List.disjoint_left.mp hdisLists heList) hfList
      · have heM := hFamilySub P hP heP
        have hfM := hFamilySub Q hQ hfQ
        exact (Finset.disjoint_left.mp (M.2.1 e heM f hfM hef)) hevP hevQ
    refine ⟨hUsub, ?_⟩
    intro P hP
    refine ⟨?_, ?_⟩
    · intro e he
      have heM := hFamilySub P hP he
      refine Finset.mem_sdiff.mpr ⟨heM, ?_⟩
      intro heU
      have heF : e ∈ fs := (hfsMem e).2 ⟨P, hP, he⟩
      have heRowLeft : row e ∈ U.toList.map row := by
        exact List.mem_map.mpr ⟨e, Finset.mem_toList.mpr heU, rfl⟩
      have heRowRight : row e ∈ fs.map row := List.mem_map.mpr ⟨e, heF, rfl⟩
      exact (List.disjoint_left.mp hparts.2.2 heRowLeft) heRowRight
    · intro Q hQ hne
      exact hpatterns_disjoint P hP Q hQ hne
  · rintro ⟨hUsub, hAllowed⟩
    have hFamilySub : ∀ P ∈ C, P.1 ⊆ M.1 \ U := fun P hP => (hAllowed P hP).1
    have hpsPairwiseAux : ∀ l : List (RGTorusPattern T), l.Nodup →
        (∀ P ∈ l, P ∈ C) →
        l.Pairwise (fun P Q => List.Disjoint P.1.toList Q.1.toList) := by
      intro l
      induction l with
      | nil => intro _ _; simp
      | cons P tail ih =>
        intro hndup hall
        simp only [List.pairwise_cons]
        refine ⟨?_, ih (List.nodup_cons.mp hndup).2 (by
          intro Q hQ
          exact hall Q (List.mem_cons_of_mem P hQ))⟩
        intro Q hQ
        have hPmem : P ∈ C := hall P (by simp)
        have hQmem : Q ∈ C := hall Q (List.mem_cons_of_mem P hQ)
        have hPQ : P ≠ Q := by
          intro hEq
          subst Q
          exact (List.nodup_cons.mp hndup).1 hQ
        apply List.disjoint_left.mpr
        intro e heP heQ
        have hvP : e.1.1 ∈ rgTorusPatternSupport P := by
          apply Finset.mem_biUnion.mpr
          exact ⟨e, Finset.mem_toList.mp heP, hblack e⟩
        have hvQ : e.1.1 ∈ rgTorusPatternSupport Q := by
          apply Finset.mem_biUnion.mpr
          exact ⟨e, Finset.mem_toList.mp heQ, hblack e⟩
        exact (Finset.disjoint_left.mp ((hAllowed P hPmem).2 Q hQmem hPQ)) hvP hvQ
    have hpsPairwise : ps.Pairwise (fun P Q => List.Disjoint P.1.toList Q.1.toList) :=
      hpsPairwiseAux ps hpsnodup (fun P hP => (hpsmem P).1 hP)
    have hfsNodup : fs.Nodup := by
      change (ps.flatMap fun P => P.1.toList).Nodup
      rw [List.nodup_flatMap]
      constructor
      · intro P hP
        exact Finset.nodup_toList P.1
      · exact hpsPairwise
    have hcross : List.Disjoint U.toList fs := by
      apply List.disjoint_left.mpr
      intro e heU heF
      obtain ⟨P, hP, heP⟩ := (hfsMem e).1 heF
      have heNotU : e ∉ U := (Finset.mem_sdiff.mp (hFamilySub P hP heP)).2
      exact heNotU (Finset.mem_toList.mp heU)
    have hlistNodup : (U.toList ++ fs).Nodup := by
      apply List.nodup_append'.mpr
      exact ⟨Finset.nodup_toList U, hfsNodup, hcross⟩
    have hmemM : ∀ e ∈ U.toList ++ fs, e ∈ M.1 := by
      intro e he
      simp only [List.mem_append] at he
      rcases he with heU | heF
      · exact hUsub (Finset.mem_toList.mp heU)
      · obtain ⟨P, hP, heP⟩ := (hfsMem e).1 heF
        exact (Finset.mem_sdiff.mp (hFamilySub P hP heP)).1
    have hrowNodup : List.Nodup (List.map row (U.toList ++ fs)) := by
      apply List.Nodup.map_on (f := row)
      · intro e he f hf hef
        exact hrow_injective M (hmemM e he) (hmemM f hf) hef
      · exact hlistNodup
    refine ⟨?_, ?_⟩
    · simpa only [hfs, List.map_map, row] using hrowNodup
    · intro e he
      have heM : e ∈ M.1 := by
        simp only [List.mem_append] at he
        rcases he with heU | heF
        · exact hUsub (Finset.mem_toList.mp heU)
        · obtain ⟨P, hP, heP⟩ := (hfsMem e).1 heF
          exact (Finset.mem_sdiff.mp (hFamilySub P hP heP)).1
      exact heM

private theorem overlappingWitnessInsertion_completionActivity_sum
    {Ξ : Type} [TopologicalSpace Ξ] {T : RGTorusShape}
    (D : RGAdmissible Ξ) (β : ℝ) (ξ : Ξ) (hT : T ∈ D.tori)
    (U : Finset (RGTorusEdgeOrbit T)) (M : RGTorusPerfectEdgeMatching T)
    (hU : IsRGTorusEdgeMatching U) :
    (∑ C : Finset (RGTorusPattern T),
      if IsRGBerezinInsertionCompletion U C M then
        rgInsertedPatternFamilyActivity D β ξ hT C else 0) =
      if U ⊆ M.1 then
        ((rgTorusPatternCompletion (D.torusCoefficient β ξ T hT) (M.1 \ U) : ℝ) : ℂ)
      else 0 := by
  classical
  have hterm (C : Finset (RGTorusPattern T)) :
      (if IsRGBerezinInsertionCompletion U C M then
        rgInsertedPatternFamilyActivity D β ξ hT C else 0) =
      (if U ⊆ M.1 ∧ IsAllowedRGFamily (M.1 \ U) C then
        rgInsertedPatternFamilyActivity D β ξ hT C else 0) := by
    by_cases hcomp : IsRGBerezinInsertionCompletion U C M
    · have hall := (overlappingWitnessInsertion_completion_iff_allowed U C M hU).mp hcomp
      simp [hcomp, hall]
    · have hnall : ¬ (U ⊆ M.1 ∧ IsAllowedRGFamily (M.1 \ U) C) := by
        intro h
        exact hcomp ((overlappingWitnessInsertion_completion_iff_allowed U C M hU).mpr h)
      simp [hcomp, hnall]
  simp_rw [hterm]
  by_cases hUM : U ⊆ M.1
  · simp only [hUM, true_and]
    have hsum :
        (∑ C : Finset (RGTorusPattern T),
          if IsAllowedRGFamily (M.1 \ U) C then
            rgInsertedPatternFamilyActivity D β ξ hT C else 0) =
          ((∑ C : Finset (RGTorusPattern T),
            if IsAllowedRGFamily (M.1 \ U) C then
              ∏ P ∈ C, D.torusCoefficient β ξ T hT P else 0 : ℝ) : ℂ) := by
      rw [Complex.ofReal_sum]
      apply Finset.sum_congr rfl
      intro C hC
      by_cases hallowed : IsAllowedRGFamily (M.1 \ U) C
      · simp [hallowed, rgInsertedPatternFamilyActivity, Complex.ofReal_prod]
      · simp [hallowed]
    rw [hsum]
    simp [rgTorusPatternCompletion, Finset.sum_filter]
  · simp [hUM]

private theorem overlappingWitnessInsertion_matchingExpansion
    {Ξ : Type} [TopologicalSpace Ξ] {T : RGTorusShape}
    (D : RGAdmissible Ξ) (marked : RGMarkedEnvelopeBounds D)
    (β : ℝ) (hβ : β ∈ D.betaRange) (ξ : Ξ) (hξ : ξ ∈ D.parameterRange)
    (hT : T ∈ D.tori) (x : QuotientHexVertex (rgPeriodLattice T.basis))
    (s : ℕ) (hs : 1 ≤ s) (M : RGTorusPerfectEdgeMatching T)
    (w : LiquidHoneycombWeights) (y : Fin 3 → ℂ) :
    (∑ U : Finset (RGTorusEdgeOrbit T),
      if hU : IsConnectedRGPartialMatching U then
        ∑ C : Finset (RGTorusPattern T),
          if IsRGBerezinInsertionCompletion U C M then
            (((markedUnionCoefficientEnv D marked β hβ ξ hξ T hT x s hs U hU : ℝ) : ℂ) *
              rgInsertedPatternFamilyActivity D β ξ hT C) *
                rgBerezinMatchingSign M * rgBerezinMatchingEdgeWeight w y M
          else 0
      else 0) =
      (rgBerezinMatchingSign M * rgBerezinMatchingEdgeWeight w y M) *
        ((rgTorusPatternCompletion (D.torusCoefficient β ξ T hT) M.1 *
          interactingWitnessCount (marked.marked β ξ T hT) x s M.1 : ℝ) : ℂ) := by
  classical
  let c := D.torusCoefficient β ξ T hT
  let sw := rgBerezinMatchingSign M * rgBerezinMatchingEdgeWeight w y M
  have hCsum (U : Finset (RGTorusEdgeOrbit T)) (hU : IsConnectedRGPartialMatching U) :
      (∑ C : Finset (RGTorusPattern T),
        if IsRGBerezinInsertionCompletion U C M then
          (((markedUnionCoefficientEnv D marked β hβ ξ hξ T hT x s hs U hU : ℝ) : ℂ) *
            rgInsertedPatternFamilyActivity D β ξ hT C) * sw else 0) =
        ((markedUnionCoefficientEnv D marked β hβ ξ hξ T hT x s hs U hU : ℝ) : ℂ) *
          (if U ⊆ M.1 then
            ((rgTorusPatternCompletion c (M.1 \ U) : ℝ) : ℂ) else 0) * sw := by
    calc
      _ = ∑ C : Finset (RGTorusPattern T),
            (((markedUnionCoefficientEnv D marked β hβ ξ hξ T hT x s hs U hU : ℝ) : ℂ) *
              (if IsRGBerezinInsertionCompletion U C M then
                rgInsertedPatternFamilyActivity D β ξ hT C else 0)) * sw := by
          apply Finset.sum_congr rfl
          intro C hC
          by_cases hc : IsRGBerezinInsertionCompletion U C M <;>
            simp [hc, mul_assoc]
      _ = ((markedUnionCoefficientEnv D marked β hβ ξ hξ T hT x s hs U hU : ℝ) : ℂ) *
            (∑ C : Finset (RGTorusPattern T),
              if IsRGBerezinInsertionCompletion U C M then
                rgInsertedPatternFamilyActivity D β ξ hT C else 0) * sw := by
          rw [Finset.mul_sum, Finset.sum_mul]
      _ = _ := by
          rw [overlappingWitnessInsertion_completionActivity_sum D β ξ hT U M hU.1]
  let pred : Finset (RGTorusEdgeOrbit T) → Prop := fun U =>
    IsConnectedRGPartialMatching U ∧ U ⊆ M.1
  let term (U : Finset (RGTorusEdgeOrbit T)) : ℂ :=
    if hU : pred U then
      ((markedUnionCoefficientEnv D marked β hβ ξ hξ T hT x s hs U hU.1 : ℝ) *
        rgTorusPatternCompletion c (M.1 \ U)) else 0
  have hsupport :
      (∑ U : Finset (RGTorusEdgeOrbit T),
        if hU : IsConnectedRGPartialMatching U then
          (((markedUnionCoefficientEnv D marked β hβ ξ hξ T hT x s hs U hU : ℝ) : ℂ) *
            (if U ⊆ M.1 then
              ((rgTorusPatternCompletion c (M.1 \ U) : ℝ) : ℂ) else 0)) else 0) =
        ∑ U : {U : Finset (RGTorusEdgeOrbit T) // pred U},
          (term U.1) := by
    classical
    have hterm (U : Finset (RGTorusEdgeOrbit T)) :
        (if hU : IsConnectedRGPartialMatching U then
          (((markedUnionCoefficientEnv D marked β hβ ξ hξ T hT x s hs U hU : ℝ) : ℂ) *
            (if U ⊆ M.1 then
              ((rgTorusPatternCompletion c (M.1 \ U) : ℝ) : ℂ) else 0)) else 0) =
        term U := by
      by_cases hU : IsConnectedRGPartialMatching U
      · by_cases hUM : U ⊆ M.1
        · simp [term, pred, hU, hUM, Complex.ofReal_mul]
        · simp [term, pred, hU, hUM]
      · simp [term, pred, hU]
    calc
      _ = ∑ U : Finset (RGTorusEdgeOrbit T), term U := by
            apply Finset.sum_congr rfl
            intro U hU
            exact hterm U
      _ = ∑ U ∈ (Finset.univ : Finset (Finset (RGTorusEdgeOrbit T))).filter pred,
            (term U) := by
              rw [Finset.sum_filter]
              apply Finset.sum_congr rfl
              intro U hU
              by_cases hp : pred U
              · rw [if_pos hp]
              · simp [term, hp]
      _ = ∑ U : {U : Finset (RGTorusEdgeOrbit T) // pred U}, term U.1 := by
            exact Finset.sum_subtype
              (s := (Finset.univ : Finset (Finset (RGTorusEdgeOrbit T))).filter pred)
              (by intro U; simp [pred]) (fun U => term U)
  have hmerge := (overlappingWitnessInsertion_mergeBijection_of_envelopeBounds D marked β hβ ξ hξ
    T hT x s hs M).2
  have hfactor :
      (∑ U : Finset (RGTorusEdgeOrbit T),
        if hU : IsConnectedRGPartialMatching U then
          ∑ C : Finset (RGTorusPattern T),
            if IsRGBerezinInsertionCompletion U C M then
              (((markedUnionCoefficientEnv D marked β hβ ξ hξ T hT x s hs U hU : ℝ) : ℂ) *
                rgInsertedPatternFamilyActivity D β ξ hT C) * sw else 0
        else 0) =
      (∑ U : Finset (RGTorusEdgeOrbit T),
        if hU : IsConnectedRGPartialMatching U then
          (((markedUnionCoefficientEnv D marked β hβ ξ hξ T hT x s hs U hU : ℝ) : ℂ) *
            (if U ⊆ M.1 then
              ((rgTorusPatternCompletion c (M.1 \ U) : ℝ) : ℂ) else 0)) else 0) * sw := by
    calc
      _ = ∑ U : Finset (RGTorusEdgeOrbit T),
            (if hU : IsConnectedRGPartialMatching U then
              (((markedUnionCoefficientEnv D marked β hβ ξ hξ T hT x s hs U hU : ℝ) : ℂ) *
                (if U ⊆ M.1 then
                  ((rgTorusPatternCompletion c (M.1 \ U) : ℝ) : ℂ) else 0)) else 0) * sw := by
          apply Finset.sum_congr rfl
          intro U hUfin
          by_cases hconn : IsConnectedRGPartialMatching U
          · simpa [hconn] using hCsum U hconn
          · simp [hconn]
      _ = _ := by rw [Finset.sum_mul]
  have hcast :
      (∑ U : {U : Finset (RGTorusEdgeOrbit T) // pred U}, term U.1) =
        ∑ U : {U : Finset (RGTorusEdgeOrbit T) // pred U},
          ((markedUnionCoefficientEnv D marked β hβ ξ hξ T hT x s hs U.1 U.2.1 *
            rgTorusPatternCompletion c (M.1 \ U.1) : ℝ) : ℂ) := by
    apply Finset.sum_congr rfl
    intro U hU
    simp [term, pred, U.2]
  calc
    _ = (∑ U : Finset (RGTorusEdgeOrbit T),
          if hU : IsConnectedRGPartialMatching U then
            (((markedUnionCoefficientEnv D marked β hβ ξ hξ T hT x s hs U hU : ℝ) : ℂ) *
              (if U ⊆ M.1 then
                ((rgTorusPatternCompletion c (M.1 \ U) : ℝ) : ℂ) else 0)) else 0) * sw := by
          simpa [sw, mul_assoc] using hfactor
    _ = (∑ U : {U : Finset (RGTorusEdgeOrbit T) // pred U}, term U) * sw := by
          rw [hsupport]
    _ = (sw * ((rgTorusPatternCompletion c M.1 *
          interactingWitnessCount (marked.marked β ξ T hT) x s M.1 : ℝ) : ℂ)) := by
          rw [hcast, ← Complex.ofReal_sum]
          rw [← hmerge]
          ring

/-- All clauses of `lem:overlapping-witness-insertion` for a fixed root and threshold. -/
structure OverlappingWitnessInsertionConclusionEnv {Ξ : Type} [TopologicalSpace Ξ]
    (D : RGAdmissible Ξ) (marked : RGMarkedEnvelopeBounds D)
    (β : ℝ) (hβ : β ∈ D.betaRange) (ξ : Ξ) (hξ : ξ ∈ D.parameterRange)
    (T : RGTorusShape) (hT : T ∈ D.tori)
    (x : QuotientHexVertex (rgPeriodLattice T.basis)) (s : ℕ) (hs : 1 ≤ s)
    (w : LiquidHoneycombWeights) (y : Fin 3 → ℂ) : Prop where
  matchingIdentity : ∀ M : RGTorusPerfectEdgeMatching T,
    Function.Bijective
        (mergeRGOriginalInsertionData (marked.marked β ξ T hT) x s M) ∧
      rgTorusPatternCompletion (D.torusCoefficient β ξ T hT) M.1 *
          interactingWitnessCount (marked.marked β ξ T hT) x s M.1 =
        ∑ U : {U : Finset (RGTorusEdgeOrbit T) //
            IsConnectedRGPartialMatching U ∧ U ⊆ M.1},
          markedUnionCoefficientEnv D marked β hβ ξ hξ T hT x s hs U.1 U.2.1 *
            rgTorusPatternCompletion (D.torusCoefficient β ξ T hT) (M.1 \ U.1)
  berezinInsertion :
    berezin (Fintype.card (HexCoord ⧸ rgPeriodLattice T.basis))
        (overlappingWitnessInsertionPolynomialEnv D marked β hβ ξ hξ T hT x s hs w y *
          IsNilpotent.exp
            (rgBerezinFreeSource T w y (fun _ => 0) +
              rgBerezinPatternPotential D β ξ T hT w y (fun _ => 0))) =
      ∑ U : Finset (RGTorusEdgeOrbit T),
        if hU : IsConnectedRGPartialMatching U then
          ∑ M : RGTorusPerfectEdgeMatching T,
            ∑ C : Finset (RGTorusPattern T),
              if IsRGBerezinInsertionCompletion U C M then
                ((markedUnionCoefficientEnv D marked β hβ ξ hξ T hT x s hs U hU : ℝ) : ℂ) *
                  rgInsertedPatternFamilyActivity D β ξ hT C *
                    rgBerezinMatchingSign M * rgBerezinMatchingEdgeWeight w y M
              else 0
        else 0
  compositeIdentity :
    berezin (Fintype.card (HexCoord ⧸ rgPeriodLattice T.basis))
        (overlappingWitnessInsertionPolynomialEnv D marked β hβ ξ hξ T hT x s hs w y *
          IsNilpotent.exp
            (rgBerezinFreeSource T w y (fun _ => 0) +
              rgBerezinPatternPotential D β ξ T hT w y (fun _ => 0))) =
      ∑ M : RGTorusPerfectEdgeMatching T,
        (rgBerezinMatchingSign M * rgBerezinMatchingEdgeWeight w y M) *
          ((rgTorusPatternCompletion (D.torusCoefficient β ξ T hT) M.1 *
            interactingWitnessCount (marked.marked β ξ T hT) x s M.1 : ℝ) : ℂ)
  coefficientSupportSize : ∀ (U : Finset (RGTorusEdgeOrbit T))
      (hU : IsConnectedRGPartialMatching U),
      markedUnionCoefficientEnv D marked β hβ ξ hξ T hT x s hs U hU ≠ 0 →
      x ∈ rgTorusEdgeFamilySupport U ∧
        max (s : ℝ) (D.fatSize β) ≤ (U.card : ℝ)

/-- The exact source node: merged witness insertion, with no determinant inverse and therefore
valid for singular twists. The source `B_β` is `D.fatSize β`. -/
theorem overlappingWitnessInsertion_node_of_envelopeBounds {Ξ : Type} [TopologicalSpace Ξ]
    (D : RGAdmissible Ξ) (marked : RGMarkedEnvelopeBounds D)
    (β : ℝ) (hβ : β ∈ D.betaRange) (ξ : Ξ) (hξ : ξ ∈ D.parameterRange)
    (T : RGTorusShape) (hT : T ∈ D.tori)
    (x : QuotientHexVertex (rgPeriodLattice T.basis)) (s : ℕ) (hs : 1 ≤ s)
    (w : LiquidHoneycombWeights) (y : Fin 3 → ℂ) :
    OverlappingWitnessInsertionConclusionEnv D marked β hβ ξ hξ T hT x s hs w y := by
  classical
  have hberezinInsertion :
      berezin (Fintype.card (HexCoord ⧸ rgPeriodLattice T.basis))
          (overlappingWitnessInsertionPolynomialEnv D marked β hβ ξ hξ T hT x s hs w y *
            IsNilpotent.exp
              (rgBerezinFreeSource T w y (fun _ => 0) +
                rgBerezinPatternPotential D β ξ T hT w y (fun _ => 0))) =
        ∑ U : Finset (RGTorusEdgeOrbit T),
          if hU : IsConnectedRGPartialMatching U then
            ∑ M : RGTorusPerfectEdgeMatching T,
              ∑ C : Finset (RGTorusPattern T),
                if IsRGBerezinInsertionCompletion U C M then
                  ((markedUnionCoefficientEnv D marked β hβ ξ hξ T hT x s hs U hU : ℝ) : ℂ) *
                    rgInsertedPatternFamilyActivity D β ξ hT C *
                      rgBerezinMatchingSign M * rgBerezinMatchingEdgeWeight w y M
                else 0
          else 0 := by
    unfold overlappingWitnessInsertionPolynomialEnv
    rw [Finset.sum_mul, map_sum]
    apply Finset.sum_congr rfl
    intro U hUfin
    by_cases hconn : IsConnectedRGPartialMatching U
    · simp only [dif_pos hconn]
      exact overlappingWitnessInsertion_berezinInsertion_of_envelopeBounds D marked β hβ ξ hξ T hT x s hs
        w y U hconn
    · simp [hconn]
  refine ⟨?_, hberezinInsertion, ?_, ?_⟩
  · intro M
    exact overlappingWitnessInsertion_mergeBijection_of_envelopeBounds D marked β hβ ξ hξ T hT x s hs M
  · calc
      berezin (Fintype.card (HexCoord ⧸ rgPeriodLattice T.basis))
          (overlappingWitnessInsertionPolynomialEnv D marked β hβ ξ hξ T hT x s hs w y *
            IsNilpotent.exp
              (rgBerezinFreeSource T w y (fun _ => 0) +
                rgBerezinPatternPotential D β ξ T hT w y (fun _ => 0))) =
          ∑ U : Finset (RGTorusEdgeOrbit T),
            if hU : IsConnectedRGPartialMatching U then
              ∑ M : RGTorusPerfectEdgeMatching T,
                ∑ C : Finset (RGTorusPattern T),
                  if IsRGBerezinInsertionCompletion U C M then
                    ((markedUnionCoefficientEnv D marked β hβ ξ hξ T hT x s hs U hU : ℝ) : ℂ) *
                      rgInsertedPatternFamilyActivity D β ξ hT C *
                        rgBerezinMatchingSign M * rgBerezinMatchingEdgeWeight w y M
                  else 0
            else 0 := hberezinInsertion
      _ = ∑ M : RGTorusPerfectEdgeMatching T,
            ∑ U : Finset (RGTorusEdgeOrbit T),
              if hU : IsConnectedRGPartialMatching U then
                ∑ C : Finset (RGTorusPattern T),
                  if IsRGBerezinInsertionCompletion U C M then
                    ((markedUnionCoefficientEnv D marked β hβ ξ hξ T hT x s hs U hU : ℝ) : ℂ) *
                      rgInsertedPatternFamilyActivity D β ξ hT C *
                        rgBerezinMatchingSign M * rgBerezinMatchingEdgeWeight w y M
                  else 0
              else 0 := by
            calc
              _ = ∑ U : Finset (RGTorusEdgeOrbit T),
                    ∑ M : RGTorusPerfectEdgeMatching T,
                      if hU : IsConnectedRGPartialMatching U then
                        ∑ C : Finset (RGTorusPattern T),
                          if IsRGBerezinInsertionCompletion U C M then
                            ((markedUnionCoefficientEnv D marked β hβ ξ hξ T hT x s hs U hU : ℝ) : ℂ) *
                              rgInsertedPatternFamilyActivity D β ξ hT C *
                                rgBerezinMatchingSign M * rgBerezinMatchingEdgeWeight w y M
                          else 0
                      else 0 := by
                    apply Finset.sum_congr rfl
                    intro U hUfin
                    by_cases hconn : IsConnectedRGPartialMatching U <;> simp [hconn]
              _ = _ := by rw [Finset.sum_comm]
      _ = ∑ M : RGTorusPerfectEdgeMatching T,
            (rgBerezinMatchingSign M * rgBerezinMatchingEdgeWeight w y M) *
              ((rgTorusPatternCompletion (D.torusCoefficient β ξ T hT) M.1 *
                interactingWitnessCount (marked.marked β ξ T hT) x s M.1 : ℝ) : ℂ) := by
            apply Finset.sum_congr rfl
            intro M hM
            exact overlappingWitnessInsertion_matchingExpansion D marked β hβ ξ hξ hT
              x s hs M w y
  · intro U hU hz
    unfold markedUnionCoefficientEnv at hz
    obtain ⟨W, hW, _⟩ := Finset.exists_ne_zero_of_sum_ne_zero hz
    have hWmem : W ∈ marked.marked β ξ T hT := (Finset.mem_filter.mp hW).1
    obtain ⟨hx, hsW, hWU⟩ := (Finset.mem_filter.mp hW).2
    have hxU : x ∈ rgTorusEdgeFamilySupport U :=
      rgTorusPattern_edges_support_subset hWU hx
    have hcard : rgTorusPatternSize W ≤ U.card := by
      simpa [rgTorusPatternSize] using Finset.card_le_card hWU
    have hsR : (s : ℝ) ≤ (rgTorusPatternSize W : ℝ) := by exact_mod_cast hsW
    have hUR : (rgTorusPatternSize W : ℝ) ≤ (U.card : ℝ) := Nat.cast_le.mpr hcard
    have hBR : D.fatSize β ≤ (rgTorusPatternSize W : ℝ) :=
      marked.marked_size β hβ ξ hξ T hT W hWmem
    exact ⟨hxU, max_le_iff.mpr ⟨hsR.trans hUR, hBR.trans hUR⟩⟩
end
end TiltedIsing.Impl.RG

