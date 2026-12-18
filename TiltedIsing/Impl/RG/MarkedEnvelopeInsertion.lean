-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.OverlappingWitnessInsertion
public import TiltedIsing.Impl.RG.RGMarkedEnvelopeBounds

import Mathlib.Tactic

/-!
# The overlapping witness insertion for a condition-(W) record: the merge identity

See the proof of Lemma 5.45 [`lem:overlapping-witness-insertion`]; eq. (5.58) [`eq:marked-union-coefficient`]. Counterpart of `InteractingWitnessCount.lean`,
`MarkedUnionCoefficient.lean` and `OverlappingWitnessInsertion.lean` with the faithful record
`RGMarkedEnvelopeBounds` in place of `RGMarkedWitnessBounds`. The old
statements use the record only through the family `marked.marked` and the size bound
`marked.overlap_fat_size`; the new record supplies both (`marked`, `marked_size`). The proofs are
those of the old files with the premise changed; declarations carry the suffix `Env` (definitions)
or `_of_envelopeBounds` (theorems).
-/

@[expose] public section

namespace TiltedIsing.Impl.RG

open Classical SimpleGraph TiltedIsing.Impl.Lozenge

/-- The coefficient `b_{x,s}(U)` of eq. (5.58) [`eq:marked-union-coefficient`] for a condition-(W) record: the marked
family is `marked.marked`. Counterpart of `markedUnionCoefficient`. -/
noncomputable def markedUnionCoefficientEnv {Ξ : Type} [TopologicalSpace Ξ]
    (D : RGAdmissible Ξ) (marked : RGMarkedEnvelopeBounds D)
    (β : ℝ) (hβ : β ∈ D.betaRange) (ξ : Ξ) (hξ : ξ ∈ D.parameterRange)
    (T : RGTorusShape) (hT : T ∈ D.tori)
    (x : QuotientHexVertex (rgPeriodLattice T.basis)) (s : ℕ) (_hs : 1 ≤ s)
    (U : Finset (RGTorusEdgeOrbit T))
    (_hU : IsConnectedRGPartialMatching U) : ℝ := by
  classical
  exact ∑ W ∈ (marked.marked β ξ T hT).filter (fun W =>
      x ∈ rgTorusPatternSupport W ∧ s ≤ rgTorusPatternSize W ∧ W.1 ⊆ U),
    ∑ C ∈ (Finset.univ : Finset (Finset (RGTorusPattern T))).filter
      (IsRGMarkedOverlapFamily W.1 U),
      ∏ P ∈ C, D.torusCoefficient β ξ T hT P

/-- The indicator of the event `cB_x(s)` is bounded by its witness count (§5.6 [`sec:interacting-witnesses`]), for
a condition-(W) record. Counterpart of `interactingWitness_event_le_count`; the proof uses only the
family `marked.marked`. -/
theorem interactingWitness_event_le_count_of_envelopeBounds
    {Ξ : Type} [TopologicalSpace Ξ] (D : RGAdmissible Ξ)
    (marked : RGMarkedEnvelopeBounds D) (weights : LiquidHoneycombWeights)
    (β : ℝ) (hβ : β ∈ D.betaRange) (ξ : Ξ) (hξ : ξ ∈ D.parameterRange)
    (T : RGTorusShape) (hT : T ∈ D.tori) (Bβ : ℝ)
    (hB : ∀ W ∈ marked.marked β ξ T hT,
      Bβ ≤ (rgTorusPatternSize W : ℝ))
    (x : QuotientHexVertex (rgPeriodLattice T.basis)) (s : ℕ) (hs : 1 ≤ s)
    (M : Finset (RGTorusEdgeOrbit T)) :
    interactingWitnessIndicator
        (interactingWitnessEvent (marked.marked β ξ T hT) x s M) ≤
      interactingWitnessCount (marked.marked β ξ T hT) x s M := by
  classical
  by_cases he : interactingWitnessEvent (marked.marked β ξ T hT) x s M
  · obtain ⟨W, hW, hx, hsW, hocc⟩ := he
    let F := (marked.marked β ξ T hT).filter (fun W =>
      x ∈ rgTorusPatternSupport W ∧ s ≤ rgTorusPatternSize W)
    have hmem : W ∈ F := by
      simp [F, hW, hx, hsW]
    have hsingle :
        (if interactingWitnessOccurs M W then (1 : ℝ) else 0) ≤
          ∑ W ∈ F, if interactingWitnessOccurs M W then (1 : ℝ) else 0 :=
      Finset.single_le_sum (s := F)
        (f := fun W => if interactingWitnessOccurs M W then (1 : ℝ) else 0)
        (fun W _ => by split_ifs <;> norm_num) hmem
    have hcount : (1 : ℝ) ≤
        interactingWitnessCount (marked.marked β ξ T hT) x s M := by
      calc
        1 = (if interactingWitnessOccurs M W then (1 : ℝ) else 0) := by simp [hocc]
        _ ≤ ∑ W ∈ F, if interactingWitnessOccurs M W then (1 : ℝ) else 0 := hsingle
        _ = interactingWitnessCount (marked.marked β ξ T hT) x s M := by
          simp [interactingWitnessCount, F]
    rw [interactingWitnessIndicator, if_pos ⟨W, hW, hx, hsW, hocc⟩]
    exact hcount
  · rw [interactingWitnessIndicator, if_neg he]
    unfold interactingWitnessCount
    positivity

/-- The allowed expansion families in the unused part of a perfect matching are exactly the
remainder families which miss the merged support. -/
private theorem rgAllowedComplement_iff_insertionRemainder {T : RGTorusShape}
    (M : RGTorusPerfectEdgeMatching T) (U : Finset (RGTorusEdgeOrbit T))
    (hU : U ⊆ M.1) (R : Finset (RGTorusPattern T)) :
    IsAllowedRGFamily (M.1 \ U) R ↔ IsRGInsertionRemainder M U R := by
  constructor
  · intro h
    refine ⟨?_, ?_, ?_⟩
    · intro P hP e he
      exact (Finset.mem_sdiff.mp ((h P hP).1 he)).1
    · intro P hP Q hQ hne
      exact (h P hP).2 Q hQ hne
    · intro P hP
      have hPU := h P hP
      apply Finset.disjoint_left.mpr
      intro v hvP hvU
      obtain ⟨e, heP, hev⟩ := Finset.mem_biUnion.mp hvP
      obtain ⟨f, hfU, hvf⟩ := Finset.mem_biUnion.mp hvU
      have heM : e ∈ M.1 := (Finset.mem_sdiff.mp (hPU.1 heP)).1
      have heNotU : e ∉ U := (Finset.mem_sdiff.mp (hPU.1 heP)).2
      have hfM : f ∈ M.1 := hU hfU
      have hef : e ≠ f := by
        intro hef
        subst f
        exact heNotU hfU
      exact (Finset.disjoint_left.mp (M.2.1 e heM f hfM hef)) hev hvf
  · intro h
    intro P hP
    refine ⟨?_, ?_⟩
    · intro e heP
      refine Finset.mem_sdiff.mpr ⟨h.1 P hP heP, ?_⟩
      intro heU
      have hvP : e.1.1 ∈ rgTorusPatternSupport P :=
        Finset.mem_biUnion.mpr ⟨e, heP, by simp [rgTorusEdgeOrbitSupport]⟩
      have hvU : e.1.1 ∈ rgTorusEdgeFamilySupport U :=
        Finset.mem_biUnion.mpr ⟨e, heU, by simp [rgTorusEdgeOrbitSupport]⟩
      exact (Finset.disjoint_left.mp (h.2.2 P hP)) hvP hvU
    · intro Q hQ hne
      exact h.2.1 P hP Q hQ hne

/-- The connected merged edge sets which occur in the reindexing of the scalar identity. -/
private abbrev RGInsertionMergedSupports {T : RGTorusShape}
    (M : RGTorusPerfectEdgeMatching T) :=
  {U : Finset (RGTorusEdgeOrbit T) // IsConnectedRGPartialMatching U ∧ U ⊆ M.1}

private abbrev RGInsertionMarkedWitnesses {T : RGTorusShape}
    (family : Finset (RGTorusPattern T))
    (x : QuotientHexVertex (rgPeriodLattice T.basis)) (s : ℕ)
    (U : Finset (RGTorusEdgeOrbit T)) :=
  {W : RGTorusPattern T // W ∈ family.filter (fun W =>
    x ∈ rgTorusPatternSupport W ∧ s ≤ rgTorusPatternSize W ∧ W.1 ⊆ U)}

private abbrev RGInsertionTouchingFamilies {T : RGTorusShape}
    (U : Finset (RGTorusEdgeOrbit T)) (W : RGTorusPattern T) :=
  {C : Finset (RGTorusPattern T) // C ∈
    (Finset.univ : Finset (Finset (RGTorusPattern T))).filter
      (IsRGMarkedOverlapFamily W.1 U)}

private abbrev RGInsertionComplementFamilies {T : RGTorusShape}
    (M : RGTorusPerfectEdgeMatching T) (U : Finset (RGTorusEdgeOrbit T)) :=
  {R : Finset (RGTorusPattern T) // R ∈
    (Finset.univ : Finset (Finset (RGTorusPattern T))).filter
      (IsAllowedRGFamily (M.1 \ U))}

private abbrev RGInsertionCoordinates {T : RGTorusShape}
    (family : Finset (RGTorusPattern T))
    (x : QuotientHexVertex (rgPeriodLattice T.basis)) (s : ℕ)
    (M : RGTorusPerfectEdgeMatching T) :=
  Σ U : RGInsertionMergedSupports M,
    Σ W : RGInsertionMarkedWitnesses family x s U.1,
      Σ C : RGInsertionTouchingFamilies U.1 W.1,
        RGInsertionComplementFamilies M U.1

private abbrev RGInsertionOriginalWitnesses {T : RGTorusShape}
    (family : Finset (RGTorusPattern T))
    (x : QuotientHexVertex (rgPeriodLattice T.basis)) (s : ℕ)
    (M : RGTorusPerfectEdgeMatching T) :=
  {W : RGTorusPattern T // W ∈ family.filter (fun W =>
    x ∈ rgTorusPatternSupport W ∧ s ≤ rgTorusPatternSize W ∧ W.1 ⊆ M.1)}

private abbrev RGInsertionAllowedFamilies {T : RGTorusShape}
    (M : RGTorusPerfectEdgeMatching T) :=
  {C : Finset (RGTorusPattern T) // C ∈
    (Finset.univ : Finset (Finset (RGTorusPattern T))).filter (IsAllowedRGFamily M.1)}

private noncomputable def rgOriginalInsertionProductEquiv {T : RGTorusShape}
    (family : Finset (RGTorusPattern T))
    (x : QuotientHexVertex (rgPeriodLattice T.basis)) (s : ℕ)
    (M : RGTorusPerfectEdgeMatching T) :
    RGOriginalInsertionData family x s M ≃
      RGInsertionOriginalWitnesses family x s M × RGInsertionAllowedFamilies M := by
  exact {
    toFun := fun d => (⟨d.1.1, by
      simpa [RGInsertionOriginalWitnesses, IsRGInsertionWitness] using d.2.1⟩,
      ⟨d.1.2, by simpa [RGInsertionAllowedFamilies] using d.2.2⟩)
    invFun := fun q => ⟨(q.1.1, q.2.1), by
      constructor
      · simp only [IsRGInsertionWitness]
        rcases Finset.mem_filter.mp q.1.2 with ⟨hfamily, hrest⟩
        exact ⟨hfamily, hrest.1, hrest.2.1, hrest.2.2⟩
      · exact (Finset.mem_filter.mp q.2.2).2⟩
    left_inv := by intro d; rfl
    right_inv := by intro q; cases q with | mk w c => rfl
  }

private noncomputable def rgMergedInsertionCoordinatesEquiv {T : RGTorusShape}
    (family : Finset (RGTorusPattern T))
    (x : QuotientHexVertex (rgPeriodLattice T.basis)) (s : ℕ)
    (M : RGTorusPerfectEdgeMatching T) :
    RGMergedInsertionData family x s M ≃ RGInsertionCoordinates family x s M := by
  classical
  exact {
    toFun := fun d =>
      ⟨⟨d.U, ⟨d.hU_connected, d.hU_subset⟩⟩,
        ⟨d.W, by
          simp [RGInsertionMarkedWitnesses]
          exact ⟨d.hW_counted.1, d.hW_counted.2.1,
            d.hW_counted.2.2.1, d.hW_subset⟩⟩,
        ⟨d.C, by simpa [RGInsertionTouchingFamilies] using d.hC_merged⟩,
        ⟨d.R, by
          simpa [RGInsertionComplementFamilies] using
            (rgAllowedComplement_iff_insertionRemainder M d.U d.hU_subset d.R).2
              d.hR_remainder⟩⟩
    invFun := fun q => {
      U := q.1.1
      hU_connected := q.1.2.1
      hU_subset := q.1.2.2
      W := q.2.1.1
      hW_counted := by
        have hw := Finset.mem_filter.mp q.2.1.2
        exact ⟨hw.1, hw.2.1, hw.2.2.1,
          Finset.Subset.trans hw.2.2.2 q.1.2.2⟩
      hW_subset := (Finset.mem_filter.mp q.2.1.2).2.2.2
      C := q.2.2.1.1
      hC_merged := by simpa [RGInsertionTouchingFamilies] using
        (Finset.mem_filter.mp q.2.2.1.2).2
      R := q.2.2.2.1
      hR_remainder := (rgAllowedComplement_iff_insertionRemainder M q.1.1
        q.1.2.2 q.2.2.2.1).1 (by
          simpa [RGInsertionComplementFamilies] using
            (Finset.mem_filter.mp q.2.2.2.2).2)
    }
    left_inv := by
      intro d
      exact rgMergedInsertionData_ext rfl rfl rfl rfl
    right_inv := by
      intro q
      rcases q with ⟨⟨U, hU⟩, ⟨W, hW⟩, ⟨C, hC⟩, ⟨R, hR⟩⟩
      rfl
  }

/-- The original witness/family sum is exactly the product of the named matching completion and
the named witness count. -/
private theorem rgOriginalInsertion_sum_eq_completion_mul_count {T : RGTorusShape}
    (family : Finset (RGTorusPattern T))
    (x : QuotientHexVertex (rgPeriodLattice T.basis)) (s : ℕ)
    (M : RGTorusPerfectEdgeMatching T) (c : RGTorusPattern T → ℝ) :
    (∑ d : RGOriginalInsertionData family x s M, rgOriginalInsertionWeight c d) =
      rgTorusPatternCompletion c M.1 * interactingWitnessCount family x s M.1 := by
  classical
  let e := rgOriginalInsertionProductEquiv family x s M
  let f : RGInsertionOriginalWitnesses family x s M × RGInsertionAllowedFamilies M → ℝ :=
    fun q => ∏ P ∈ q.2.1, c P
  have hsum :
      (∑ d : RGOriginalInsertionData family x s M, rgOriginalInsertionWeight c d) =
        ∑ q : RGInsertionOriginalWitnesses family x s M × RGInsertionAllowedFamilies M, f q := by
    calc
      _ = ∑ d : RGOriginalInsertionData family x s M, f (e d) := by
        apply Finset.sum_congr rfl
        intro d hd
        rfl
      _ = _ := Equiv.sum_comp e f
  have hfactor :
      (∑ q : RGInsertionOriginalWitnesses family x s M × RGInsertionAllowedFamilies M, f q) =
        (∑ _w : RGInsertionOriginalWitnesses family x s M, (1 : ℝ)) *
          ∑ C : RGInsertionAllowedFamilies M, ∏ P ∈ C.1, c P := by
    rw [Fintype.sum_prod_type]
    calc
      _ = ∑ _w : RGInsertionOriginalWitnesses family x s M,
            (1 : ℝ) * ∑ C : RGInsertionAllowedFamilies M, ∏ P ∈ C.1, c P := by
        apply Finset.sum_congr rfl
        intro w hw
        simp [f]
      _ = _ := by rw [Finset.sum_mul]
  have hcomp :
      (∑ C : RGInsertionAllowedFamilies M, ∏ P ∈ C.1, c P) =
        rgTorusPatternCompletion c M.1 := by
    unfold rgTorusPatternCompletion
    symm
    exact Finset.sum_subtype
      (s := (Finset.univ : Finset (Finset (RGTorusPattern T))).filter
        (IsAllowedRGFamily M.1))
      (by intro C; rfl)
      (fun C => ∏ P ∈ C, c P)
  have hcount :
      (∑ _w : RGInsertionOriginalWitnesses family x s M, (1 : ℝ)) =
        interactingWitnessCount family x s M.1 := by
    let S := family.filter (fun W =>
      x ∈ rgTorusPatternSupport W ∧ s ≤ rgTorusPatternSize W ∧ W.1 ⊆ M.1)
    let B := family.filter (fun W =>
      x ∈ rgTorusPatternSupport W ∧ s ≤ rgTorusPatternSize W)
    have hS : S = B.filter (fun W => W.1 ⊆ M.1) := by
      ext W
      simp [S, B, and_assoc]
    calc
      (∑ _w : RGInsertionOriginalWitnesses family x s M, (1 : ℝ)) =
          ∑ W ∈ S, (1 : ℝ) := by
        symm
        exact Finset.sum_subtype S (by intro W; rfl) (fun _ => 1)
      _ = ∑ W ∈ B.filter (fun W => W.1 ⊆ M.1), (1 : ℝ) := by rw [hS]
      _ = interactingWitnessCount family x s M.1 := by
        unfold interactingWitnessCount interactingWitnessOccurs
        simp only [B]
        rw [Finset.sum_filter]
        apply Finset.sum_congr rfl
        intro W hW
        simp
  calc
    (∑ d : RGOriginalInsertionData family x s M, rgOriginalInsertionWeight c d) =
        ∑ q : RGInsertionOriginalWitnesses family x s M × RGInsertionAllowedFamilies M, f q :=
      hsum
    _ = (∑ _w : RGInsertionOriginalWitnesses family x s M, (1 : ℝ)) *
          ∑ C : RGInsertionAllowedFamilies M, ∏ P ∈ C.1, c P := hfactor
    _ = rgTorusPatternCompletion c M.1 * interactingWitnessCount family x s M.1 := by
      rw [hcomp, hcount]
      ring

/-- The merged-data sum is the named marked-union coefficient times the completion on the
complementary matching (the proof of Lemma 5.45 [`lem:overlapping-witness-insertion`]). -/
private theorem rgMergedInsertion_sum_eq_markedUnion_mul_completion
    {Ξ : Type} [TopologicalSpace Ξ] {T : RGTorusShape}
    (D : RGAdmissible Ξ) (marked : RGMarkedEnvelopeBounds D)
    (β : ℝ) (hβ : β ∈ D.betaRange) (ξ : Ξ) (hξ : ξ ∈ D.parameterRange)
    (hT : T ∈ D.tori) (x : QuotientHexVertex (rgPeriodLattice T.basis))
    (s : ℕ) (hs : 1 ≤ s) (M : RGTorusPerfectEdgeMatching T) :
    (∑ d : RGMergedInsertionData (marked.marked β ξ T hT) x s M,
      rgMergedInsertionWeight (D.torusCoefficient β ξ T hT) d) =
      ∑ U : RGInsertionMergedSupports M,
        markedUnionCoefficientEnv D marked β hβ ξ hξ T hT x s hs U.1 U.2.1 *
          rgTorusPatternCompletion (D.torusCoefficient β ξ T hT) (M.1 \ U.1) := by
  classical
  let family := marked.marked β ξ T hT
  let c := D.torusCoefficient β ξ T hT
  let e := rgMergedInsertionCoordinatesEquiv family x s M
  have hmark (U : RGInsertionMergedSupports M) :
      (∑ W : RGInsertionMarkedWitnesses family x s U.1,
        ∑ C : RGInsertionTouchingFamilies U.1 W.1, ∏ P ∈ C.1, c P) =
        markedUnionCoefficientEnv D marked β hβ ξ hξ T hT x s hs U.1 U.2.1 := by
    unfold markedUnionCoefficientEnv
    have hinner (W : RGTorusPattern T) :
        (∑ C : RGInsertionTouchingFamilies U.1 W, ∏ P ∈ C.1, c P) =
          ∑ C ∈ (Finset.univ : Finset (Finset (RGTorusPattern T))).filter
              (IsRGMarkedOverlapFamily W.1 U.1),
            ∏ P ∈ C, c P := by
      symm
      exact Finset.sum_subtype
        (s := (Finset.univ : Finset (Finset (RGTorusPattern T))).filter
          (IsRGMarkedOverlapFamily W.1 U.1))
        (by intro C; rfl)
        (fun C => ∏ P ∈ C, c P)
    calc
      (∑ W : RGInsertionMarkedWitnesses family x s U.1,
        ∑ C : RGInsertionTouchingFamilies U.1 W.1, ∏ P ∈ C.1, c P) =
          ∑ W : RGInsertionMarkedWitnesses family x s U.1,
            ∑ C ∈ (Finset.univ : Finset (Finset (RGTorusPattern T))).filter
                (IsRGMarkedOverlapFamily W.1 U.1),
              ∏ P ∈ C, c P := by
        apply Finset.sum_congr rfl
        intro W hW
        simpa [c] using hinner W
      _ =
          ∑ W ∈ family.filter (fun W =>
              x ∈ rgTorusPatternSupport W ∧ s ≤ rgTorusPatternSize W ∧ W.1 ⊆ U.1),
            ∑ C ∈ (Finset.univ : Finset (Finset (RGTorusPattern T))).filter
                (IsRGMarkedOverlapFamily W.1 U.1),
              ∏ P ∈ C, c P := by
        symm
        exact Finset.sum_subtype
          (s := family.filter (fun W =>
            x ∈ rgTorusPatternSupport W ∧ s ≤ rgTorusPatternSize W ∧ W.1 ⊆ U.1))
          (by intro W; rfl)
          (fun W => ∑ C ∈ (Finset.univ : Finset (Finset (RGTorusPattern T))).filter
            (IsRGMarkedOverlapFamily W.1 U.1), ∏ P ∈ C, c P)
      _ = _ := by simpa [family, c]
  have hcomp (U : RGInsertionMergedSupports M) :
      (∑ R : RGInsertionComplementFamilies M U.1, ∏ P ∈ R.1, c P) =
        rgTorusPatternCompletion c (M.1 \ U.1) := by
    unfold rgTorusPatternCompletion
    symm
    exact Finset.sum_subtype
      (s := (Finset.univ : Finset (Finset (RGTorusPattern T))).filter
        (IsAllowedRGFamily (M.1 \ U.1)))
      (by intro R; rfl)
      (fun R => ∏ P ∈ R, c P)
  have hcoordinate :
      (∑ d : RGMergedInsertionData family x s M, rgMergedInsertionWeight c d) =
        ∑ U : RGInsertionMergedSupports M,
          ∑ W : RGInsertionMarkedWitnesses family x s U.1,
            ∑ C : RGInsertionTouchingFamilies U.1 W.1,
              ∑ R : RGInsertionComplementFamilies M U.1,
                (∏ P ∈ C.1, c P) * (∏ P ∈ R.1, c P) := by
    calc
      _ = ∑ q : RGInsertionCoordinates family x s M,
            rgMergedInsertionWeight c (e.symm q) := by
        exact (Equiv.sum_comp e.symm (fun d => rgMergedInsertionWeight c d)).symm
      _ = ∑ U : RGInsertionMergedSupports M,
            ∑ W : RGInsertionMarkedWitnesses family x s U.1,
              ∑ C : RGInsertionTouchingFamilies U.1 W.1,
                ∑ R : RGInsertionComplementFamilies M U.1,
                  (∏ P ∈ C.1, c P) * (∏ P ∈ R.1, c P) := by
        simp only [RGInsertionCoordinates, Fintype.sum_sigma]
        apply Finset.sum_congr rfl
        intro U hU
        apply Finset.sum_congr rfl
        intro W hW
        apply Finset.sum_congr rfl
        intro C hC
        apply Finset.sum_congr rfl
        intro R hR
        rfl
  calc
    (∑ d : RGMergedInsertionData family x s M, rgMergedInsertionWeight c d) =
        ∑ U : RGInsertionMergedSupports M,
          ∑ W : RGInsertionMarkedWitnesses family x s U.1,
            ∑ C : RGInsertionTouchingFamilies U.1 W.1,
              ∑ R : RGInsertionComplementFamilies M U.1,
                (∏ P ∈ C.1, c P) * (∏ P ∈ R.1, c P) := hcoordinate
    _ = ∑ U : RGInsertionMergedSupports M,
          markedUnionCoefficientEnv D marked β hβ ξ hξ T hT x s hs U.1 U.2.1 *
            rgTorusPatternCompletion c (M.1 \ U.1) := by
      apply Finset.sum_congr rfl
      intro U hU
      calc
        (∑ W : RGInsertionMarkedWitnesses family x s U.1,
          ∑ C : RGInsertionTouchingFamilies U.1 W.1,
            ∑ R : RGInsertionComplementFamilies M U.1,
              (∏ P ∈ C.1, c P) * (∏ P ∈ R.1, c P)) =
            ∑ W : RGInsertionMarkedWitnesses family x s U.1,
              ∑ C : RGInsertionTouchingFamilies U.1 W.1,
                (∏ P ∈ C.1, c P) *
                  ∑ R : RGInsertionComplementFamilies M U.1, ∏ P ∈ R.1, c P := by
          simp only [← Finset.mul_sum]
        _ = (∑ W : RGInsertionMarkedWitnesses family x s U.1,
              (∑ C : RGInsertionTouchingFamilies U.1 W.1, ∏ P ∈ C.1, c P) *
                ∑ R : RGInsertionComplementFamilies M U.1, ∏ P ∈ R.1, c P) := by
          apply Finset.sum_congr rfl
          intro W hW
          exact (Finset.sum_mul _ _ _).symm
        _ = (∑ W : RGInsertionMarkedWitnesses family x s U.1,
              ∑ C : RGInsertionTouchingFamilies U.1 W.1, ∏ P ∈ C.1, c P) *
              ∑ R : RGInsertionComplementFamilies M U.1, ∏ P ∈ R.1, c P := by
          exact (Finset.sum_mul _ _ _).symm
        _ = markedUnionCoefficientEnv D marked β hβ ξ hξ T hT x s hs U.1 U.2.1 *
              rgTorusPatternCompletion c (M.1 \ U.1) := by rw [hmark U, hcomp U]

/-! ### Helper statement — finite-data bijection

`overlappingWitnessInsertion_finiteDataBijection` proves bijectivity of the combinatorial
reindexing and preservation of the finite product weight. The target theorem below identifies
the resulting sums with the named completion, witness count and marked-union coefficient.
-/

/-- The matching identity in the proof of Lemma 5.45 [`lem:overlapping-witness-insertion`], using the repository's named pattern completion,
witness count and marked-union coefficient. -/
theorem overlappingWitnessInsertion_mergeBijection_of_envelopeBounds
    {Ξ : Type} [TopologicalSpace Ξ] (D : RGAdmissible Ξ)
    (marked : RGMarkedEnvelopeBounds D)
    (β : ℝ) (hβ : β ∈ D.betaRange) (ξ : Ξ) (hξ : ξ ∈ D.parameterRange)
    (T : RGTorusShape) (hT : T ∈ D.tori)
    (x : QuotientHexVertex (rgPeriodLattice T.basis)) (s : ℕ) (hs : 1 ≤ s)
    (M : RGTorusPerfectEdgeMatching T) :
    Function.Bijective
        (mergeRGOriginalInsertionData (marked.marked β ξ T hT) x s M) ∧
      rgTorusPatternCompletion (D.torusCoefficient β ξ T hT) M.1 *
          interactingWitnessCount (marked.marked β ξ T hT) x s M.1 =
        ∑ U : {U : Finset (RGTorusEdgeOrbit T) //
            IsConnectedRGPartialMatching U ∧ U ⊆ M.1},
          markedUnionCoefficientEnv D marked β hβ ξ hξ T hT x s hs U.1 U.2.1 *
            rgTorusPatternCompletion (D.torusCoefficient β ξ T hT) (M.1 \ U.1) := by
  classical
  let family := marked.marked β ξ T hT
  let c := D.torusCoefficient β ξ T hT
  constructor
  · exact (overlappingWitnessInsertion_mergeEquiv family x s M).bijective
  · calc
      rgTorusPatternCompletion c M.1 * interactingWitnessCount family x s M.1 =
          ∑ d : RGOriginalInsertionData family x s M, rgOriginalInsertionWeight c d :=
        (rgOriginalInsertion_sum_eq_completion_mul_count family x s M c).symm
      _ = ∑ d : RGMergedInsertionData family x s M, rgMergedInsertionWeight c d :=
        overlappingWitnessInsertion_weightedSum family x s M c
      _ = ∑ U : {U : Finset (RGTorusEdgeOrbit T) //
            IsConnectedRGPartialMatching U ∧ U ⊆ M.1},
            markedUnionCoefficientEnv D marked β hβ ξ hξ T hT x s hs U.1 U.2.1 *
              rgTorusPatternCompletion c (M.1 \ U.1) := by
        simpa [RGInsertionMergedSupports, family, c] using
          rgMergedInsertion_sum_eq_markedUnion_mul_completion D marked β hβ ξ hξ hT x s hs M

end TiltedIsing.Impl.RG

