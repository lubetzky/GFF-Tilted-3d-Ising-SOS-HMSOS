-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Tetris.QuotientActivityEstimate
public import TiltedIsing.Impl.Tetris.QuotientActualBudget

@[expose] public section

open scoped Classical

namespace TiltedIsing.Impl.Tetris

/-- One reference arrow occurrence on a direction-labelled quotient edge orbit. The index is
its position among the `|h(head)-h(tail)|` arrows on that orbit. -/
abbrev QuotientReferenceArrowOccurrence (Q : FiniteTransverseQuotient)
    (h : QuotientPeriodicHeight Q) :=
  Σ e : QuotientEdgeOrbit Q,
    Fin (Int.natAbs (h.1 (quotientEdgeLift Q e).2 - h.1 (quotientEdgeLift Q e).1))

private noncomputable instance quotientReferenceArrowOccurrenceFintype
    (Q : FiniteTransverseQuotient) (h : QuotientPeriodicHeight Q) :
    Fintype (QuotientReferenceArrowOccurrence Q h) := by
  classical
  letI : Finite (TransverseQuotientSites Q) := transverseQuotientSites_finite Q
  letI : Fintype (TransverseQuotientSites Q) := Fintype.ofFinite _
  infer_instance

/-- A quotient reference plaquette: either the reference dot at a transverse class or one of the
reference arrow occurrences on a direction-labelled edge orbit. The edge direction is retained,
including for loops and parallel edges (the proof of Lemma 2.15 [`lem:quotient-one-step`]). -/
inductive QuotientReferencePlaquette (Q : FiniteTransverseQuotient)
    (h : QuotientPeriodicHeight Q) where
  | dot (v : TransverseQuotientSites Q)
  | arrow (a : QuotientReferenceArrowOccurrence Q h)

/-- The dot or edge neighborhood of a quotient support, in the finite reference carrier. -/
def quotientReferenceIncident (Q : FiniteTransverseQuotient)
    (h : QuotientPeriodicHeight Q) (D : Finset (TransverseQuotientSites Q)) :
    QuotientReferencePlaquette Q h → Prop
  | .dot v => v ∈ quotientAffectedVertices Q D
  | .arrow a => a.1 ∈ quotientAffectedEdgeOrbits Q D

/-- Supports allowed by a finite set of quotient reference dots and arrows. Every reference
plaquette incident to the support neighborhood lies in `W`, as in
Proposition 2.14 [`prop:positive-budget`]; the proof of Lemma 2.15 [`lem:quotient-one-step`]. -/
def IsQuotientReferenceBudgetSupport (Q : FiniteTransverseQuotient)
    (h : QuotientPeriodicHeight Q)
    (W : Finset (QuotientReferencePlaquette Q h))
    (D : Finset (TransverseQuotientSites Q)) : Prop :=
  D.Nonempty ∧ ((quotientSupportGraph Q).induce (D : Set _)).Connected ∧
    ∀ q : QuotientReferencePlaquette Q h,
      quotientReferenceIncident Q h D q → q ∈ W

/-- The reference-dot roots represented in a finite quotient reference window. -/
noncomputable def quotientReferenceWindowRoots (Q : FiniteTransverseQuotient)
    (h : QuotientPeriodicHeight Q) (W : Finset (QuotientReferencePlaquette Q h)) :
    Finset (TransverseQuotientSites Q) := by
  classical
  exact W.image fun q => match q with
    | .dot v => v
    | .arrow a => a.1.1

/-- The allowed connected quotient supports selected by a finite reference window. -/
noncomputable def quotientReferenceBudgetSupports (Q : FiniteTransverseQuotient)
    (h : QuotientPeriodicHeight Q) (W : Finset (QuotientReferencePlaquette Q h)) :
    Finset (Finset (TransverseQuotientSites Q)) := by
  classical
  let R := quotientReferenceWindowRoots Q h W
  exact R.powerset.filter (IsQuotientReferenceBudgetSupport Q h W)

@[simp] theorem mem_quotientReferenceBudgetSupports (Q : FiniteTransverseQuotient)
    (h : QuotientPeriodicHeight Q) (W : Finset (QuotientReferencePlaquette Q h))
    (D : Finset (TransverseQuotientSites Q)) :
    D ∈ quotientReferenceBudgetSupports Q h W ↔
      D ⊆ quotientReferenceWindowRoots Q h W ∧
        IsQuotientReferenceBudgetSupport Q h W D := by
  classical
  simp [quotientReferenceBudgetSupports]

/-- The actual quotient compatible-family gas in a finite reference window. -/
noncomputable def quotientReferenceBudgetSum (β : ℝ) (Q : FiniteTransverseQuotient)
    (h : QuotientPeriodicHeight Q) (W : Finset (QuotientReferencePlaquette Q h)) : ENNReal := by
  classical
  let S := quotientReferenceBudgetSupports Q h W
  let A := S.powerset.filter QuotientActualSupportsCompatible
  exact ∑ F ∈ A, ∏ D ∈ F, quotientDefectActivity β Q h (D : Set _)

private noncomputable def quotientReferenceArrowOccurrencesFor
    (Q : FiniteTransverseQuotient) (h : QuotientPeriodicHeight Q)
    (A : Finset (QuotientEdgeOrbit Q)) :
    Finset (QuotientReferenceArrowOccurrence Q h) := by
  classical
  exact A.sigma fun e => Finset.univ

private theorem quotientReferenceArrowOccurrences_card
    (Q : FiniteTransverseQuotient) (h : QuotientPeriodicHeight Q)
    (A : Finset (QuotientEdgeOrbit Q)) :
    (quotientReferenceArrowOccurrencesFor Q h A).card =
      ∑ e ∈ A,
        Int.natAbs (h.1 (quotientEdgeLift Q e).2 - h.1 (quotientEdgeLift Q e).1) := by
  classical
  simp [quotientReferenceArrowOccurrencesFor, Finset.card_sigma]

private theorem quotientReferenceArrowOccurrences_card_eq_indicator_sum
    (Q : FiniteTransverseQuotient) (h : QuotientPeriodicHeight Q)
    (A : Finset (QuotientEdgeOrbit Q)) :
    (quotientReferenceArrowOccurrencesFor Q h A).card =
      ∑ a ∈ (Finset.univ : Finset (QuotientReferenceArrowOccurrence Q h)),
        if a.1 ∈ A then 1 else 0 := by
  classical
  have hset : quotientReferenceArrowOccurrencesFor Q h A =
      (Finset.univ : Finset (QuotientReferenceArrowOccurrence Q h)).filter
        (fun a => a.1 ∈ A) := by
    ext a
    simp [quotientReferenceArrowOccurrencesFor]
  rw [hset]
  rw [Finset.card_eq_sum_ones]
  rw [Finset.sum_filter]

/-- On a support whose required reference plaquettes lie in `W`, the reference-arrow gradient
is bounded by the number of window plaquettes. -/
theorem quotientReferenceArrowCount_le_window
    (Q : FiniteTransverseQuotient) (h : QuotientPeriodicHeight Q)
    (W : Finset (QuotientReferencePlaquette Q h))
    (D : Finset (TransverseQuotientSites Q))
    (hD : IsQuotientReferenceBudgetSupport Q h W D) :
    quotientReferenceArrowCount Q h D ≤ W.card := by
  classical
  let A := quotientAffectedEdgeOrbits Q D
  let T := quotientReferenceArrowOccurrencesFor Q h A
  let image := T.image QuotientReferencePlaquette.arrow
  have hinj : Set.InjOn (QuotientReferencePlaquette.arrow (Q := Q) (h := h)) T := by
    intro a ha b hb hab
    cases hab
    rfl
  have himage : image.card = T.card := Finset.card_image_iff.mpr hinj
  have hsub : image ⊆ W := by
    intro q hq
    rcases Finset.mem_image.mp hq with ⟨a, ha, rfl⟩
    exact hD.2.2 (.arrow a) (by
      change a.1 ∈ quotientAffectedEdgeOrbits Q D
      exact (Finset.mem_sigma.mp ha).1)
  have hcard := Finset.card_le_card hsub
  calc
    quotientReferenceArrowCount Q h D =
        ∑ e ∈ A,
          Int.natAbs (h.1 (quotientEdgeLift Q e).2 - h.1 (quotientEdgeLift Q e).1) := by
            simp [quotientReferenceArrowCount, A]
    _ = T.card := (quotientReferenceArrowOccurrences_card Q h A).symm
    _ = image.card := himage.symm
    _ ≤ W.card := hcard

/-- Every support square supplies a root dot in its reference window, so the number of roots is
at most the window size. -/
theorem quotientReferenceWindowRoots_card_le
    (Q : FiniteTransverseQuotient) (h : QuotientPeriodicHeight Q)
    (W : Finset (QuotientReferencePlaquette Q h)) :
    (quotientReferenceWindowRoots Q h W).card ≤ W.card := by
  classical
  exact Finset.card_image_le

/-- Every allowed support is rooted by the reference-dot projection of `W`. -/
theorem quotientReferenceBudgetSupport_subset_roots
    (Q : FiniteTransverseQuotient) (h : QuotientPeriodicHeight Q)
    (W : Finset (QuotientReferencePlaquette Q h))
    (D : Finset (TransverseQuotientSites Q))
    (hD : IsQuotientReferenceBudgetSupport Q h W D) :
    D ⊆ quotientReferenceWindowRoots Q h W := by
  classical
  intro v hv
  change v ∈ (W.image fun q => match q with
    | .dot w => w
    | .arrow a => a.1.1)
  apply Finset.mem_image.mpr
  refine ⟨QuotientReferencePlaquette.dot v, ?_, ?_⟩
  · apply hD.2.2
    change v ∈ quotientAffectedVertices Q D
    unfold quotientAffectedVertices
    apply Finset.mem_image.mpr
    refine ⟨(v, 0), Finset.mem_product.mpr ⟨hv, Finset.mem_univ _⟩, ?_⟩
    have hclass : QuotientAddGroup.mk (squareCornerVertex
        (quotientSiteRepresentative Q v) (0 : Fin 4)) = v := by
      simpa [squareCornerVertex] using quotientSiteRepresentative_spec Q v
    exact hclass
  · rfl

private def quotientCornerEdgeTailOffset (i : Fin 4) : Square :=
  if i.val = 0 then (-1, 0) else if i.val = 1 then (0, -1) else (-1, -1)

private theorem cornerEdge_tail_eq_add (v : Square) (i : Fin 4) :
    (cornerEdge v i).2 = v + quotientCornerEdgeTailOffset i := by
  fin_cases i <;> simp [cornerEdge, quotientCornerEdgeTailOffset, Prod.ext_iff] <;> omega

private theorem quotientCornerEdgeOrbit_eq_of_lift (Q : FiniteTransverseQuotient)
    (v : TransverseQuotientSites Q) (x : Square)
    (hv : QuotientAddGroup.mk x = v) (i : Fin 4) :
    quotientCornerEdgeOrbit Q v i =
      (QuotientAddGroup.mk (cornerEdge x i).2, quotientCornerEdgeAxis i) := by
  apply Prod.ext
  · unfold quotientCornerEdgeOrbit
    change QuotientAddGroup.mk (cornerEdge (quotientSiteRepresentative Q v) i).2 =
      QuotientAddGroup.mk (cornerEdge x i).2
    rw [cornerEdge_tail_eq_add, cornerEdge_tail_eq_add,
      QuotientAddGroup.mk_add, QuotientAddGroup.mk_add,
      quotientSiteRepresentative_spec Q v, hv]
  · rfl

private theorem squareCornerEdgeTail_near (x : Square) (i j : Fin 4) :
    x = (cornerEdge (squareCornerVertex x j) i).2 ∨
      SqStarAdj x (cornerEdge (squareCornerVertex x j) i).2 := by
  fin_cases i <;> fin_cases j <;>
    simp [squareCornerVertex, cornerEdge, SqStarAdj, Prod.ext_iff] <;> omega

private theorem sqStarAdj_symm_local {x y : Square} (hxy : SqStarAdj x y) :
    SqStarAdj y x := by
  rcases hxy with ⟨hne, hd⟩
  refine ⟨hne.symm, ?_⟩
  rw [show y.1 - x.1 = -(x.1 - y.1) by omega,
    show y.2 - x.2 = -(x.2 - y.2) by omega,
    Int.natAbs_neg, Int.natAbs_neg]
  exact hd

private theorem quotientSqStarAdj_symm_local {Q : FiniteTransverseQuotient}
    {v w : TransverseQuotientSites Q} (hvw : quotientSqStarAdj Q v w) :
    quotientSqStarAdj Q w v := by
  rcases hvw with heq | ⟨x, y, hx, hy, hadj⟩
  · exact Or.inl heq.symm
  · exact Or.inr ⟨y, x, hy, hx, sqStarAdj_symm_local hadj⟩

/-- If an edge orbit occurs in the local edge neighborhood of a support, some support square is
at `*`-distance at most one from the edge tail. This remains true for loops and for edge orbits
identified by short periods. -/
theorem quotientAffectedEdge_has_nearby_support
    (Q : FiniteTransverseQuotient) (D : Finset (TransverseQuotientSites Q))
    (e : QuotientEdgeOrbit Q) (he : e ∈ quotientAffectedEdgeOrbits Q D) :
    ∃ v ∈ D, quotientSqStarAdj Q v e.1 := by
  classical
  rcases (by simpa [quotientAffectedEdgeOrbits] using he) with hcorner | hincident
  · rcases hcorner with ⟨v, hv, i, hve⟩
    rcases Finset.mem_image.mp hv with ⟨q, hq, hqv⟩
    rcases Finset.mem_product.mp hq with ⟨hd, hj⟩
    let d := q.1
    let j := q.2
    let x := quotientSiteRepresentative Q d
    let y := (cornerEdge (squareCornerVertex x j) i).2
    have hcornerEq := quotientCornerEdgeOrbit_eq_of_lift Q v
      (squareCornerVertex x j) hqv i
    have hclassY : QuotientAddGroup.mk y = e.1 := by
      exact (congrArg Prod.fst hcornerEq).symm.trans (congrArg Prod.fst hve)
    rcases squareCornerEdgeTail_near x i j with hsame | hadj
    · refine ⟨d, hd, Or.inl ?_⟩
      exact (quotientSiteRepresentative_spec Q d).symm.trans
        ((congrArg (QuotientAddGroup.mk) hsame).trans hclassY)
    · exact ⟨d, hd, Or.inr ⟨x, y,
        quotientSiteRepresentative_spec Q d, hclassY, hadj⟩⟩
  · have htouch := (Finset.mem_filter.mp hincident).2
    rcases htouch with htail | hhead
    · exact ⟨e.1, htail, Or.inl rfl⟩
    · refine ⟨quotientEdgeHead e, hhead, quotientSqStarAdj_symm_local ?_⟩
      right
      refine ⟨(quotientEdgeLift Q e).1, (quotientEdgeLift Q e).2,
        (quotientEdgeLift_endpoints Q e).1, (quotientEdgeLift_endpoints Q e).2, ?_⟩
      have hdir : SqStarAdj (quotientEdgeLift Q e).1 (quotientEdgeLift Q e).2 := by
        by_cases hzero : e.2.val = 0
        · have hvec : quotientDirectionVector e.2 = (1, 0) := by
            simp [quotientDirectionVector, hzero]
          simp [SqStarAdj, quotientEdgeLift, hvec, Prod.ext_iff] <;> omega
        · have hone : e.2.val = 1 := by omega
          have hvec : quotientDirectionVector e.2 = (0, 1) := by
            simp [quotientDirectionVector, hzero, hone]
          simp [SqStarAdj, quotientEdgeLift, hvec, Prod.ext_iff] <;> omega
      exact hdir

/-- At most nine quotient support squares lie in the closed star of a fixed edge tail. -/
def quotientEdgeTailClosedStar (Q : FiniteTransverseQuotient) (e : QuotientEdgeOrbit Q) :
    Set (TransverseQuotientSites Q) :=
  {v | v = e.1 ∨ quotientSqStarAdj Q v e.1}

private theorem quotientEdgeTailClosedStar_ncard_le_nine
    (Q : FiniteTransverseQuotient) (e : QuotientEdgeOrbit Q) :
    (quotientEdgeTailClosedStar Q e).ncard ≤ 9 := by
  classical
  let G := quotientSupportGraph Q
  let N : Set (TransverseQuotientSites Q) := G.neighborSet e.1
  have hsub : quotientEdgeTailClosedStar Q e ⊆ insert e.1 N := by
    intro v hv
    rcases hv with rfl | hstar
    · exact Set.mem_insert _ _
    · by_cases hne : v = e.1
      · subst v
        exact Set.mem_insert _ _
      · right
        change G.Adj e.1 v
        exact ⟨Ne.symm hne, quotientSqStarAdj_symm_local hstar⟩
  letI : Finite (TransverseQuotientSites Q) := transverseQuotientSites_finite Q
  have hfinite : N.Finite := Set.toFinite _
  have hcardN : N.ncard ≤ 8 := quotientSupportGraph_neighborCount_le_eight Q e.1
  have hfiniteInsert : (insert e.1 N).Finite := hfinite.insert e.1
  have hncard := Set.ncard_le_ncard hsub hfiniteInsert
  have hinsert : (insert e.1 N).ncard ≤ 1 + N.ncard := by
    simpa [Nat.add_comm] using (Set.ncard_insert_le e.1 N)
  omega

/-- For a fixed reference arrow, at most eighteen pairwise compatible supports can have it in
their edge neighborhood. The local closed-star bound above gives the stronger bound nine. -/
noncomputable def quotientCompatibleArrowSupports
    (Q : FiniteTransverseQuotient) (F : Finset (Finset (TransverseQuotientSites Q)))
    (e : QuotientEdgeOrbit Q) : Finset (Finset (TransverseQuotientSites Q)) := by
  classical
  exact F.filter fun D => e ∈ quotientAffectedEdgeOrbits Q D

@[simp] theorem mem_quotientCompatibleArrowSupports
    (Q : FiniteTransverseQuotient) (F : Finset (Finset (TransverseQuotientSites Q)))
    (e : QuotientEdgeOrbit Q) (D : Finset (TransverseQuotientSites Q)) :
    D ∈ quotientCompatibleArrowSupports Q F e ↔
      D ∈ F ∧ e ∈ quotientAffectedEdgeOrbits Q D := by
  classical
  simp [quotientCompatibleArrowSupports]

theorem quotientCompatibleArrowIncidence_le_eighteen
    (Q : FiniteTransverseQuotient) (F : Finset (Finset (TransverseQuotientSites Q)))
    (hF : QuotientActualSupportsCompatible F) (e : QuotientEdgeOrbit Q) :
    (quotientCompatibleArrowSupports Q F e).card ≤ 18 := by
  classical
  let A := quotientCompatibleArrowSupports Q F e
  let witness : Finset (TransverseQuotientSites Q) → TransverseQuotientSites Q := fun D =>
    if hD : D ∈ A then Classical.choose (quotientAffectedEdge_has_nearby_support Q D e
      (mem_quotientCompatibleArrowSupports Q F e D |>.mp (by simpa [A] using hD) |>.2))
    else e.1
  have hwitness (D : Finset (TransverseQuotientSites Q)) (hD : D ∈ A) :
      witness D ∈ D ∧ witness D ∈ quotientEdgeTailClosedStar Q e := by
    rcases Classical.choose_spec (quotientAffectedEdge_has_nearby_support Q D e
      (mem_quotientCompatibleArrowSupports Q F e D |>.mp (by simpa [A] using hD) |>.2)) with
        ⟨hmem, hstar⟩
    have hwit : witness D = Classical.choose (quotientAffectedEdge_has_nearby_support Q D e
        (mem_quotientCompatibleArrowSupports Q F e D |>.mp (by simpa [A] using hD) |>.2)) :=
      dif_pos hD
    constructor
    · simpa [hwit] using hmem
    · change witness D = e.1 ∨ quotientSqStarAdj Q (witness D) e.1
      rw [hwit]
      exact Or.inr hstar
  have hinj : Set.InjOn (fun D : Finset (TransverseQuotientSites Q) => witness D) A := by
    intro D hD E hE heq
    by_contra hne
    have hDbase := (mem_quotientCompatibleArrowSupports Q F e D).mp (by simpa [A] using hD)
    have hEbase := (mem_quotientCompatibleArrowSupports Q F e E).mp (by simpa [A] using hE)
    have hcompat := hF D hDbase.1 E hEbase.1 hne
      (witness D) (hwitness D hD).1 (witness E) (hwitness E hE).1
    exact hcompat (Or.inl heq)
  have hcard : A.card ≤ (quotientEdgeTailClosedStar Q e).ncard := by
    have hfinite : (quotientEdgeTailClosedStar Q e).Finite := by
      letI : Finite (TransverseQuotientSites Q) := transverseQuotientSites_finite Q
      exact Set.toFinite _
    have hsub : (A.image witness : Set (TransverseQuotientSites Q)) ⊆
        quotientEdgeTailClosedStar Q e := by
      intro v hv
      change v ∈ A.image witness at hv
      rcases Finset.mem_image.mp (by simpa using hv) with ⟨D, hD, rfl⟩
      exact (hwitness D hD).2
    calc
      A.card = (A.image witness).card := (Finset.card_image_iff.mpr hinj).symm
      _ = (A.image witness : Set (TransverseQuotientSites Q)).ncard := by
        rw [Set.ncard_coe_finset]
      _ ≤ (quotientEdgeTailClosedStar Q e).ncard :=
        Set.ncard_le_ncard hsub hfinite
  exact hcard.trans ((quotientEdgeTailClosedStar_ncard_le_nine Q e).trans (by norm_num))

/-- The total reference-arrow gradient of a compatible family is bounded by eighteen times the
number of reference plaquettes in its window (the proof of Proposition 2.14 [`prop:positive-budget`]; the proof of Lemma 2.15 [`lem:quotient-one-step`]).
Each arrow occurrence in `W` is counted in at most eighteen edge neighborhoods. -/
theorem quotientCompatibleReferenceArrowCount_sum_le
    (Q : FiniteTransverseQuotient) (h : QuotientPeriodicHeight Q)
    (W : Finset (QuotientReferencePlaquette Q h))
    (F : Finset (Finset (TransverseQuotientSites Q)))
    (hF : QuotientActualSupportsCompatible F)
    (hallowed : ∀ D ∈ F, IsQuotientReferenceBudgetSupport Q h W D) :
    (∑ D ∈ F, quotientReferenceArrowCount Q h D) ≤ 18 * W.card := by
  classical
  let U : Finset (QuotientReferenceArrowOccurrence Q h) := Finset.univ
  have hcard (D : Finset (TransverseQuotientSites Q)) :
      quotientReferenceArrowCount Q h D =
        ∑ a ∈ U, if a.1 ∈ quotientAffectedEdgeOrbits Q D then 1 else 0 := by
    calc
      quotientReferenceArrowCount Q h D =
          (quotientReferenceArrowOccurrencesFor Q h
            (quotientAffectedEdgeOrbits Q D)).card := by
              rw [quotientReferenceArrowOccurrences_card]
              simp [quotientReferenceArrowCount]
      _ = _ := by
        simpa [U] using quotientReferenceArrowOccurrences_card_eq_indicator_sum Q h
          (quotientAffectedEdgeOrbits Q D)
  have hdouble :
      (∑ D ∈ F, quotientReferenceArrowCount Q h D) =
        ∑ a ∈ U, ∑ D ∈ F,
          if a.1 ∈ quotientAffectedEdgeOrbits Q D then 1 else 0 := by
    simp_rw [hcard]
    rw [Finset.sum_comm]
  let WindowArrows := U.filter fun a => QuotientReferencePlaquette.arrow a ∈ W
  have hinner (a : QuotientReferenceArrowOccurrence Q h) :
      (∑ D ∈ F, if a.1 ∈ quotientAffectedEdgeOrbits Q D then 1 else 0) ≤
        if QuotientReferencePlaquette.arrow a ∈ W then 18 else 0 := by
    by_cases hW : QuotientReferencePlaquette.arrow a ∈ W
    · have hfilter :
          (F.filter fun D => a.1 ∈ quotientAffectedEdgeOrbits Q D).card =
            ∑ D ∈ F, if a.1 ∈ quotientAffectedEdgeOrbits Q D then 1 else 0 := by
        rw [Finset.card_eq_sum_ones, Finset.sum_filter]
      rw [if_pos hW]
      rw [← hfilter]
      exact quotientCompatibleArrowIncidence_le_eighteen Q F hF a.1
    · have hzero : ∀ D ∈ F, a.1 ∉ quotientAffectedEdgeOrbits Q D := by
        intro D hD hinc
        have htoken := (hallowed D hD).2.2 (.arrow a) hinc
        exact hW htoken
      have hsum :
          (∑ D ∈ F, if a.1 ∈ quotientAffectedEdgeOrbits Q D then 1 else 0) = 0 := by
        apply Finset.sum_eq_zero
        intro D hD
        simp [hzero D hD]
      simp [hW, hsum]
  have hsumInner :
      (∑ a ∈ U, ∑ D ∈ F,
          if a.1 ∈ quotientAffectedEdgeOrbits Q D then 1 else 0) ≤
        ∑ a ∈ U, if QuotientReferencePlaquette.arrow a ∈ W then 18 else 0 := by
    apply Finset.sum_le_sum
    intro a ha
    exact hinner a
  have hwindowSum :
      (∑ a ∈ U, if QuotientReferencePlaquette.arrow a ∈ W then 18 else 0) =
        18 * WindowArrows.card := by
    calc
      _ = ∑ a ∈ WindowArrows, (18 : ℕ) := by
        rw [Finset.sum_filter]
      _ = 18 * WindowArrows.card := by simp [Nat.mul_comm]
  have hinj : Set.InjOn (QuotientReferencePlaquette.arrow (Q := Q) (h := h))
      WindowArrows := by
    intro a ha b hb hab
    cases hab
    rfl
  have hsub : (WindowArrows.image QuotientReferencePlaquette.arrow :
      Finset (QuotientReferencePlaquette Q h)) ⊆ W := by
    intro q hq
    change q ∈ WindowArrows.image QuotientReferencePlaquette.arrow at hq
    rcases Finset.mem_image.mp hq with ⟨a, ha, rfl⟩
    exact (Finset.mem_filter.mp ha).2
  have hWindowCard : WindowArrows.card ≤ W.card := by
    calc
      WindowArrows.card = (WindowArrows.image QuotientReferencePlaquette.arrow).card :=
        (Finset.card_image_iff.mpr hinj).symm
      _ ≤ W.card := Finset.card_le_card hsub
  calc
    _ = ∑ a ∈ U, ∑ D ∈ F,
        if a.1 ∈ quotientAffectedEdgeOrbits Q D then 1 else 0 := hdouble
    _ ≤ ∑ a ∈ U, if QuotientReferencePlaquette.arrow a ∈ W then 18 else 0 := hsumInner
    _ = 18 * WindowArrows.card := hwindowSum
    _ ≤ 18 * W.card := Nat.mul_le_mul_left 18 hWindowCard

private theorem quotientReferenceBudgetSupports_subset_roots
    (Q : FiniteTransverseQuotient) (h : QuotientPeriodicHeight Q)
    (W : Finset (QuotientReferencePlaquette Q h)) :
    quotientReferenceBudgetSupports Q h W ⊆
      quotientBudgetSupports Q (quotientReferenceWindowRoots Q h W) := by
  intro D hD
  have hmem := (mem_quotientReferenceBudgetSupports Q h W D).mp hD
  exact (mem_quotientBudgetSupports Q (quotientReferenceWindowRoots Q h W) D).2
    ⟨hmem.1, hmem.2.1, hmem.2.2.1⟩

/-- The rooted quotient support sum has the source exponential tail with absolute constants.
The root set is the reference-dot projection of the finite reference window. -/
theorem quotientReferenceBudget_supportWeight_bound
    (Q : FiniteTransverseQuotient) (h : QuotientPeriodicHeight Q)
    (W : Finset (QuotientReferencePlaquette Q h)) (β : ℝ) (hβ : 128 ≤ β) :
    2 * (∑ D ∈ quotientReferenceBudgetSupports Q h W,
      Real.exp (-β * (D.card : ℝ))) ≤ 256 * Real.exp (-β) * W.card := by
  classical
  let R := quotientReferenceWindowRoots Q h W
  let S := quotientReferenceBudgetSupports Q h W
  let r : ℝ := 64 * Real.exp (-β)
  have hq : Real.exp (-β) ≤ (128 : ℝ)⁻¹ := by
    calc
      Real.exp (-β) ≤ Real.exp (-128) := Real.exp_le_exp.mpr (by linarith)
      _ = (Real.exp 128)⁻¹ := Real.exp_neg _
      _ ≤ (129 : ℝ)⁻¹ := by
        apply inv_anti₀ (by norm_num)
        nlinarith [Real.add_one_le_exp (128 : ℝ)]
      _ ≤ (128 : ℝ)⁻¹ := by norm_num
  have hr0 : 0 ≤ r := by positivity [r]
  have hrhalf : r ≤ (1 : ℝ) / 2 := by dsimp [r]; nlinarith
  have hrlt : r < 1 := hrhalf.trans_lt (by norm_num)
  have hgeom : Summable (fun m : ℕ => r ^ (m + 1)) := by
    have hs := summable_geometric_of_lt_one hr0 hrlt
    have hs' := hs.mul_left r
    simpa [pow_succ, mul_comm] using hs'
  have hgeomSum : (∑' m : ℕ, r ^ (m + 1)) = r * (1 - r)⁻¹ := by
    calc
      (∑' m : ℕ, r ^ (m + 1)) = r * ∑' m : ℕ, r ^ m := by
        calc
          _ = ∑' m : ℕ, r * r ^ m := by
            apply tsum_congr
            intro m
            rw [pow_succ]
            ring
          _ = r * ∑' m : ℕ, r ^ m := tsum_mul_left
      _ = r * (1 - r)⁻¹ := by rw [tsum_geometric_of_lt_one hr0 hrlt]
  have hden : (1 : ℝ) / 2 ≤ 1 - r := by linarith
  have hinv : (1 - r)⁻¹ ≤ 2 := by
    simpa using one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 1 / 2) hden
  have htail : (∑' m : ℕ, r ^ (m + 1)) ≤ 2 * r := by
    rw [hgeomSum]
    nlinarith [mul_le_mul_of_nonneg_left hinv hr0]
  have hfiniteTail :
      (∑ m ∈ Finset.range R.card,
        (64 : ℝ) ^ (m + 1) * Real.exp (-β * ((m + 1 : ℕ) : ℝ))) ≤
        128 * Real.exp (-β) := by
    have hterm (m : ℕ) :
        (64 : ℝ) ^ (m + 1) * Real.exp (-β * ((m + 1 : ℕ) : ℝ)) = r ^ (m + 1) := by
      have hexp : Real.exp (-β * ((m + 1 : ℕ) : ℝ)) = Real.exp (-β) ^ (m + 1) := by
        rw [← Real.exp_nat_mul]
        congr 1
        push_cast
        ring
      rw [hexp, ← mul_pow]
    calc
      _ = ∑ m ∈ Finset.range R.card, r ^ (m + 1) := by
        apply Finset.sum_congr rfl
        intro m hm
        rw [hterm]
      _ ≤ ∑' m : ℕ, r ^ (m + 1) :=
        hgeom.sum_le_tsum (Finset.range R.card) (fun _ _ => by positivity)
      _ ≤ 128 * Real.exp (-β) := by
        calc
          _ ≤ 2 * r := htail
          _ = 128 * Real.exp (-β) := by dsimp [r]; ring
  have hsubset : S ⊆ quotientBudgetSupports Q R :=
    quotientReferenceBudgetSupports_subset_roots Q h W
  have hsum :
      (∑ D ∈ S, Real.exp (-β * (D.card : ℝ))) ≤
        quotientSupportWeightSum Q R β := by
    rw [quotientSupportWeightSum]
    apply Finset.sum_le_sum_of_subset_of_nonneg hsubset
    intro D hD hB
    exact Real.exp_nonneg _
  have hcount := quotientSupportWeightSum_le_count Q R β
  have hcountBound := hsum.trans hcount
  have hroots := quotientReferenceWindowRoots_card_le Q h W
  have hfinal :
      (R.card : ℝ) * ∑ m ∈ Finset.range R.card,
          (64 : ℝ) ^ (m + 1) * Real.exp (-β * ((m + 1 : ℕ) : ℝ)) ≤
        128 * Real.exp (-β) * (W.card : ℝ) := by
    calc
      _ ≤ (R.card : ℝ) * (128 * Real.exp (-β)) :=
        mul_le_mul_of_nonneg_left hfiniteTail (Nat.cast_nonneg _)
      _ ≤ 128 * Real.exp (-β) * W.card := by
        have hcoef : 0 ≤ 128 * Real.exp (-β) := by positivity
        have hrootsR : (R.card : ℝ) ≤ (W.card : ℝ) := by
          exact_mod_cast hroots
        have hmul := mul_le_mul_of_nonneg_right hrootsR hcoef
        nlinarith [hmul]
  have hfinal' := hcountBound.trans hfinal
  have hscale := mul_le_mul_of_nonneg_left hfinal' (by norm_num : (0 : ℝ) ≤ 2)
  nlinarith

end TiltedIsing.Impl.Tetris

end
