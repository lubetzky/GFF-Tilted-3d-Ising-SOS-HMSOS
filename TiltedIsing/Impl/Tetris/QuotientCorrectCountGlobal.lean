-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Tetris.QuotientDecorationPeriod
public import TiltedIsing.Impl.Tetris.QuotientInjectivity

@[expose] public section

namespace TiltedIsing.Impl.Tetris

private theorem quotientFiberSupportFinset_eq (Q : FiniteTransverseQuotient)
    (h : QuotientPeriodicHeight Q) (D : Finset (TransverseQuotientSites Q))
    (E : ℕ) (s : QuotientDefectPreimages Q h (D : Set _) E) :
    quotientFiberDefectSupportFinset Q h s.1 = D := by
  apply Finset.coe_injective
  simp [quotientFiberDefectSupportFinset, s.2.1]

private theorem quotientNoPlaneDiff_of_class_not_mem (Q : FiniteTransverseQuotient)
    (h : QuotientPeriodicHeight Q) (D : Finset (TransverseQuotientSites Q)) (E : ℕ)
    (s : QuotientDefectPreimages Q h (D : Set _) E) (x : Square)
    (hx : QuotientAddGroup.mk x ∉ D) : x ∉ PlaneDiffSupport s.1.1 h.1 := by
  rw [quotientFiberDefectSupport_lift Q h s.1,
    quotientFiberSupportFinset_eq Q h D E s]
  simpa [quotientSupportLift] using hx

private theorem squareCornerVertex_cornerSquare_global (v : Square) (i : Fin 4) :
    squareCornerVertex (cornerSquare v i) i = v := by
  fin_cases i <;> norm_num [squareCornerVertex, cornerSquare]

private theorem quotientSquareCornerVertex_congr (Q : FiniteTransverseQuotient)
    {x y : Square} (hxy : QuotientAddGroup.mk (s := Q.periods) x =
      QuotientAddGroup.mk (s := Q.periods) y) (i : Fin 4) :
    QuotientAddGroup.mk (s := Q.periods) (squareCornerVertex x i) =
      QuotientAddGroup.mk (s := Q.periods) (squareCornerVertex y i) := by
  fin_cases i
  · simpa [squareCornerVertex] using hxy
  · change QuotientAddGroup.mk (s := Q.periods) (x.1 + 1, x.2) =
      QuotientAddGroup.mk (s := Q.periods) (y.1 + 1, y.2)
    rw [show (x.1 + 1, x.2) = x + (1, 0) by ext <;> simp,
      show (y.1 + 1, y.2) = y + (1, 0) by ext <;> simp,
      QuotientAddGroup.mk_add, QuotientAddGroup.mk_add, hxy]
  · change QuotientAddGroup.mk (s := Q.periods) (x.1, x.2 + 1) =
      QuotientAddGroup.mk (s := Q.periods) (y.1, y.2 + 1)
    rw [show (x.1, x.2 + 1) = x + (0, 1) by ext <;> simp,
      show (y.1, y.2 + 1) = y + (0, 1) by ext <;> simp,
      QuotientAddGroup.mk_add, QuotientAddGroup.mk_add, hxy]
  · change QuotientAddGroup.mk (s := Q.periods) (x.1 + 1, x.2 + 1) =
      QuotientAddGroup.mk (s := Q.periods) (y.1 + 1, y.2 + 1)
    rw [show (x.1 + 1, x.2 + 1) = x + (1, 1) by ext <;> simp,
      show (y.1 + 1, y.2 + 1) = y + (1, 1) by ext <;> simp,
      QuotientAddGroup.mk_add, QuotientAddGroup.mk_add, hxy]

/-- A corner order at any covering square is determined by the order at its quotient
representative when that representative vertex is affected. Away from the affected set, all four
columns equal the reference graph. -/
private theorem quotientCornerOrder_eq_of_affected_representatives
    (Q : FiniteTransverseQuotient) (h : QuotientPeriodicHeight Q)
    (D : Finset (TransverseQuotientSites Q)) (E : ℕ)
    (s t : QuotientDefectPreimages Q h (D : Set _) E)
    (horders : ∀ v ∈ quotientAffectedVertices Q D,
      decoratedCornerOrder s.1.1 (quotientFiber_admissibleOneStep Q h s.1)
          (quotientSiteRepresentative Q v) =
        decoratedCornerOrder t.1.1 (quotientFiber_admissibleOneStep Q h t.1)
          (quotientSiteRepresentative Q v)) :
    ∀ x : Square,
      decoratedCornerOrder s.1.1 (quotientFiber_admissibleOneStep Q h s.1) x =
        decoratedCornerOrder t.1.1 (quotientFiber_admissibleOneStep Q h t.1) x := by
  classical
  intro x
  obtain ⟨p, hp⟩ := quotientRepresentative_period Q x
  let v := QuotientAddGroup.mk (s := Q.periods) x
  let r := quotientSiteRepresentative Q v
  have hperiodS := quotientDecoratedCornerOrder_period Q s.1.1 s.1.2.1
    (quotientFiber_admissibleOneStep Q h s.1) p r
  have hperiodT := quotientDecoratedCornerOrder_period Q t.1.1 t.1.2.1
    (quotientFiber_admissibleOneStep Q h t.1) p r
  rw [hp]
  by_cases hv : v ∈ quotientAffectedVertices Q D
  · calc
      decoratedCornerOrder s.1.1 (quotientFiber_admissibleOneStep Q h s.1) (r + (p.1 : Square)) =
          decoratedCornerOrder s.1.1 (quotientFiber_admissibleOneStep Q h s.1) r := hperiodS
      _ = decoratedCornerOrder t.1.1 (quotientFiber_admissibleOneStep Q h t.1) r := horders v hv
      _ = decoratedCornerOrder t.1.1 (quotientFiber_admissibleOneStep Q h t.1) (r + (p.1 : Square)) :=
          hperiodT.symm
  · have hcolS (i : Fin 4) :
        column s.1.1 (cornerSquare r i) = column (sosSpin h.1) (cornerSquare r i) := by
      have hnot := quotientNoPlaneDiff_of_class_not_mem Q h D E s (cornerSquare r i) ?_
      · simpa [PlaneDiffSupport] using hnot
      · intro hi
        apply hv
        unfold quotientAffectedVertices
        refine Finset.mem_image.mpr ⟨(QuotientAddGroup.mk (s := Q.periods) (cornerSquare r i), i), ?_, ?_⟩
        · exact Finset.mem_product.mpr ⟨hi, Finset.mem_univ _⟩
        · have hrepspec := quotientSiteRepresentative_spec Q
            (QuotientAddGroup.mk (s := Q.periods) (cornerSquare r i))
          exact (quotientSquareCornerVertex_congr Q hrepspec i).trans
            ((congrArg (QuotientAddGroup.mk (s := Q.periods))
              (squareCornerVertex_cornerSquare_global r i)).trans
                (quotientSiteRepresentative_spec Q v))
    have hcolT (i : Fin 4) :
        column t.1.1 (cornerSquare r i) = column (sosSpin h.1) (cornerSquare r i) := by
      have hnot := quotientNoPlaneDiff_of_class_not_mem Q h D E t (cornerSquare r i) ?_
      · simpa [PlaneDiffSupport] using hnot
      · intro hi
        apply hv
        unfold quotientAffectedVertices
        refine Finset.mem_image.mpr ⟨(QuotientAddGroup.mk (s := Q.periods) (cornerSquare r i), i), ?_, ?_⟩
        · exact Finset.mem_product.mpr ⟨hi, Finset.mem_univ _⟩
        · have hrepspec := quotientSiteRepresentative_spec Q
            (QuotientAddGroup.mk (s := Q.periods) (cornerSquare r i))
          exact (quotientSquareCornerVertex_congr Q hrepspec i).trans
            ((congrArg (QuotientAddGroup.mk (s := Q.periods))
              (squareCornerVertex_cornerSquare_global r i)).trans
                (quotientSiteRepresentative_spec Q v))
    have horder := decoratedCornerOrder_eq_of_cornerColumns s.1.1 t.1.1
      (quotientFiber_admissibleOneStep Q h s.1)
      (quotientFiber_admissibleOneStep Q h t.1) r (fun i => hcolS i |>.trans (hcolT i).symm)
    calc
      decoratedCornerOrder s.1.1 (quotientFiber_admissibleOneStep Q h s.1) (r + (p.1 : Square)) =
          decoratedCornerOrder s.1.1 (quotientFiber_admissibleOneStep Q h s.1) r := hperiodS
      _ = decoratedCornerOrder t.1.1 (quotientFiber_admissibleOneStep Q h t.1) r := horder
      _ = decoratedCornerOrder t.1.1 (quotientFiber_admissibleOneStep Q h t.1) (r + (p.1 : Square)) :=
          hperiodT.symm

/-- A fixed quotient-diagram fiber injects into the product of its local corner-order sets.
The local factors are the plane `dotFirst` sets at chosen quotient lifts; corner-order periodicity
ensures that these finitely many orders determine the complete lifted decoration. -/
theorem quotientDiagramFiber_card_le_localOrders (Q : FiniteTransverseQuotient)
    (h : QuotientPeriodicHeight Q) (D : Finset (TransverseQuotientSites Q)) (E : ℕ)
    (a : QuotientDiagramAssignments Q D E)
    (s : QuotientDefectPreimages Q h (D : Set _) E)
    (hs : quotientDiagramAssignment Q h D E s = a) :
    Nat.card {t : QuotientDefectPreimages Q h (D : Set _) E //
        quotientDiagramAssignment Q h D E t = a} ≤
      ∏ v : {v : TransverseQuotientSites Q // v ∈ quotientAffectedVertices Q D},
        (quotientLocalCornerOrders Q h (D : Set _) E v.1
          (decoratedMultiplicity (dots s.1.1) (interfaceArrowMultiplicity s.1.1)
            (quotientSiteRepresentative Q v.1))).ncard := by
  classical
  let Affected := {v : TransverseQuotientSites Q // v ∈ quotientAffectedVertices Q D}
  let μ : Affected → DecoratedLetter → ℕ := fun v =>
    decoratedMultiplicity (dots s.1.1) (interfaceArrowMultiplicity s.1.1)
      (quotientSiteRepresentative Q v.1)
  let orders (v : Affected) := quotientLocalCornerOrders Q h (D : Set _) E v.1 (μ v)
  let Fiber := {t : QuotientDefectPreimages Q h (D : Set _) E //
    quotientDiagramAssignment Q h D E t = a}
  let Code := (v : Affected) → {l : List (Finset DecoratedLetter) // l ∈ orders v}
  letI : Fintype Affected := Finset.Subtype.fintype (quotientAffectedVertices Q D)
  letI : ∀ v : Affected, Fintype {l : List (Finset DecoratedLetter) // l ∈ orders v} := by
    intro v
    exact ((quotientLocalCornerOrders_card_le_dotFirst Q h (D : Set _) E v.1 (μ v)).1).fintype
  letI : Fintype Code := inferInstance
  let code : Fiber → Code := fun t v => by
    refine ⟨decoratedCornerOrder t.1.1.1 (quotientFiber_admissibleOneStep Q h t.1.1)
      (quotientSiteRepresentative Q v.1), ?_⟩
    have hassign : quotientDiagramAssignment Q h D E t.1 =
        quotientDiagramAssignment Q h D E s := t.2.trans hs.symm
    have hdot := quotientDiagramAssignment_dots_eq Q h D E t.1 s hassign
    have harr := quotientDiagramAssignment_arrows_eq Q h D E t.1 s hassign
    have hmult : ∀ b : DecoratedLetter,
        decoratedMultiplicity (dots t.1.1.1) (interfaceArrowMultiplicity t.1.1.1)
            (quotientSiteRepresentative Q v.1) b = μ v b := by
      intro b
      simp [μ, hdot, harr]
    exact ⟨t.1, hmult, rfl⟩
  have hinj : Function.Injective code := by
    intro t u hcode
    have hassign : quotientDiagramAssignment Q h D E t.1 =
        quotientDiagramAssignment Q h D E u.1 := t.2.trans u.2.symm
    have hordersRep : ∀ v ∈ quotientAffectedVertices Q D,
        decoratedCornerOrder t.1.1.1 (quotientFiber_admissibleOneStep Q h t.1.1)
            (quotientSiteRepresentative Q v) =
          decoratedCornerOrder u.1.1.1 (quotientFiber_admissibleOneStep Q h u.1.1)
            (quotientSiteRepresentative Q v) := by
      intro v hv
      have heq := congrFun hcode ⟨v, hv⟩
      exact congrArg Subtype.val heq
    have horders := quotientCornerOrder_eq_of_affected_representatives Q h D E
      t.1 u.1 hordersRep
    have hdec := quotientDiagramAssignment_decorated_eq Q h D E t.1 u.1
      hassign horders
    have hraw := quotientDecoration_injective Q h t.1.1.1 u.1.1.1
      t.1.1.2.1 u.1.1.2.1
      ⟨quotientFiber_admissibleOneStep Q h t.1.1, t.1.1.2.2.2⟩
      ⟨quotientFiber_admissibleOneStep Q h u.1.1, u.1.1.2.2.2⟩ hdec
    apply Subtype.ext
    apply Subtype.ext
    apply Subtype.ext
    exact hraw
  have hfinite : Finite Fiber := Finite.of_injective code hinj
  letI : Fintype Fiber := Fintype.ofFinite _
  have hcard := Fintype.card_le_of_injective code hinj
  rw [Fintype.card_pi] at hcard
  rw [Nat.card_eq_fintype_card]
  simpa [Fiber, orders, μ, Affected, Set.fintypeCard_eq_ncard] using hcard

private theorem quotientDots_eq_representative (Q : FiniteTransverseQuotient)
    (σ : Cube → Bool) (hσ : IsQuotientPeriodicConfig Q σ) (x : Square) :
    dots σ x = dots σ (quotientSiteRepresentative Q (QuotientAddGroup.mk x)) := by
  obtain ⟨p, hp⟩ := quotientRepresentative_period Q x
  calc
    dots σ x = dots σ (quotientSiteRepresentative Q (QuotientAddGroup.mk x) + (p.1 : Square)) :=
      congrArg (dots σ) hp
    _ = dots σ (quotientSiteRepresentative Q (QuotientAddGroup.mk x)) :=
      quotientConfig_dots_period Q σ hσ p
        (quotientSiteRepresentative Q (QuotientAddGroup.mk x))

/-- The quotient analogue of the first local-count total: each defect square contributes four
directional dot incidences, even when those incidences project to the same quotient vertex
(the proof of Lemma 2.15 [`lem:quotient-one-step`]). -/
theorem quotientLocalDotCount_sum_le (Q : FiniteTransverseQuotient)
    (h : QuotientPeriodicHeight Q) (D : Finset (TransverseQuotientSites Q))
    (E : ℕ) (s : QuotientDefectPreimages Q h (D : Set _) E) :
    (∑ v ∈ quotientAffectedVertices Q D, quotientLocalDotCount s.1.1 Q v) ≤ 12 * E := by
  classical
  letI : Finite (TransverseQuotientSites Q) := transverseQuotientSites_finite Q
  letI : Fintype (TransverseQuotientSites Q) := Fintype.ofFinite _
  let V := quotientAffectedVertices Q D
  let σ := s.1.1
  let excess : TransverseQuotientSites Q → ℕ := fun x =>
    dots σ (quotientSiteRepresentative Q x) - 1
  have hadm : AdmissibleOneStep σ := quotientFiber_admissibleOneStep Q h s.1
  have houtside (x : TransverseQuotientSites Q) (hx : x ∉ D) : excess x = 0 := by
    have hnot : quotientSiteRepresentative Q x ∉ PlaneDiffSupport σ h.1 := by
      have hsupport := quotientFiberDefectSupport_lift Q h s.1
      have hfin := quotientFiberSupportFinset_eq Q h D E s
      have hnotlift : x ∉ quotientFiberDefectSupportFinset Q h s.1 := by
        rw [hfin]
        exact hx
      have hnotset : quotientSiteRepresentative Q x ∉
          quotientSupportLift Q (quotientFiberDefectSupportFinset Q h s.1 : Set _) := by
        intro hmem
        apply hnotlift
        change QuotientAddGroup.mk (quotientSiteRepresentative Q x) ∈
          quotientFiberDefectSupportFinset Q h s.1 at hmem
        rw [quotientSiteRepresentative_spec Q x] at hmem
        exact hmem
      rw [hsupport]
      exact hnotset
    have hcol : column σ (quotientSiteRepresentative Q x) =
        column (sosSpin h.1) (quotientSiteRepresentative Q x) := by
      simpa [PlaneDiffSupport] using hnot
    have hdot : dots σ (quotientSiteRepresentative Q x) = 1 := by
      have hlevels : dotLevels σ (quotientSiteRepresentative Q x) =
          dotLevels (sosSpin h.1) (quotientSiteRepresentative Q x) := by
        ext z
        simp [dotLevels, hcol]
      have hdotEq : dots σ (quotientSiteRepresentative Q x) =
          dots (sosSpin h.1) (quotientSiteRepresentative Q x) := by
        unfold dots
        exact congrArg Set.ncard hlevels
      rw [hdotEq, dots_sosSpin]
    simpa [excess, hdot]
  have hsplit (v : TransverseQuotientSites Q) (i : Fin 4) :
      dots σ (cornerSquare (quotientSiteRepresentative Q v) i) =
        1 + excess (QuotientAddGroup.mk (s := Q.periods)
          (cornerSquare (quotientSiteRepresentative Q v) i)) := by
    rw [quotientDots_eq_representative Q σ s.1.2.1
      (cornerSquare (quotientSiteRepresentative Q v) i)]
    dsimp [excess]
    obtain ⟨k, hk⟩ := dots_odd σ hadm (quotientSiteRepresentative Q
      (QuotientAddGroup.mk (s := Q.periods)
        (cornerSquare (quotientSiteRepresentative Q v) i)))
    rw [hk]
    omega
  have hinc (i : Fin 4) :
      (∑ v ∈ V, excess (QuotientAddGroup.mk (s := Q.periods)
        (cornerSquare (quotientSiteRepresentative Q v) i))) ≤ ∑ x ∈ D, excess x := by
    let W := V.filter (fun v => QuotientAddGroup.mk (s := Q.periods)
      (cornerSquare (quotientSiteRepresentative Q v) i) ∈ D)
    have hzero : ∀ v ∈ V, v ∉ W → excess (QuotientAddGroup.mk (s := Q.periods)
        (cornerSquare (quotientSiteRepresentative Q v) i)) = 0 := by
      intro v hv hvW
      have hvD : QuotientAddGroup.mk (s := Q.periods)
          (cornerSquare (quotientSiteRepresentative Q v) i) ∉ D := by
        simpa [W, hv] using hvW
      exact houtside _ hvD
    have hrestrict : (∑ v ∈ W, excess (QuotientAddGroup.mk (s := Q.periods)
        (cornerSquare (quotientSiteRepresentative Q v) i))) =
        ∑ v ∈ V, excess (QuotientAddGroup.mk (s := Q.periods)
          (cornerSquare (quotientSiteRepresentative Q v) i)) := by
      apply Finset.sum_subset (Finset.filter_subset _ _)
      intro v hv hvW
      exact hzero v hv hvW
    rw [← hrestrict]
    apply Finset.sum_le_sum_of_injOn
      (fun v : TransverseQuotientSites Q => QuotientAddGroup.mk (s := Q.periods)
        (cornerSquare (quotientSiteRepresentative Q v) i))
    · intro v hv w hw hclass
      have hcorner := quotientSquareCornerVertex_congr Q hclass i
      have hrep : QuotientAddGroup.mk (s := Q.periods)
          (quotientSiteRepresentative Q v) =
        QuotientAddGroup.mk (s := Q.periods) (quotientSiteRepresentative Q w) := by
        simpa [squareCornerVertex_cornerSquare_global] using hcorner
      calc
        v = QuotientAddGroup.mk (s := Q.periods) (quotientSiteRepresentative Q v) :=
          (quotientSiteRepresentative_spec Q v).symm
        _ = QuotientAddGroup.mk (s := Q.periods) (quotientSiteRepresentative Q w) := hrep
        _ = w := quotientSiteRepresentative_spec Q w
    · intro x hx
      obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hx
      exact (Finset.mem_filter.mp hv).2
    · intro v hv
      exact le_rfl
    · intro x hx hximage
      exact Nat.zero_le _
  have hbase :
      (∑ v ∈ V, quotientLocalDotCount σ Q v) =
        4 * V.card + ∑ i : Fin 4, ∑ v ∈ V, excess
          (QuotientAddGroup.mk (s := Q.periods)
            (cornerSquare (quotientSiteRepresentative Q v) i)) := by
    have hterms (v : TransverseQuotientSites Q) :
        quotientLocalDotCount σ Q v = ∑ i : Fin 4,
          (1 + excess (QuotientAddGroup.mk (s := Q.periods)
            (cornerSquare (quotientSiteRepresentative Q v) i))) := by
      unfold quotientLocalDotCount localDotCount
      apply Finset.sum_congr rfl
      intro i hi
      exact hsplit v i
    rw [Finset.sum_congr rfl (fun v hv => hterms v)]
    rw [Finset.sum_comm]
    simp [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, smul_eq_mul, Nat.mul_comm]
  have hdotTotal : (∑ x ∈ D, excess x) ≤ E := by
    have hset : quotientFiberDefectSupport Q h s.1 = (D : Set _) := s.2.1
    have hsum : (∑ v : TransverseQuotientSites Q,
        if v ∈ quotientFiberDefectSupport Q h s.1 then
          dots σ (quotientSiteRepresentative Q v) - 1 else 0) =
        ∑ x ∈ D, excess x := by
      rw [hset]
      simp [excess, Finset.sum_ite_mem]
    have henergy :
        (∑ v : TransverseQuotientSites Q,
          if v ∈ quotientFiberDefectSupport Q h s.1 then
            dots σ (quotientSiteRepresentative Q v) - 1 else 0) +
          2 * (∑ e : QuotientEdgeOrbit Q,
            if quotientEdgeTouchesSupport (quotientFiberDefectSupport Q h s.1) e then
              arrMin σ (quotientEdgeLift Q e) else 0) = E := by
      simpa [quotientFiberExcess, quotientPreimageExcessOn] using s.2.2
    calc
      (∑ x ∈ D, excess x) =
          ∑ v : TransverseQuotientSites Q,
            if v ∈ quotientFiberDefectSupport Q h s.1 then
              dots σ (quotientSiteRepresentative Q v) - 1 else 0 := hsum.symm
      _ ≤ (∑ v : TransverseQuotientSites Q,
            if v ∈ quotientFiberDefectSupport Q h s.1 then
              dots σ (quotientSiteRepresentative Q v) - 1 else 0) +
          2 * (∑ e : QuotientEdgeOrbit Q,
            if quotientEdgeTouchesSupport (quotientFiberDefectSupport Q h s.1) e then
              arrMin σ (quotientEdgeLift Q e) else 0) := Nat.le_add_right _ _
      _ = E := henergy
  have hsumex : (∑ i : Fin 4, ∑ v ∈ V, excess
      (QuotientAddGroup.mk (s := Q.periods)
        (cornerSquare (quotientSiteRepresentative Q v) i))) ≤
      4 * (∑ x ∈ D, excess x) := by
    calc
      _ ≤ ∑ _i : Fin 4, ∑ x ∈ D, excess x := Finset.sum_le_sum (fun i _ => hinc i)
      _ = 4 * (∑ x ∈ D, excess x) := by simp [Nat.mul_comm]
  have hcard := quotientAffectedVertices_card_le Q D
  have hmin : 2 * D.card ≤ E := by
    have htwo := quotientFiberExcess_ge_two_card Q h s.1
    have hfin := quotientFiberSupportFinset_eq Q h D E s
    rw [hfin, s.2.2] at htwo
    exact htwo
  rw [hbase]
  calc
    4 * V.card + (∑ i : Fin 4, ∑ v ∈ V, excess
        (QuotientAddGroup.mk (s := Q.periods)
          (cornerSquare (quotientSiteRepresentative Q v) i))) ≤
        4 * V.card + 4 * (∑ x ∈ D, excess x) := Nat.add_le_add_left hsumex _
    _ ≤ 16 * D.card + 4 * (∑ x ∈ D, excess x) := by
      apply Nat.add_le_add_right
      calc
        4 * V.card ≤ 4 * (4 * D.card) := Nat.mul_le_mul_left 4 hcard
        _ = 16 * D.card := by omega
    _ ≤ 16 * D.card + 4 * E := by
      exact Nat.add_le_add_left (Nat.mul_le_mul_left 4 hdotTotal) _
    _ ≤ 8 * E + 4 * E := by
      apply Nat.add_le_add_right
      calc
        16 * D.card = 8 * (2 * D.card) := by omega
        _ ≤ 8 * E := Nat.mul_le_mul_left 8 hmin
    _ = 12 * E := by omega

/-- The direction axis of a corner edge, retaining the positive orientation of its quotient
edge orbit (the proof of Lemma 2.15 [`lem:quotient-one-step`]). -/
def quotientCornerEdgeAxis (i : Fin 4) : Fin 2 :=
  if i.val = 0 ∨ i.val = 3 then 0 else 1

/-- The two local corner incidences adjacent to an unoriented square edge. This side bit is kept
even when a short period identifies the two corners (the proof of Lemma 2.15 [`lem:quotient-one-step`]). -/
def quotientCornerEdgeSide (i : Fin 4) : Bool := decide (2 ≤ i.val)

/-- The positive direction-labelled edge orbit underlying one corner edge. -/
noncomputable def quotientCornerEdgeOrbit (Q : FiniteTransverseQuotient)
    (v : TransverseQuotientSites Q) (i : Fin 4) : QuotientEdgeOrbit Q :=
  (QuotientAddGroup.mk (s := Q.periods)
    (cornerEdge (quotientSiteRepresentative Q v) i).2, quotientCornerEdgeAxis i)

/-- The finite direction-labelled edge orbits used by local corner counts, augmented by every
edge orbit incident to the defect set. The extra support-edge orbits are needed for the exact
excess and energy comparison (the proof of Lemma 2.15 [`lem:quotient-one-step`]). -/
noncomputable def quotientAffectedEdgeOrbits (Q : FiniteTransverseQuotient)
    (D : Finset (TransverseQuotientSites Q)) : Finset (QuotientEdgeOrbit Q) := by
  classical
  let V := quotientAffectedVertices Q D
  let C := (V.product (Finset.univ : Finset (Fin 4))).image fun p =>
    quotientCornerEdgeOrbit Q p.1 p.2
  exact C ∪ quotientIncidentEdgeOrbits Q D

/-- The reference arrow count on the quotient edge neighborhood of a defect support; this is
`Arr_h(D†)` with directional edge orbits retained (the proof of Lemma 2.15 [`lem:quotient-one-step`]). -/
noncomputable def quotientReferenceArrowCount (Q : FiniteTransverseQuotient)
    (h : QuotientPeriodicHeight Q) (D : Finset (TransverseQuotientSites Q)) : ℕ := by
  classical
  letI : Finite (TransverseQuotientSites Q) := transverseQuotientSites_finite Q
  letI : Fintype (TransverseQuotientSites Q) := Fintype.ofFinite _
  exact ∑ e ∈ quotientAffectedEdgeOrbits Q D,
    Int.natAbs (h.1 (quotientEdgeLift Q e).2 - h.1 (quotientEdgeLift Q e).1)

noncomputable def quotientActualArrowPairSum (Q : FiniteTransverseQuotient)
    (D : Finset (TransverseQuotientSites Q)) (σ : Cube → Bool) : ℕ := by
  classical
  letI : Finite (TransverseQuotientSites Q) := transverseQuotientSites_finite Q
  letI : Fintype (TransverseQuotientSites Q) := Fintype.ofFinite _
  exact ∑ e ∈ quotientAffectedEdgeOrbits Q D,
    (arrows σ (quotientEdgeLift Q e).1 (quotientEdgeLift Q e).2 +
      arrows σ (quotientEdgeLift Q e).2 (quotientEdgeLift Q e).1)

noncomputable def quotientAffectedArrMinSum (Q : FiniteTransverseQuotient)
    (D : Finset (TransverseQuotientSites Q)) (σ : Cube → Bool) : ℕ := by
  classical
  letI : Finite (TransverseQuotientSites Q) := transverseQuotientSites_finite Q
  letI : Fintype (TransverseQuotientSites Q) := Fintype.ofFinite _
  exact ∑ e ∈ quotientAffectedEdgeOrbits Q D,
    arrMin σ (quotientEdgeLift Q e)

private theorem quotientCornerEdge_is_positive (v : Square) (i : Fin 4) :
    cornerEdge v i =
      ((cornerEdge v i).2 + quotientDirectionVector (quotientCornerEdgeAxis i),
        (cornerEdge v i).2) := by
  fin_cases i <;> simp [cornerEdge, quotientCornerEdgeAxis, quotientDirectionVector,
    Prod.ext_iff] <;> omega

private theorem quotientCornerVertex_from_edge (Q : FiniteTransverseQuotient)
    (v : TransverseQuotientSites Q) (i : Fin 4) :
    v = (quotientCornerEdgeOrbit Q v i).1 +
      QuotientAddGroup.mk (s := Q.periods)
        (if i.val = 0 then (1, 0) else if i.val = 1 then (0, 1) else (1, 1)) := by
  have hcoord : quotientSiteRepresentative Q v =
      (cornerEdge (quotientSiteRepresentative Q v) i).2 +
        (if i.val = 0 then (1, 0) else if i.val = 1 then (0, 1) else (1, 1)) := by
    fin_cases i <;> simp [cornerEdge, Prod.ext_iff] <;> omega
  calc
    v = QuotientAddGroup.mk (quotientSiteRepresentative Q v) :=
      (quotientSiteRepresentative_spec Q v).symm
    _ = QuotientAddGroup.mk (cornerEdge (quotientSiteRepresentative Q v) i).2 +
        QuotientAddGroup.mk
          (if i.val = 0 then (1, 0) else if i.val = 1 then (0, 1) else (1, 1)) := by
      rw [← QuotientAddGroup.mk_add, ← hcoord]

private theorem quotientCornerEdgeIndex_eq {i j : Fin 4}
    (haxis : quotientCornerEdgeAxis i = quotientCornerEdgeAxis j)
    (hside : quotientCornerEdgeSide i = quotientCornerEdgeSide j) : i = j := by
  fin_cases i <;> fin_cases j <;>
    simp [quotientCornerEdgeAxis, quotientCornerEdgeSide] at haxis hside ⊢

private theorem quotientCornerIncidence_injective (Q : FiniteTransverseQuotient) :
    Function.Injective (fun p : (TransverseQuotientSites Q × Fin 4) × Bool =>
      ((quotientCornerEdgeOrbit Q p.1.1 p.1.2, quotientCornerEdgeSide p.1.2), p.2)) := by
  rintro ⟨⟨v, i⟩, b⟩ ⟨⟨w, j⟩, c⟩ heq
  have hedge : quotientCornerEdgeOrbit Q v i = quotientCornerEdgeOrbit Q w j :=
    congrArg (fun z => z.1.1) heq
  have hside : quotientCornerEdgeSide i = quotientCornerEdgeSide j :=
    congrArg (fun z => z.1.2) heq
  have hbool : b = c := congrArg Prod.snd heq
  have haxis : quotientCornerEdgeAxis i = quotientCornerEdgeAxis j :=
    congrArg Prod.snd hedge
  have hij := quotientCornerEdgeIndex_eq haxis hside
  have htail : (quotientCornerEdgeOrbit Q v i).1 =
      (quotientCornerEdgeOrbit Q w j).1 := congrArg Prod.fst hedge
  subst j
  have hvw : v = w := by
    calc
      v = (quotientCornerEdgeOrbit Q v i).1 +
          QuotientAddGroup.mk (if i.val = 0 then (1, 0) else
            if i.val = 1 then (0, 1) else (1, 1)) :=
        quotientCornerVertex_from_edge Q v i
      _ = (quotientCornerEdgeOrbit Q w i).1 +
          QuotientAddGroup.mk (if i.val = 0 then (1, 0) else
            if i.val = 1 then (0, 1) else (1, 1)) := by rw [htail]
      _ = w := (quotientCornerVertex_from_edge Q w i).symm
  cases hvw
  cases hbool
  rfl

private theorem quotientCornerDirectedArrow_eq (Q : FiniteTransverseQuotient)
    (σ : Cube → Bool) (hσ : IsQuotientPeriodicConfig Q σ)
    (v : TransverseQuotientSites Q) (i : Fin 4) (b : Bool) :
    arrows σ (cornerDirectedEdge (quotientSiteRepresentative Q v) i b).1
        (cornerDirectedEdge (quotientSiteRepresentative Q v) i b).2 =
      if b then arrows σ (quotientEdgeLift Q (quotientCornerEdgeOrbit Q v i)).1
          (quotientEdgeLift Q (quotientCornerEdgeOrbit Q v i)).2
      else arrows σ (quotientEdgeLift Q (quotientCornerEdgeOrbit Q v i)).2
          (quotientEdgeLift Q (quotientCornerEdgeOrbit Q v i)).1 := by
  let e := quotientCornerEdgeOrbit Q v i
  let x := (cornerEdge (quotientSiteRepresentative Q v) i).2
  obtain ⟨p, hp⟩ := quotientRepresentative_period Q x
  have htail : (cornerEdge (quotientSiteRepresentative Q v) i).2 =
      (quotientEdgeLift Q e).1 + (p.1 : Square) := by
    simpa [x, e, quotientCornerEdgeOrbit, quotientEdgeLift] using hp
  have hhead : (cornerEdge (quotientSiteRepresentative Q v) i).1 =
      (quotientEdgeLift Q e).2 + (p.1 : Square) := by
    rw [quotientCornerEdge_is_positive]
    change (cornerEdge (quotientSiteRepresentative Q v) i).2 +
        quotientDirectionVector (quotientCornerEdgeAxis i) =
      (quotientSiteRepresentative Q e.1 + quotientDirectionVector e.2) + (p.1 : Square)
    rw [htail]
    simp [e, quotientCornerEdgeOrbit, quotientEdgeLift, add_assoc, add_comm, add_left_comm]
  have hfwd := quotientConfig_arrows_period Q σ hσ p
    (quotientEdgeLift Q e).1 (quotientEdgeLift Q e).2
  have hrev := quotientConfig_arrows_period Q σ hσ p
    (quotientEdgeLift Q e).2 (quotientEdgeLift Q e).1
  cases b
  · change arrows σ (cornerEdge (quotientSiteRepresentative Q v) i).1
      (cornerEdge (quotientSiteRepresentative Q v) i).2 =
        arrows σ (quotientEdgeLift Q e).2 (quotientEdgeLift Q e).1
    rw [hhead, htail]
    exact hrev
  · change arrows σ (cornerEdge (quotientSiteRepresentative Q v) i).2
      (cornerEdge (quotientSiteRepresentative Q v) i).1 =
        arrows σ (quotientEdgeLift Q e).1 (quotientEdgeLift Q e).2
    rw [htail, hhead]
    exact hfwd

/-- Local quotient arrow multiplicities are seen at most twice on the finite edge-orbit
neighborhood, with two endpoint incidences retained for loops (the proof of Lemma 2.15 [`lem:quotient-one-step`]). -/
theorem quotientLocalArrowCount_sum_le_twice (Q : FiniteTransverseQuotient)
    (h : QuotientPeriodicHeight Q) (D : Finset (TransverseQuotientSites Q))
    (E : ℕ) (s : QuotientDefectPreimages Q h (D : Set _) E) :
    (∑ v ∈ quotientAffectedVertices Q D, quotientLocalArrowCount s.1.1 Q v) ≤
      2 * quotientActualArrowPairSum Q D s.1.1 := by
  classical
  letI : Finite (TransverseQuotientSites Q) := transverseQuotientSites_finite Q
  letI : Fintype (TransverseQuotientSites Q) := Fintype.ofFinite _
  let V := quotientAffectedVertices Q D
  let I := quotientAffectedEdgeOrbits Q D
  let occurrences := (V.product (Finset.univ : Finset (Fin 4))).product
    (Finset.univ : Finset Bool)
  let target := ((I.product (Finset.univ : Finset Bool)).product
    (Finset.univ : Finset Bool))
  let code : (TransverseQuotientSites Q × Fin 4) × Bool →
      (QuotientEdgeOrbit Q × Bool) × Bool := fun p =>
    ((quotientCornerEdgeOrbit Q p.1.1 p.1.2, quotientCornerEdgeSide p.1.2), p.2)
  have hsum : (∑ p ∈ occurrences,
      arrows s.1.1 (cornerDirectedEdge
        (quotientSiteRepresentative Q p.1.1) p.1.2 p.2).1
        (cornerDirectedEdge (quotientSiteRepresentative Q p.1.1) p.1.2 p.2).2) ≤
      ∑ p ∈ target,
        if p.2 then arrows s.1.1 (quotientEdgeLift Q p.1.1).1
            (quotientEdgeLift Q p.1.1).2
        else arrows s.1.1 (quotientEdgeLift Q p.1.1).2
            (quotientEdgeLift Q p.1.1).1 := by
    apply Finset.sum_le_sum_of_injOn code
    · exact (quotientCornerIncidence_injective Q).injOn
    · intro q hq
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hq
      rcases p with ⟨⟨v, i⟩, b⟩
      have hv : v ∈ V :=
        (Finset.mem_product.mp (Finset.mem_product.mp hp).1).1
      apply Finset.mem_product.mpr
      constructor
      · apply Finset.mem_product.mpr
        constructor
        · apply Finset.mem_union.mpr
          left
          apply Finset.mem_image.mpr
          exact ⟨(v, i), Finset.mem_product.mpr ⟨hv, Finset.mem_univ _⟩, rfl⟩
        · exact Finset.mem_univ _
      · exact Finset.mem_univ _
    · intro p hp
      rcases p with ⟨⟨v, i⟩, b⟩
      exact (quotientCornerDirectedArrow_eq Q s.1.1 s.1.2.1 v i b).le
    · intro q hq hqimage
      exact Nat.zero_le _
  have hsum' : (∑ p ∈ occurrences,
      arrows s.1.1 (cornerDirectedEdge
        (quotientSiteRepresentative Q p.1.1) p.1.2 p.2).1
        (cornerDirectedEdge (quotientSiteRepresentative Q p.1.1) p.1.2 p.2).2) =
      ∑ v ∈ V, quotientLocalArrowCount s.1.1 Q v := by
    simp [occurrences, quotientLocalArrowCount, localArrowCount,
      Finset.sum_product, cornerDirectedEdge, Finset.sum_add_distrib, Nat.add_comm]
  have htarget : (∑ p ∈ target,
      if p.2 then arrows s.1.1 (quotientEdgeLift Q p.1.1).1
          (quotientEdgeLift Q p.1.1).2
      else arrows s.1.1 (quotientEdgeLift Q p.1.1).2
          (quotientEdgeLift Q p.1.1).1) =
      2 * quotientActualArrowPairSum Q D s.1.1 := by
    simp [target, I, quotientActualArrowPairSum, Finset.sum_product,
      Finset.sum_add_distrib, two_mul] <;> omega
  rw [← hsum']
  calc
    _ ≤ ∑ p ∈ target, if p.2 then
        arrows s.1.1 (quotientEdgeLift Q p.1.1).1 (quotientEdgeLift Q p.1.1).2
      else arrows s.1.1 (quotientEdgeLift Q p.1.1).2
        (quotientEdgeLift Q p.1.1).1 := hsum
    _ = 2 * quotientActualArrowPairSum Q D s.1.1 := htarget

private theorem quotientEdgeLift_sqAdj (Q : FiniteTransverseQuotient)
    (e : QuotientEdgeOrbit Q) :
    SqAdj (quotientEdgeLift Q e).1 (quotientEdgeLift Q e).2 := by
  rcases e with ⟨v, j⟩
  fin_cases j <;>
    norm_num [SqAdj, quotientEdgeLift, quotientDirectionVector, Int.natAbs] <;> decide

private theorem quotientArrMin_zero_of_not_incident
    (Q : FiniteTransverseQuotient) (h : QuotientPeriodicHeight Q)
    (D : Finset (TransverseQuotientSites Q)) (E : ℕ)
    (s : QuotientDefectPreimages Q h (D : Set _) E)
    (e : QuotientEdgeOrbit Q) (he : e ∉ quotientIncidentEdgeOrbits Q D) :
    arrMin s.1.1 (quotientEdgeLift Q e) = 0 := by
  have hnotTouch : ¬ quotientEdgeTouchesSupport (D : Set _) e := by
    intro htouch
    have hmem : e ∈ quotientIncidentEdgeOrbits Q D := by
      simp [quotientIncidentEdgeOrbits, htouch]
    exact he hmem
  have hend := quotientEdgeLift_endpoints Q e
  have hxClass : QuotientAddGroup.mk (s := Q.periods) (quotientEdgeLift Q e).1 ∉
      (D : Set (TransverseQuotientSites Q)) := by
    intro hx
    have htail : QuotientAddGroup.mk (s := Q.periods) (quotientEdgeLift Q e).1 = e.1 := by
      simpa [quotientEdgeTail] using hend.1
    have hx' : e.1 ∈ (D : Set (TransverseQuotientSites Q)) := htail ▸ hx
    exact hnotTouch (Or.inl hx')
  have hyClass : QuotientAddGroup.mk (s := Q.periods) (quotientEdgeLift Q e).2 ∉
      (D : Set (TransverseQuotientSites Q)) := by
    intro hy
    have hhead : QuotientAddGroup.mk (s := Q.periods) (quotientEdgeLift Q e).2 =
        quotientEdgeHead e := hend.2
    have hy' : quotientEdgeHead e ∈ (D : Set (TransverseQuotientSites Q)) := hhead ▸ hy
    exact hnotTouch (Or.inr hy')
  have hpre : IsAdmissiblePreimage s.1.1 h.1 :=
    ⟨quotientFiber_admissibleOneStep Q h s.1, s.1.2.2.2⟩
  have hxPlane : (quotientEdgeLift Q e).1 ∉ PlaneDiffSupport s.1.1 h.1 :=
    quotientNoPlaneDiff_of_class_not_mem Q h D E s _ hxClass
  have hyPlane : (quotientEdgeLift Q e).2 ∉ PlaneDiffSupport s.1.1 h.1 :=
    quotientNoPlaneDiff_of_class_not_mem Q h D E s _ hyClass
  have hdefect : defectSupport s.1.1 = PlaneDiffSupport s.1.1 h.1 :=
    defectSupport_eq_planeDiffSupport s.1.1 h.1 hpre
  have hxDefect : (quotientEdgeLift Q e).1 ∉ defectSupport s.1.1 := by
    rw [hdefect]
    exact hxPlane
  have hyDefect : (quotientEdgeLift Q e).2 ∉ defectSupport s.1.1 := by
    rw [hdefect]
    exact hyPlane
  exact arrMin_eq_zero_of_not_defect s.1.1 h.1 hpre _ _
    (quotientEdgeLift_sqAdj Q e) hxDefect hyDefect

/-- The actual arrow count on the affected quotient edge neighborhood is bounded by its SOS
reference count plus the excess on the supported edge orbits
(the proof of Lemma 2.15 [`lem:quotient-one-step`]). -/
theorem quotientActualArrowPairSum_le_reference_add_excess
    (Q : FiniteTransverseQuotient) (h : QuotientPeriodicHeight Q)
    (D : Finset (TransverseQuotientSites Q)) (E : ℕ)
    (s : QuotientDefectPreimages Q h (D : Set _) E) :
    quotientActualArrowPairSum Q D s.1.1 ≤ quotientReferenceArrowCount Q h D + E := by
  classical
  letI : Finite (TransverseQuotientSites Q) := transverseQuotientSites_finite Q
  letI : Fintype (TransverseQuotientSites Q) := Fintype.ofFinite _
  let I := quotientAffectedEdgeOrbits Q D
  let J := quotientIncidentEdgeOrbits Q D
  let minSum := ∑ e ∈ I, arrMin s.1.1 (quotientEdgeLift Q e)
  let incidentMinSum := ∑ e ∈ J, arrMin s.1.1 (quotientEdgeLift Q e)
  have hpre : IsAdmissiblePreimage s.1.1 h.1 :=
    ⟨quotientFiber_admissibleOneStep Q h s.1, s.1.2.2.2⟩
  have hbalance (e : QuotientEdgeOrbit Q) :
      arrows s.1.1 (quotientEdgeLift Q e).1 (quotientEdgeLift Q e).2 +
        arrows s.1.1 (quotientEdgeLift Q e).2 (quotientEdgeLift Q e).1 =
      Int.natAbs (h.1 (quotientEdgeLift Q e).2 - h.1 (quotientEdgeLift Q e).1) +
        2 * arrMin s.1.1 (quotientEdgeLift Q e) := by
    have hb := arrows_add_arrows s.1.1 h.1 hpre
      (quotientEdgeLift Q e).1 (quotientEdgeLift Q e).2 (quotientEdgeLift_sqAdj Q e)
    apply Int.ofNat_inj.mp
    simpa only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat,
      Int.natCast_natAbs] using hb
  have hsumBalance :
      quotientActualArrowPairSum Q D s.1.1 =
        quotientReferenceArrowCount Q h D + 2 * minSum := by
    unfold quotientActualArrowPairSum quotientReferenceArrowCount
    dsimp [I, minSum]
    calc
      _ = ∑ e ∈ quotientAffectedEdgeOrbits Q D,
          (Int.natAbs (h.1 (quotientEdgeLift Q e).2 - h.1 (quotientEdgeLift Q e).1) +
            2 * arrMin s.1.1 (quotientEdgeLift Q e)) := by
        apply Finset.sum_congr rfl
        intro e he
        exact hbalance e
      _ = _ := by simp [Finset.sum_add_distrib, Finset.mul_sum]
  have hJsubset : J ⊆ I := by
    intro e he
    change e ∈ quotientAffectedEdgeOrbits Q D
    simp only [quotientAffectedEdgeOrbits, Finset.mem_union]
    exact Or.inr he
  have hminZero : ∀ e ∈ I, e ∉ J → arrMin s.1.1 (quotientEdgeLift Q e) = 0 := by
    intro e heI heJ
    exact quotientArrMin_zero_of_not_incident Q h D E s e heJ
  have hminSum_eq : incidentMinSum = minSum := by
    dsimp [incidentMinSum, minSum]
    exact Finset.sum_subset hJsubset hminZero
  have hEdgeSum :
      (∑ e : QuotientEdgeOrbit Q,
        if quotientEdgeTouchesSupport (D : Set _) e then
          arrMin s.1.1 (quotientEdgeLift Q e) else 0) = incidentMinSum := by
    simp [incidentMinSum, J, quotientIncidentEdgeOrbits, Finset.sum_filter]
  let dotSum : ℕ := ∑ v ∈ D,
    (dots s.1.1 (quotientSiteRepresentative Q v) - 1)
  have henergy :
      dotSum + 2 * incidentMinSum = E := by
    simpa [dotSum, quotientFiberExcess, quotientPreimageExcessOn, s.2.1,
      hEdgeSum, incidentMinSum] using s.2.2
  have hminBound : 2 * minSum ≤ E := by
    rw [← hminSum_eq]
    calc
      2 * incidentMinSum ≤
          dotSum + 2 * incidentMinSum := Nat.le_add_left _ _
      _ = E := henergy
  rw [hsumBalance]
  exact Nat.add_le_add_left hminBound _

/-- The quotient version of the source arrow incidence estimate
(the proof of Lemma 2.15 [`lem:quotient-one-step`]). -/
theorem quotientLocalArrowCount_sum_le_sourceBound
    (Q : FiniteTransverseQuotient) (h : QuotientPeriodicHeight Q)
    (D : Finset (TransverseQuotientSites Q)) (E : ℕ)
    (s : QuotientDefectPreimages Q h (D : Set _) E) :
    (∑ v ∈ quotientAffectedVertices Q D, quotientLocalArrowCount s.1.1 Q v) ≤
      2 * quotientReferenceArrowCount Q h D + 2 * E := by
  calc
    _ ≤ 2 * quotientActualArrowPairSum Q D s.1.1 :=
      quotientLocalArrowCount_sum_le_twice Q h D E s
    _ ≤ 2 * (quotientReferenceArrowCount Q h D + E) :=
      Nat.mul_le_mul_left 2 (quotientActualArrowPairSum_le_reference_add_excess Q h D E s)
    _ = 2 * quotientReferenceArrowCount Q h D + 2 * E := by omega

private theorem quotientDiagramFiber_finite_of_witness
    (Q : FiniteTransverseQuotient) (h : QuotientPeriodicHeight Q)
    (D : Finset (TransverseQuotientSites Q)) (E : ℕ)
    (a : QuotientDiagramAssignments Q D E)
    (s : QuotientDefectPreimages Q h (D : Set _) E)
    (hs : quotientDiagramAssignment Q h D E s = a) :
    Finite {t : QuotientDefectPreimages Q h (D : Set _) E //
      quotientDiagramAssignment Q h D E t = a} := by
  classical
  let Affected := {v : TransverseQuotientSites Q // v ∈ quotientAffectedVertices Q D}
  let μ : Affected → DecoratedLetter → ℕ := fun v =>
    decoratedMultiplicity (dots s.1.1) (interfaceArrowMultiplicity s.1.1)
      (quotientSiteRepresentative Q v.1)
  let orders (v : Affected) := quotientLocalCornerOrders Q h (D : Set _) E v.1 (μ v)
  let Fiber := {t : QuotientDefectPreimages Q h (D : Set _) E //
    quotientDiagramAssignment Q h D E t = a}
  let Code := (v : Affected) → {l : List (Finset DecoratedLetter) // l ∈ orders v}
  letI : Fintype Affected := Finset.Subtype.fintype (quotientAffectedVertices Q D)
  letI : ∀ v : Affected, Fintype {l : List (Finset DecoratedLetter) // l ∈ orders v} := by
    intro v
    exact ((quotientLocalCornerOrders_card_le_dotFirst Q h (D : Set _) E v.1 (μ v)).1).fintype
  letI : Fintype Code := inferInstance
  let code : Fiber → Code := fun t v => by
    refine ⟨decoratedCornerOrder t.1.1.1 (quotientFiber_admissibleOneStep Q h t.1.1)
      (quotientSiteRepresentative Q v.1), ?_⟩
    have hassign : quotientDiagramAssignment Q h D E t.1 =
        quotientDiagramAssignment Q h D E s := t.2.trans hs.symm
    have hdot := quotientDiagramAssignment_dots_eq Q h D E t.1 s hassign
    have harr := quotientDiagramAssignment_arrows_eq Q h D E t.1 s hassign
    have hmult : ∀ b : DecoratedLetter,
        decoratedMultiplicity (dots t.1.1.1) (interfaceArrowMultiplicity t.1.1.1)
            (quotientSiteRepresentative Q v.1) b = μ v b := by
      intro b
      simp [μ, hdot, harr]
    exact ⟨t.1, hmult, rfl⟩
  have hinj : Function.Injective code := by
    intro t u hcode
    have hassign : quotientDiagramAssignment Q h D E t.1 =
        quotientDiagramAssignment Q h D E u.1 := t.2.trans u.2.symm
    have hordersRep : ∀ v ∈ quotientAffectedVertices Q D,
        decoratedCornerOrder t.1.1.1 (quotientFiber_admissibleOneStep Q h t.1.1)
            (quotientSiteRepresentative Q v) =
          decoratedCornerOrder u.1.1.1 (quotientFiber_admissibleOneStep Q h u.1.1)
            (quotientSiteRepresentative Q v) := by
      intro v hv
      have heq := congrFun hcode ⟨v, hv⟩
      exact congrArg Subtype.val heq
    have horders := quotientCornerOrder_eq_of_affected_representatives Q h D E
      t.1 u.1 hordersRep
    have hdec := quotientDiagramAssignment_decorated_eq Q h D E t.1 u.1
      hassign horders
    have hraw := quotientDecoration_injective Q h t.1.1.1 u.1.1.1
      t.1.1.2.1 u.1.1.2.1
      ⟨quotientFiber_admissibleOneStep Q h t.1.1, t.1.1.2.2.2⟩
      ⟨quotientFiber_admissibleOneStep Q h u.1.1, u.1.1.2.2.2⟩ hdec
    apply Subtype.ext
    apply Subtype.ext
    apply Subtype.ext
    exact hraw
  exact Finite.of_injective code hinj

/-- A fixed-support, fixed-excess quotient fiber is finite. -/
theorem quotientDefectPreimages_finite (Q : FiniteTransverseQuotient)
    (h : QuotientPeriodicHeight Q) (D : Finset (TransverseQuotientSites Q)) (E : ℕ) :
    Finite (QuotientDefectPreimages Q h (D : Set _) E) := by
  classical
  letI : Finite (TransverseQuotientSites Q) := transverseQuotientSites_finite Q
  letI : Fintype (TransverseQuotientSites Q) := Fintype.ofFinite _
  letI : Fintype {e : QuotientEdgeOrbit Q // e ∈ quotientIncidentEdgeOrbits Q D} :=
    Finset.Subtype.fintype (quotientIncidentEdgeOrbits Q D)
  letI : Fintype (QuotientDiagramSlot Q D) := inferInstance
  letI : Fintype (QuotientDiagramAssignments Q D E) := inferInstance
  let P := QuotientDefectPreimages Q h (D : Set _) E
  let assignment : P → QuotientDiagramAssignments Q D E :=
    quotientDiagramAssignment Q h D E
  let Fiber (a : QuotientDiagramAssignments Q D E) := {s : P // assignment s = a}
  letI : ∀ a : QuotientDiagramAssignments Q D E, Finite (Fiber a) := by
    intro a
    by_cases hex : ∃ s : P, assignment s = a
    · obtain ⟨s, hs⟩ := hex
      exact quotientDiagramFiber_finite_of_witness Q h D E a s hs
    · letI : IsEmpty (Fiber a) := ⟨fun s => hex ⟨s.1, s.2⟩⟩
      exact Finite.of_injective (fun s : Fiber a => (isEmptyElim s : PUnit)) (by
        intro s t _
        exact isEmptyElim s)
  letI : Finite (Σ a : QuotientDiagramAssignments Q D E, Fiber a) := inferInstance
  apply Finite.of_injective
    (fun s : P => (⟨assignment s, ⟨s, rfl⟩⟩ :
      Σ a : QuotientDiagramAssignments Q D E, Fiber a))
  intro s t heq
  exact congrArg (fun z : Σ a : QuotientDiagramAssignments Q D E, Fiber a => z.2.1) heq

/-- The quotient analogue of the correct-count enumeration, with the source multiplicity and
decoration constants (the proof of Lemma 2.15 [`lem:quotient-one-step`]). -/
theorem quotientPreimageCount_le (Q : FiniteTransverseQuotient)
    (h : QuotientPeriodicHeight Q) (D : Finset (TransverseQuotientSites Q))
    (E : ℕ) (hE : 2 * D.card ≤ E) :
    Nat.card (QuotientDefectPreimages Q h (D : Set _) E) ≤
      2 ^ (53 * E) * Nat.choose
        (2 * quotientReferenceArrowCount Q h D + 16 * E) (16 * E) := by
  classical
  letI : Finite (TransverseQuotientSites Q) := transverseQuotientSites_finite Q
  letI : Fintype (TransverseQuotientSites Q) := Fintype.ofFinite _
  letI : Fintype {e : QuotientEdgeOrbit Q // e ∈ quotientIncidentEdgeOrbits Q D} :=
    Finset.Subtype.fintype (quotientIncidentEdgeOrbits Q D)
  letI : Fintype (QuotientDiagramSlot Q D) := inferInstance
  letI : Fintype (QuotientDiagramAssignments Q D E) := inferInstance
  let P := QuotientDefectPreimages Q h (D : Set _) E
  let assignment : P → QuotientDiagramAssignments Q D E :=
    quotientDiagramAssignment Q h D E
  let Fiber (a : QuotientDiagramAssignments Q D E) := {s : P // assignment s = a}
  letI : ∀ a : QuotientDiagramAssignments Q D E, Finite (Fiber a) := by
    intro a
    by_cases hex : ∃ s : P, assignment s = a
    · obtain ⟨s, hs⟩ := hex
      exact quotientDiagramFiber_finite_of_witness Q h D E a s hs
    · letI : IsEmpty (Fiber a) := ⟨fun s => hex ⟨s.1, s.2⟩⟩
      exact Finite.of_injective (fun s : Fiber a => (isEmptyElim s : PUnit)) (by
        intro s t _
        exact isEmptyElim s)
  letI : ∀ a : QuotientDiagramAssignments Q D E, Fintype (Fiber a) := by
    intro a
    exact Fintype.ofFinite _
  letI : Finite P := by
    let encode (s : P) : Σ a : QuotientDiagramAssignments Q D E, Fiber a :=
      ⟨assignment s, ⟨s, rfl⟩⟩
    apply Finite.of_injective encode
    intro s t heq
    exact congrArg (fun z : Σ a : QuotientDiagramAssignments Q D E, Fiber a => z.2.1) heq
  letI : Fintype P := Fintype.ofFinite _
  let V := quotientAffectedVertices Q D
  let A := 2 * quotientReferenceArrowCount Q h D
  let B := 2 ^ (50 * E) * Nat.choose (A + 16 * E) (16 * E)
  have hfiber (a : QuotientDiagramAssignments Q D E) : Fintype.card (Fiber a) ≤ B := by
    by_cases hex : ∃ s : P, assignment s = a
    · obtain ⟨s, hs⟩ := hex
      have hp := quotientDiagramFiber_card_le_localOrders Q h D E a s hs
      rw [← Nat.card_eq_fintype_card]
      let μ (v : TransverseQuotientSites Q) : DecoratedLetter → ℕ :=
        decoratedMultiplicity (dots s.1.1) (interfaceArrowMultiplicity s.1.1)
          (quotientSiteRepresentative Q v)
      have hlocal (v : TransverseQuotientSites Q) :
          (quotientLocalCornerOrders Q h (D : Set _) E v (μ v)).ncard ≤
            8 ^ quotientLocalDotCount s.1.1 Q v * Nat.choose
              (quotientLocalArrowCount s.1.1 Q v + quotientLocalDotCount s.1.1 Q v)
              (quotientLocalDotCount s.1.1 Q v) := by
        calc
          _ ≤ 8 ^ cornerMultiplicityDots (μ v) * Nat.choose
              (cornerMultiplicityArrows (μ v) + cornerMultiplicityDots (μ v))
              (cornerMultiplicityDots (μ v)) :=
            quotientLocalCornerOrders_le_dotFirst Q h (D : Set _) E v (μ v)
          _ = _ := by
            have hm := quotientLocalMultiplicity_eq_counts Q h (D : Set _) E s v
            rw [hm.1, hm.2]
      have hd := quotientLocalDotCount_sum_le Q h D E s
      have ha := quotientLocalArrowCount_sum_le_sourceBound Q h D E s
      calc
        _ ≤ ∏ v : {v : TransverseQuotientSites Q // v ∈ V},
            (quotientLocalCornerOrders Q h (D : Set _) E v.1 (μ v.1)).ncard := hp
        _ ≤ ∏ v ∈ V,
            8 ^ quotientLocalDotCount s.1.1 Q v * Nat.choose
              (quotientLocalArrowCount s.1.1 Q v + quotientLocalDotCount s.1.1 Q v)
              (quotientLocalDotCount s.1.1 Q v) := by
          rw [← Finset.prod_coe_sort V
            (fun v => 8 ^ quotientLocalDotCount s.1.1 Q v * Nat.choose
              (quotientLocalArrowCount s.1.1 Q v + quotientLocalDotCount s.1.1 Q v)
              (quotientLocalDotCount s.1.1 Q v))]
          apply Finset.prod_le_prod'
          intro v hv
          exact hlocal v
        _ ≤ 2 ^ (36 * E) * Nat.choose (A + 14 * E) (12 * E) :=
          localBinomialProduct_le V (quotientLocalDotCount s.1.1 Q)
            (quotientLocalArrowCount s.1.1 Q) A E hd ha
        _ ≤ B := by
          dsimp [B]
          calc
            2 ^ (36 * E) * Nat.choose (A + 14 * E) (12 * E) ≤
                2 ^ (36 * E) * (2 ^ (14 * E) * Nat.choose (A + 16 * E) (16 * E)) :=
              Nat.mul_le_mul_left _ (binomialPadding_le A E)
            _ = _ := by
              rw [← Nat.mul_assoc, ← Nat.pow_add]
              rw [show 36 * E + 14 * E = 50 * E by omega]
    · letI : IsEmpty (Fiber a) := ⟨fun s => hex ⟨s.1, s.2⟩⟩
      simp [B]
  have hcardSigma : Fintype.card P =
      ∑ a : QuotientDiagramAssignments Q D E, Fintype.card (Fiber a) := by
    rw [← Fintype.card_congr (Equiv.sigmaFiberEquiv assignment), Fintype.card_sigma]
  have hcount : Fintype.card P ≤
      Fintype.card (QuotientDiagramAssignments Q D E) * B := by
    rw [hcardSigma]
    calc
      _ ≤ ∑ _a : QuotientDiagramAssignments Q D E, B :=
        Finset.sum_le_sum (fun a _ => hfiber a)
      _ = _ := by simp [Nat.mul_comm]
  rw [Nat.card_eq_fintype_card]
  calc
    _ ≤ Fintype.card (QuotientDiagramAssignments Q D E) * B := hcount
    _ ≤ 2 ^ (3 * E) * B :=
      Nat.mul_le_mul_right B (quotientDiagramAssignments_card_le Q D E hE)
    _ = _ := by
      dsimp [B, A]
      rw [← Nat.mul_assoc, ← Nat.pow_add]
      congr 2
      omega

end TiltedIsing.Impl.Tetris

end
