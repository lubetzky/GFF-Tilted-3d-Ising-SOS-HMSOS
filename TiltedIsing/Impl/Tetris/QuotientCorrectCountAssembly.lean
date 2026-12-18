-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Tetris.QuotientPeriodicCounts
public import TiltedIsing.Impl.Tetris.CorrectCountAssembly
public import TiltedIsing.Impl.Tetris.CompatibleFamily

@[expose] public section

namespace TiltedIsing.Impl.Tetris

private theorem quotient_sqAdj_four {x y : Square} (hxy : SqAdj x y) :
    (y.1 = x.1 + 1 ∧ y.2 = x.2) ∨
    (x.1 = y.1 + 1 ∧ x.2 = y.2) ∨
    (y.1 = x.1 ∧ y.2 = x.2 + 1) ∨
    (x.1 = y.1 ∧ x.2 = y.2 + 1) := by
  simp only [SqAdj] at hxy
  omega

private theorem quotientEdgeLift_shift (Q : FiniteTransverseQuotient)
    (e : QuotientEdgeOrbit Q) (p : Q.periods) (x : Square)
    (hp : quotientSiteRepresentative Q e.1 + (p.1 : Square) = x) :
    (quotientEdgeLift Q e).1 + (p.1 : Square) = x ∧
      (quotientEdgeLift Q e).2 + (p.1 : Square) =
        x + quotientDirectionVector e.2 := by
  constructor
  · simpa [quotientEdgeLift] using hp
  · change (quotientSiteRepresentative Q e.1 + quotientDirectionVector e.2) +
      (p.1 : Square) = x + quotientDirectionVector e.2
    calc
      _ = (quotientSiteRepresentative Q e.1 + (p.1 : Square)) +
          quotientDirectionVector e.2 := by abel
      _ = x + quotientDirectionVector e.2 := by rw [hp]

/-- Every square edge is a translated quotient edge lift, with its orientation recorded. -/
private theorem quotientAdjacentOrbit_lift (Q : FiniteTransverseQuotient)
    {x y : Square} (hxy : SqAdj x y) :
    ∃ e : QuotientEdgeOrbit Q, ∃ p : Q.periods,
      (e.1 = QuotientAddGroup.mk x ∧ quotientEdgeHead e = QuotientAddGroup.mk y ∧
        (quotientEdgeLift Q e).1 + (p.1 : Square) = x ∧
        (quotientEdgeLift Q e).2 + (p.1 : Square) = y) ∨
      (e.1 = QuotientAddGroup.mk y ∧ quotientEdgeHead e = QuotientAddGroup.mk x ∧
        (quotientEdgeLift Q e).1 + (p.1 : Square) = y ∧
        (quotientEdgeLift Q e).2 + (p.1 : Square) = x) := by
  rcases quotient_sqAdj_four hxy with h₁ | h₂ | h₃ | h₄
  · rcases h₁ with ⟨hstep, hcoord⟩
    obtain ⟨p, hp⟩ := quotientRepresentative_period Q x
    let e : QuotientEdgeOrbit Q := (QuotientAddGroup.mk x, 0)
    have hshift := quotientEdgeLift_shift Q e p x hp.symm
    have hxy' : x + (1, 0) = y := by
      apply Prod.ext
      · simpa using hstep.symm
      · simpa using hcoord.symm
    have hdir : quotientDirectionVector e.2 = (1, 0) := by simp [e, quotientDirectionVector]
    refine ⟨e, p, Or.inl ⟨rfl, ?_, hshift.1, ?_⟩⟩
    · change QuotientAddGroup.mk x + QuotientAddGroup.mk (1, 0) =
        QuotientAddGroup.mk y
      rw [← QuotientAddGroup.mk_add, hxy']
    · have hsecond := hshift.2
      rw [hdir, hxy'] at hsecond
      exact hsecond
  · rcases h₂ with ⟨hstep, hcoord⟩
    obtain ⟨p, hp⟩ := quotientRepresentative_period Q y
    let e : QuotientEdgeOrbit Q := (QuotientAddGroup.mk y, 0)
    have hshift := quotientEdgeLift_shift Q e p y hp.symm
    have hyx' : y + (1, 0) = x := by
      apply Prod.ext
      · simpa using hstep.symm
      · simpa using hcoord.symm
    have hdir : quotientDirectionVector e.2 = (1, 0) := by simp [e, quotientDirectionVector]
    refine ⟨e, p, Or.inr ⟨rfl, ?_, hshift.1, ?_⟩⟩
    · change QuotientAddGroup.mk y + QuotientAddGroup.mk (1, 0) =
        QuotientAddGroup.mk x
      rw [← QuotientAddGroup.mk_add, hyx']
    · have hsecond := hshift.2
      rw [hdir, hyx'] at hsecond
      exact hsecond
  · rcases h₃ with ⟨hstep, hcoord⟩
    obtain ⟨p, hp⟩ := quotientRepresentative_period Q x
    let e : QuotientEdgeOrbit Q := (QuotientAddGroup.mk x, 1)
    have hshift := quotientEdgeLift_shift Q e p x hp.symm
    have hxy' : x + (0, 1) = y := by
      apply Prod.ext
      · simpa using hstep.symm
      · simpa using hcoord.symm
    have hdir : quotientDirectionVector e.2 = (0, 1) := by simp [e, quotientDirectionVector]
    refine ⟨e, p, Or.inl ⟨rfl, ?_, hshift.1, ?_⟩⟩
    · change QuotientAddGroup.mk x + QuotientAddGroup.mk (0, 1) =
        QuotientAddGroup.mk y
      rw [← QuotientAddGroup.mk_add, hxy']
    · have hsecond := hshift.2
      rw [hdir, hxy'] at hsecond
      exact hsecond
  · rcases h₄ with ⟨hstep, hcoord⟩
    obtain ⟨p, hp⟩ := quotientRepresentative_period Q y
    let e : QuotientEdgeOrbit Q := (QuotientAddGroup.mk y, 1)
    have hshift := quotientEdgeLift_shift Q e p y hp.symm
    have hyx' : y + (0, 1) = x := by
      apply Prod.ext
      · simpa using hstep.symm
      · simpa using hcoord.symm
    have hdir : quotientDirectionVector e.2 = (0, 1) := by simp [e, quotientDirectionVector]
    refine ⟨e, p, Or.inr ⟨rfl, ?_, hshift.1, ?_⟩⟩
    · change QuotientAddGroup.mk y + QuotientAddGroup.mk (0, 1) =
        QuotientAddGroup.mk x
      rw [← QuotientAddGroup.mk_add, hyx']
    · have hsecond := hshift.2
      rw [hdir, hyx'] at hsecond
      exact hsecond

private theorem quotientSupportFinset_eq (Q : FiniteTransverseQuotient)
    (h : QuotientPeriodicHeight Q) (D : Finset (TransverseQuotientSites Q)) (E : ℕ)
    (s : QuotientDefectPreimages Q h (D : Set _) E) :
    quotientFiberDefectSupportFinset Q h s.1 = D := by
  apply Finset.coe_injective
  simp [quotientFiberDefectSupportFinset, s.2.1]

private theorem quotientNoPlaneDiff_of_class_not_mem (Q : FiniteTransverseQuotient)
    (h : QuotientPeriodicHeight Q) (D : Finset (TransverseQuotientSites Q)) (E : ℕ)
    (s : QuotientDefectPreimages Q h (D : Set _) E) (x : Square)
    (hx : QuotientAddGroup.mk x ∉ D) : x ∉ PlaneDiffSupport s.1.1 h.1 := by
  have hLift := quotientFiberDefectSupport_lift Q h s.1
  rw [hLift, quotientSupportFinset_eq Q h D E s]
  simpa [quotientSupportLift] using hx

private theorem quotientClass_mem_D_of_planeDiff (Q : FiniteTransverseQuotient)
    (h : QuotientPeriodicHeight Q) (D : Finset (TransverseQuotientSites Q)) (E : ℕ)
    (s : QuotientDefectPreimages Q h (D : Set _) E) (x : Square)
    (hx : x ∈ PlaneDiffSupport s.1.1 h.1) : QuotientAddGroup.mk x ∈ D := by
  have hLift := quotientFiberDefectSupport_lift Q h s.1
  rw [hLift, quotientSupportFinset_eq Q h D E s] at hx
  simpa [quotientSupportLift] using hx

private theorem quotientConfig_arrMin_period (Q : FiniteTransverseQuotient)
    (σ : Cube → Bool) (hσ : IsQuotientPeriodicConfig Q σ) (p : Q.periods)
    (x y : Square) :
    arrMin σ (x + (p.1 : Square), y + (p.1 : Square)) = arrMin σ (x, y) := by
  simp [arrMin, quotientConfig_arrows_period Q σ hσ p x y,
    quotientConfig_arrows_period Q σ hσ p y x]

/-- Equality of quotient diagram assignments is exactly equality of their dot and incident-edge
multiplicity functions (the proof of Lemma 2.15 [`lem:quotient-one-step`]). -/
theorem quotientDiagramAssignment_codes_eq (Q : FiniteTransverseQuotient)
    (h : QuotientPeriodicHeight Q) (D : Finset (TransverseQuotientSites Q)) (E : ℕ)
    (s t : QuotientDefectPreimages Q h (D : Set _) E)
    (heq : quotientDiagramAssignment Q h D E s = quotientDiagramAssignment Q h D E t) :
    quotientDiagramMultiplicityCode Q h D s.1 =
      quotientDiagramMultiplicityCode Q h D t.1 := by
  apply Prod.ext
  · funext x
    have hv := congrArg
      (fun a : QuotientDiagramAssignments Q D E => a.1 (Sum.inl x)) heq
    simpa [quotientDiagramAssignment, quotientDiagramMultiplicityCode,
      Finsupp.equivFunOnFinite_symm_apply_apply] using hv
  · funext e
    have hv := congrArg
      (fun a : QuotientDiagramAssignments Q D E => a.1 (Sum.inr e)) heq
    simpa [quotientDiagramAssignment, quotientDiagramMultiplicityCode,
      Finsupp.equivFunOnFinite_symm_apply_apply] using hv

/-- The quotient assignment determines every dot multiplicity, including translates of the
chosen representatives (the proof of Lemma 2.15 [`lem:quotient-one-step`]). -/
theorem quotientDiagramAssignment_dots_eq (Q : FiniteTransverseQuotient)
    (h : QuotientPeriodicHeight Q) (D : Finset (TransverseQuotientSites Q)) (E : ℕ)
    (s t : QuotientDefectPreimages Q h (D : Set _) E)
    (heq : quotientDiagramAssignment Q h D E s = quotientDiagramAssignment Q h D E t) :
    dots s.1.1 = dots t.1.1 := by
  have hcode := quotientDiagramAssignment_codes_eq Q h D E s t heq
  have hpreS : IsAdmissiblePreimage s.1.1 h.1 :=
    ⟨quotientFiber_admissibleOneStep Q h s.1, s.1.2.2.2⟩
  have hpreT : IsAdmissiblePreimage t.1.1 h.1 :=
    ⟨quotientFiber_admissibleOneStep Q h t.1, t.1.2.2.2⟩
  have hdotRep (v : TransverseQuotientSites Q) :
      dots s.1.1 (quotientSiteRepresentative Q v) =
        dots t.1.1 (quotientSiteRepresentative Q v) := by
    by_cases hv : v ∈ D
    · have hhalf := congrFun (congrArg Prod.fst hcode) ⟨v, hv⟩
      obtain ⟨ks, hks⟩ := dots_odd s.1.1 hpreS.1 (quotientSiteRepresentative Q v)
      obtain ⟨kt, hkt⟩ := dots_odd t.1.1 hpreT.1 (quotientSiteRepresentative Q v)
      simp [quotientDiagramMultiplicityCode, hks, hkt] at hhalf
      omega
    · have hnotS : quotientSiteRepresentative Q v ∉
          PlaneDiffSupport s.1.1 h.1 := by
        intro hdiff
        have hsupp : v ∈ quotientFiberDefectSupport Q h s.1 := by
          simpa [quotientFiberDefectSupport] using hdiff
        rw [s.2.1] at hsupp
        exact hv hsupp
      have hnotT : quotientSiteRepresentative Q v ∉
          PlaneDiffSupport t.1.1 h.1 := by
        intro hdiff
        have hsupp : v ∈ quotientFiberDefectSupport Q h t.1 := by
          simpa [quotientFiberDefectSupport] using hdiff
        rw [t.2.1] at hsupp
        exact hv hsupp
      have hnotDefectS : quotientSiteRepresentative Q v ∉ defectSupport s.1.1 := by
        rw [defectSupport_eq_planeDiffSupport s.1.1 h.1 hpreS]
        exact hnotS
      have hnotDefectT : quotientSiteRepresentative Q v ∉ defectSupport t.1.1 := by
        rw [defectSupport_eq_planeDiffSupport t.1.1 h.1 hpreT]
        exact hnotT
      exact (dots_eq_one_of_not_defect s.1.1
        hpreS.1 _ hnotDefectS).trans
        (dots_eq_one_of_not_defect t.1.1
          hpreT.1 _ hnotDefectT).symm
  funext x
  let v : TransverseQuotientSites Q := QuotientAddGroup.mk x
  let r : Square := quotientSiteRepresentative Q v
  obtain ⟨p, hp⟩ := quotientRepresentative_period Q x
  have hs := quotientConfig_dots_period Q s.1.1 s.1.2.1 p r
  have ht := quotientConfig_dots_period Q t.1.1 t.1.2.1 p r
  rw [hp, hs, ht]
  exact hdotRep v

/-- The quotient assignment determines the minimum opposing-arrow count on every incident
direction-labelled edge orbit (the proof of Lemma 2.15 [`lem:quotient-one-step`]). -/
theorem quotientDiagramAssignment_arrMin_eq (Q : FiniteTransverseQuotient)
    (h : QuotientPeriodicHeight Q) (D : Finset (TransverseQuotientSites Q)) (E : ℕ)
    (s t : QuotientDefectPreimages Q h (D : Set _) E)
    (heq : quotientDiagramAssignment Q h D E s = quotientDiagramAssignment Q h D E t)
    (e : QuotientEdgeOrbit Q) (he : e ∈ quotientIncidentEdgeOrbits Q D) :
    arrMin s.1.1 (quotientEdgeLift Q e) = arrMin t.1.1 (quotientEdgeLift Q e) := by
  have hcode := quotientDiagramAssignment_codes_eq Q h D E s t heq
  have hv := congrFun (congrArg Prod.snd hcode) ⟨e, he⟩
  simpa [quotientDiagramMultiplicityCode] using hv

private theorem arrows_eq_of_arrMin_eq (σ τ : Cube → Bool) (h : Square → ℤ)
    (hpreσ : IsAdmissiblePreimage σ h) (hpreτ : IsAdmissiblePreimage τ h)
    {x y : Square} (hxy : SqAdj x y)
    (hmin : arrMin σ (x, y) = arrMin τ (x, y)) : arrows σ x y = arrows τ x y := by
  have hbalσ := arrows_charge_balance σ h hpreσ x y hxy
  have hbalτ := arrows_charge_balance τ h hpreτ x y hxy
  have hdif : (arrows σ x y : ℤ) - arrows σ y x =
      (arrows τ x y : ℤ) - arrows τ y x := by
    calc
      _ = h y - h x := hbalσ.1
      _ = _ := hbalτ.1.symm
  have hsum : (arrows σ x y : ℤ) + arrows σ y x =
      (arrows τ x y : ℤ) + arrows τ y x := by
    calc
      _ = |h y - h x| + 2 * arrMin σ (x, y) := hbalσ.2
      _ = |h y - h x| + 2 * arrMin τ (x, y) := by rw [hmin]
      _ = _ := hbalτ.2.symm
  omega

private theorem quotientDiagramAssignment_arrows_eq_on_edge
    (Q : FiniteTransverseQuotient) (h : QuotientPeriodicHeight Q)
    (D : Finset (TransverseQuotientSites Q)) (E : ℕ)
    (s t : QuotientDefectPreimages Q h (D : Set _) E)
    (heq : quotientDiagramAssignment Q h D E s = quotientDiagramAssignment Q h D E t)
    {x y : Square} (hxy : SqAdj x y) :
    arrows s.1.1 x y = arrows t.1.1 x y := by
  have hpreS : IsAdmissiblePreimage s.1.1 h.1 :=
    ⟨quotientFiber_admissibleOneStep Q h s.1, s.1.2.2.2⟩
  have hpreT : IsAdmissiblePreimage t.1.1 h.1 :=
    ⟨quotientFiber_admissibleOneStep Q h t.1, t.1.2.2.2⟩
  by_cases hxD : QuotientAddGroup.mk x ∈ D
  · rcases quotientAdjacentOrbit_lift Q hxy with ⟨e, p, hor⟩
    have he : e ∈ quotientIncidentEdgeOrbits Q D := by
      simp only [quotientIncidentEdgeOrbits, Finset.mem_filter, Finset.mem_univ,
        true_and]
      rcases hor with hforward | hbackward
      · rw [quotientEdgeTouchesSupport, hforward.1]
        exact Or.inl hxD
      · rw [quotientEdgeTouchesSupport, hbackward.1]
        exact Or.inr (by simpa [hbackward.2.1] using hxD)
    have hminCanonical := quotientDiagramAssignment_arrMin_eq Q h D E s t heq e he
    rcases hor with hforward | hbackward
    · have hperS := quotientConfig_arrMin_period Q s.1.1 s.1.2.1 p
        (quotientEdgeLift Q e).1 (quotientEdgeLift Q e).2
      have hperT := quotientConfig_arrMin_period Q t.1.1 t.1.2.1 p
        (quotientEdgeLift Q e).1 (quotientEdgeLift Q e).2
      rw [hforward.2.2.1, hforward.2.2.2] at hperS hperT
      have hmin : arrMin s.1.1 (x, y) = arrMin t.1.1 (x, y) :=
        hperS.trans (hminCanonical.trans hperT.symm)
      exact arrows_eq_of_arrMin_eq s.1.1 t.1.1 h.1 hpreS hpreT hxy hmin
    · have hperS := quotientConfig_arrMin_period Q s.1.1 s.1.2.1 p
        (quotientEdgeLift Q e).1 (quotientEdgeLift Q e).2
      have hperT := quotientConfig_arrMin_period Q t.1.1 t.1.2.1 p
        (quotientEdgeLift Q e).1 (quotientEdgeLift Q e).2
      rw [hbackward.2.2.1, hbackward.2.2.2] at hperS hperT
      have hminRev : arrMin s.1.1 (y, x) = arrMin t.1.1 (y, x) :=
        hperS.trans (hminCanonical.trans hperT.symm)
      have hmin : arrMin s.1.1 (x, y) = arrMin t.1.1 (x, y) := by
        simpa [arrMin, min_comm] using hminRev
      exact arrows_eq_of_arrMin_eq s.1.1 t.1.1 h.1 hpreS hpreT hxy hmin
  · by_cases hyD : QuotientAddGroup.mk y ∈ D
    · rcases quotientAdjacentOrbit_lift Q hxy with ⟨e, p, hor⟩
      have he : e ∈ quotientIncidentEdgeOrbits Q D := by
        simp only [quotientIncidentEdgeOrbits, Finset.mem_filter, Finset.mem_univ,
          true_and]
        rcases hor with hforward | hbackward
        · rw [quotientEdgeTouchesSupport, hforward.1]
          exact Or.inr (by simpa [hforward.2.1] using hyD)
        · rw [quotientEdgeTouchesSupport, hbackward.1]
          exact Or.inl hyD
      have hminCanonical := quotientDiagramAssignment_arrMin_eq Q h D E s t heq e he
      rcases hor with hforward | hbackward
      · have hperS := quotientConfig_arrMin_period Q s.1.1 s.1.2.1 p
          (quotientEdgeLift Q e).1 (quotientEdgeLift Q e).2
        have hperT := quotientConfig_arrMin_period Q t.1.1 t.1.2.1 p
          (quotientEdgeLift Q e).1 (quotientEdgeLift Q e).2
        rw [hforward.2.2.1, hforward.2.2.2] at hperS hperT
        have hmin : arrMin s.1.1 (x, y) = arrMin t.1.1 (x, y) :=
          hperS.trans (hminCanonical.trans hperT.symm)
        exact arrows_eq_of_arrMin_eq s.1.1 t.1.1 h.1 hpreS hpreT hxy hmin
      · have hperS := quotientConfig_arrMin_period Q s.1.1 s.1.2.1 p
          (quotientEdgeLift Q e).1 (quotientEdgeLift Q e).2
        have hperT := quotientConfig_arrMin_period Q t.1.1 t.1.2.1 p
          (quotientEdgeLift Q e).1 (quotientEdgeLift Q e).2
        rw [hbackward.2.2.1, hbackward.2.2.2] at hperS hperT
        have hminRev : arrMin s.1.1 (y, x) = arrMin t.1.1 (y, x) :=
          hperS.trans (hminCanonical.trans hperT.symm)
        have hmin : arrMin s.1.1 (x, y) = arrMin t.1.1 (x, y) := by
          simpa [arrMin, min_comm] using hminRev
        exact arrows_eq_of_arrMin_eq s.1.1 t.1.1 h.1 hpreS hpreT hxy hmin
    · have hnotSx : x ∉ PlaneDiffSupport s.1.1 h.1 :=
        quotientNoPlaneDiff_of_class_not_mem Q h D E s x hxD
      have hnotSy : y ∉ PlaneDiffSupport s.1.1 h.1 :=
        quotientNoPlaneDiff_of_class_not_mem Q h D E s y hyD
      have hnotTx : x ∉ PlaneDiffSupport t.1.1 h.1 :=
        quotientNoPlaneDiff_of_class_not_mem Q h D E t x hxD
      have hnotTy : y ∉ PlaneDiffSupport t.1.1 h.1 :=
        quotientNoPlaneDiff_of_class_not_mem Q h D E t y hyD
      have hcolSx : column s.1.1 x = column (sosSpin h.1) x := by
        simpa [PlaneDiffSupport] using hnotSx
      have hcolSy : column s.1.1 y = column (sosSpin h.1) y := by
        simpa [PlaneDiffSupport] using hnotSy
      have hcolTx : column t.1.1 x = column (sosSpin h.1) x := by
        simpa [PlaneDiffSupport] using hnotTx
      have hcolTy : column t.1.1 y = column (sosSpin h.1) y := by
        simpa [PlaneDiffSupport] using hnotTy
      have hS : arrows s.1.1 x y = arrows (sosSpin h.1) x y := by
        unfold arrows
        congr 1
        ext z
        simp only [arrowLevels]
        rw [hcolSx, hcolSy]
      have hT : arrows t.1.1 x y = arrows (sosSpin h.1) x y := by
        unfold arrows
        congr 1
        ext z
        simp only [arrowLevels]
        rw [hcolTx, hcolTy]
      exact hS.trans hT.symm

/-- Equal quotient multiplicity assignments give equal complete arrow-multiplicity functions.
The incident-edge minima determine both orientations by charge balance; edges outside the support
agree with the reference graph (the proof of Lemma 2.15 [`lem:quotient-one-step`]). -/
theorem quotientDiagramAssignment_arrows_eq (Q : FiniteTransverseQuotient)
    (h : QuotientPeriodicHeight Q) (D : Finset (TransverseQuotientSites Q)) (E : ℕ)
    (s t : QuotientDefectPreimages Q h (D : Set _) E)
    (heq : quotientDiagramAssignment Q h D E s = quotientDiagramAssignment Q h D E t) :
    interfaceArrowMultiplicity s.1.1 = interfaceArrowMultiplicity t.1.1 := by
  funext x
  funext y
  by_cases hxy : SqAdj x y
  · simp only [interfaceArrowMultiplicity, hxy, ↓reduceIte]
    exact quotientDiagramAssignment_arrows_eq_on_edge Q h D E s t heq hxy
  · simp [interfaceArrowMultiplicity, hxy]

private theorem decoratedDotArrow_ext (a b : DecoratedDotArrow)
    (hdot : a.dot = b.dot) (harr : a.arr = b.arr)
    (horder : a.cornerOrder = b.cornerOrder) : a = b := by
  cases a
  cases b
  simp_all

/-- Equal quotient assignments and equal corner orders give equal pulled-back decorated diagrams.
The source uses this pair of data before reconstructing the periodic preimage
(the proof of Lemma 2.15 [`lem:quotient-one-step`]). -/
theorem quotientDiagramAssignment_decorated_eq (Q : FiniteTransverseQuotient)
    (h : QuotientPeriodicHeight Q) (D : Finset (TransverseQuotientSites Q)) (E : ℕ)
    (s t : QuotientDefectPreimages Q h (D : Set _) E)
    (heq : quotientDiagramAssignment Q h D E s = quotientDiagramAssignment Q h D E t)
    (horders : ∀ v : Square,
      decoratedCornerOrder s.1.1 (quotientFiber_admissibleOneStep Q h s.1) v =
        decoratedCornerOrder t.1.1 (quotientFiber_admissibleOneStep Q h t.1) v) :
    toDecoratedDotArrow s.1.1 (quotientFiber_admissibleOneStep Q h s.1) =
      toDecoratedDotArrow t.1.1 (quotientFiber_admissibleOneStep Q h t.1) := by
  have hdot := quotientDiagramAssignment_dots_eq Q h D E s t heq
  have harr := quotientDiagramAssignment_arrows_eq Q h D E s t heq
  have horder : decoratedCornerOrder s.1.1 (quotientFiber_admissibleOneStep Q h s.1) =
      decoratedCornerOrder t.1.1 (quotientFiber_admissibleOneStep Q h t.1) := funext horders
  apply decoratedDotArrow_ext
  · simpa [toDecoratedDotArrow] using hdot
  · simpa [toDecoratedDotArrow] using harr
  · simpa [toDecoratedDotArrow] using horder

/-- Quotient diagram encoding: at most five slots per defect class, at most `2^(3E)` possible
multiplicity assignments, and the assignment fixes the complete dot-and-arrow multiplicity
functions (the proof of Lemma 2.15 [`lem:quotient-one-step`]). -/
theorem quotientDiagramEncoding_count (Q : FiniteTransverseQuotient)
    (h : QuotientPeriodicHeight Q) (D : Finset (TransverseQuotientSites Q))
    (E : ℕ) (hE : 2 * D.card ≤ E) :
    Fintype.card (QuotientDiagramSlot Q D) ≤ 5 * D.card ∧
    Fintype.card (QuotientDiagramAssignments Q D E) ≤ 2 ^ (3 * E) ∧
    ∀ s t : QuotientDefectPreimages Q h (D : Set _) E,
      quotientDiagramAssignment Q h D E s = quotientDiagramAssignment Q h D E t →
        dots s.1.1 = dots t.1.1 ∧
          interfaceArrowMultiplicity s.1.1 = interfaceArrowMultiplicity t.1.1 := by
  classical
  letI : Finite (TransverseQuotientSites Q) := transverseQuotientSites_finite Q
  letI : Fintype (TransverseQuotientSites Q) := Fintype.ofFinite _
  letI : Fintype {e : QuotientEdgeOrbit Q // e ∈ quotientIncidentEdgeOrbits Q D} :=
    Finset.Subtype.fintype (quotientIncidentEdgeOrbits Q D)
  exact ⟨quotientDiagramSlot_card_le Q D,
    quotientDiagramAssignments_card_le Q D E hE,
    fun s t heq => ⟨quotientDiagramAssignment_dots_eq Q h D E s t heq,
      quotientDiagramAssignment_arrows_eq Q h D E s t heq⟩⟩

end TiltedIsing.Impl.Tetris

end
