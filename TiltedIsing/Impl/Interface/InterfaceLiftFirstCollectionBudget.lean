-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Interface.InterfaceLiftFirstArrowBudget
public import TiltedIsing.Impl.Tetris.QuotientPositiveBudget
import Mathlib.Data.Finset.Preimage

/-! # Collection bound for the lift-first interface window (the proof of Proposition 3.23 [`prop:interface-first-fiber`]) -/

@[expose] public section
namespace TiltedIsing.Impl.Interface

open Set TiltedIsing.Impl.Tetris
open scoped Classical ENNReal
noncomputable section

/-- The oriented dot of a lifted reference column. -/
def liftFirstReferenceDotAt {Q : FiniteTransverseQuotient} (S : QuotientPeriodicHeight Q) (x : Square) : OrientedReferenceFace :=
  (((x.1, x.2, S.val x - 1), 2), true)

private theorem referenceDotAt_mem {Q : FiniteTransverseQuotient} (S : QuotientPeriodicHeight Q) (x : Square) :
    liftFirstReferenceDotAt S x ∈ orientedReferenceFaces (sosSpin S.val) := by
  constructor <;> simp [liftFirstReferenceDotAt, IsReferencePlaquette, sosSpin, TiltedIsing.unitVec]

/-- A budget incidence is represented by its oriented reference plaquette orbit. -/
def liftFirstReferenceIncidenceFace (Q : FiniteTransverseQuotient)
    (S : QuotientPeriodicHeight Q) :
    QuotientReferencePlaquette Q S → QuotientOrientedFace Q
  | .dot v => quotientOrientedFace Q (liftFirstReferenceDotAt S (quotientSiteRepresentative Q v))
  | .arrow a => quotientOrientedFace Q (quotientArrowFace Q S a)

/-- Orientation distinguishes the direction of a wall from the normal of a dot.
Within either class the orbit recovers the incidence. -/
theorem liftFirstReferenceIncidenceFace_injective (Q : FiniteTransverseQuotient)
    (S : QuotientPeriodicHeight Q) : Function.Injective (liftFirstReferenceIncidenceFace Q S) := by
  intro p q he
  cases p with
  | dot v =>
    cases q with
    | dot w =>
      have h := congrArg (quotientFaceColumn Q) he
      change (QuotientAddGroup.mk (quotientSiteRepresentative Q v) :
          TransverseQuotientSites Q) = QuotientAddGroup.mk (quotientSiteRepresentative Q w) at h
      rw [quotientSiteRepresentative_spec, quotientSiteRepresentative_spec] at h
      rw [h]
    | arrow a =>
      have h := congrArg (fun f : QuotientOrientedFace Q => f.1.2.val) he
      change 2 = a.1.2.val at h
      exact (by omega : False).elim
  | arrow a =>
    cases q with
    | dot v =>
      have h := congrArg (fun f : QuotientOrientedFace Q => f.1.2.val) he
      change a.1.2.val = 2 at h
      exact (by omega : False).elim
    | arrow b =>
      rw [quotientArrowFace_orbit_injective Q S he]

/-- The affected dots as well as the full directed arrow incidences lie in
the lift-first footprint, with no assumption on the transverse periods. -/
theorem liftFirstReferenceIncidenceFace_mem (Q : FiniteTransverseQuotient)
    (S : QuotientPeriodicHeight Q) (D : Finset (TransverseQuotientSites Q))
    (q : QuotientReferencePlaquette Q S) (hq : quotientReferenceIncident Q S D q) :
    liftFirstReferenceIncidenceFace Q S q ∈
      quotientOrientedFace Q '' liftFirstFaces 2 (sosSpin S.val) (quotientSupportLift Q D) := by
  cases q with
  | arrow a =>
    exact ⟨_, quotientArrowFace_mem_liftFirstFaces Q S D a hq, rfl⟩
  | dot v =>
    change v ∈ quotientAffectedVertices Q D at hq
    obtain ⟨⟨u, j⟩, hu, hv⟩ := Finset.mem_image.mp hq
    let x := quotientSiteRepresentative Q v
    let y := quotientSiteRepresentative Q u
    have hdist : sqStarDist y (squareCornerVertex y j) ≤ 1 := by
      fin_cases j <;> simp [squareCornerVertex, sqStarDist_eq_supDist]
    have hnear : quotientSqStarAdj Q u (QuotientAddGroup.mk x) := by
      have hv' : (QuotientAddGroup.mk (squareCornerVertex y j) : TransverseQuotientSites Q) = v := hv
      rw [quotientSiteRepresentative_spec, ← hv']
      by_cases h : y = squareCornerVertex y j
      · exact Or.inl ((quotientSiteRepresentative_spec Q u).symm.trans (congrArg QuotientAddGroup.mk h))
      · refine Or.inr ⟨y, squareCornerVertex y j, quotientSiteRepresentative_spec Q u, rfl, h, ?_⟩
        fin_cases j <;> simp [squareCornerVertex, sqStarDist_eq_supDist] at h ⊢
    obtain ⟨z, hz, hzx⟩ := quotient_nearby_support_lift Q (D : Set _) x u
      (Finset.mem_product.mp hu).1 hnear
    exact ⟨liftFirstReferenceDotAt S x, Set.mem_iUnion₂.mpr ⟨z, hz, liftFirstComponentFaces_mem_of_near
      2 (sosSpin S.val) _ hz _ (referenceDotAt_mem S x) (Or.inl hzx)⟩, rfl⟩

/-- Compatible supports admitted by the lift-first footprint on the actual
reference, weighted by their quotient one-step fiber activities. -/
def liftFirstCollectionSum (t : ℝ) (Q : FiniteTransverseQuotient)
    (S : QuotientPeriodicHeight Q) (W : Finset (QuotientOrientedFace Q)) : ℝ≥0∞ := by
  letI : Finite (TransverseQuotientSites Q) := transverseQuotientSites_finite Q
  letI : Fintype (TransverseQuotientSites Q) := Fintype.ofFinite _
  let A := (quotientBudgetSupports Q Finset.univ).filter fun (D : Finset (TransverseQuotientSites Q)) =>
    quotientOrientedFace Q '' liftFirstFaces 2 (sosSpin S.val) (quotientSupportLift Q (D : Set _)) ⊆
      (W : Set _)
  exact ∑ F ∈ A.powerset.filter QuotientActualSupportsCompatible,
    ∏ D ∈ F, quotientDefectActivity t Q S (D : Set _)

/-- The lift-first collection estimate with absolute constants before the
transverse quotient, reference and finite physical window. The proof
passes through the incidence budget, so it also counts the histories
admitted by removing cross-collar walls (the proof of Proposition 3.23 [`prop:interface-first-fiber`]). -/
theorem liftFirstCollectionSum_uniform :
    ∃ C t₀ : ℝ, 0 < C ∧ ∀ t : ℝ, t₀ ≤ t →
      ∀ (Q : FiniteTransverseQuotient) (S : QuotientPeriodicHeight Q)
        (W : Finset (QuotientOrientedFace Q)),
        liftFirstCollectionSum t Q S W ≤
          ENNReal.ofReal (Real.exp (C * Real.exp (-t / 64) * W.card)) := by
  obtain ⟨C, t₀, hC, hb⟩ := quotientReferenceBudget_positive
  refine ⟨C, t₀, hC, fun t ht Q S W => ?_⟩
  let f := liftFirstReferenceIncidenceFace Q S
  let V := W.preimage f (liftFirstReferenceIncidenceFace_injective Q S).injOn
  have hcard : V.card ≤ W.card := by
    rw [Finset.card_preimage]
    exact Finset.card_filter_le _ _
  have hsum : liftFirstCollectionSum t Q S W ≤ quotientReferenceBudgetSum t Q S V := by
    unfold liftFirstCollectionSum quotientReferenceBudgetSum
    refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => bot_le)
    intro F hF
    obtain ⟨hF, hc⟩ := Finset.mem_filter.mp hF
    refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr ?_, hc⟩
    intro D hD
    obtain ⟨hD', hW⟩ := Finset.mem_filter.mp ((Finset.mem_powerset.mp hF) hD)
    obtain ⟨_, hne, hconn⟩ := (mem_quotientBudgetSupports Q _ D).mp hD'
    have ha : IsQuotientReferenceBudgetSupport Q S V D :=
      ⟨hne, hconn, fun q hq => Finset.mem_preimage.mpr
        (hW (liftFirstReferenceIncidenceFace_mem Q S D q hq))⟩
    exact (mem_quotientReferenceBudgetSupports Q S V D).mpr
      ⟨quotientReferenceBudgetSupport_subset_roots Q S V D ha, ha⟩
  refine hsum.trans ((hb Q S V t ht).trans ?_)
  exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left
    (by exact_mod_cast hcard) (by positivity)))

end
end TiltedIsing.Impl.Interface
