-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Tetris.QuotientTruncation

import Mathlib.Analysis.SpecialFunctions.Exp

@[expose] public section

namespace TiltedIsing.Impl.Tetris

open Filter Topology

/-- The quotient defect support of a fiber state, read from the one-dot characterization of the
Tetris image on each transverse orbit (Lemma 2.15 [`lem:quotient-one-step`]). -/
def quotientFiberDefectSupport (Q : FiniteTransverseQuotient)
    (h : QuotientPeriodicHeight Q) (σ : QuotientOneStepFiber Q h) :
    Set (TransverseQuotientSites Q) :=
  {v | quotientSiteRepresentative Q v ∈ PlaneDiffSupport σ.1 h.1}

/-- The defect support is a finite quotient set because the transverse carrier has finite index.
-/
theorem quotientFiberDefectSupport_finite (Q : FiniteTransverseQuotient)
    (h : QuotientPeriodicHeight Q) (σ : QuotientOneStepFiber Q h) :
    (quotientFiberDefectSupport Q h σ).Finite := by
  letI : Finite (TransverseQuotientSites Q) := transverseQuotientSites_finite Q
  exact Set.toFinite _

/-- The finite quotient support obtained from representative columns. -/
noncomputable def quotientFiberDefectSupportFinset (Q : FiniteTransverseQuotient)
    (h : QuotientPeriodicHeight Q) (σ : QuotientOneStepFiber Q h) :
    Finset (TransverseQuotientSites Q) :=
  (quotientFiberDefectSupport_finite Q h σ).toFinset

private theorem quotientColumn_diff_iff_period {Q : FiniteTransverseQuotient}
    {h : QuotientPeriodicHeight Q} {σ : QuotientOneStepFiber Q h}
    (x : Square) (p : Q.periods) :
    x ∈ PlaneDiffSupport σ.1 h.1 ↔
      x + (p.1 : Square) ∈ PlaneDiffSupport σ.1 h.1 := by
  have hspin (k : ℤ) : column σ.1 (x + (p.1 : Square)) (k + Q.heightOffset p) =
      column σ.1 x k := by
    change σ.1 (x.1 + p.1.1, x.2 + p.1.2, k + Q.heightOffset p) =
      σ.1 (x.1, x.2, k)
    exact σ.2.1 p (x.1, x.2, k)
  have hgraph (k : ℤ) :
      column (sosSpin h.1) (x + (p.1 : Square)) (k + Q.heightOffset p) =
        column (sosSpin h.1) x k := by
    change decide (k + Q.heightOffset p < h.1 (x + (p.1 : Square))) =
      decide (k < h.1 x)
    rw [h.2 x p]
    exact Bool.decide_congr (by omega)
  have hspinShift : column σ.1 (x + (p.1 : Square)) =
      fun k => column σ.1 x (k - Q.heightOffset p) := by
    funext k
    simpa using hspin (k - Q.heightOffset p)
  have hgraphShift : column (sosSpin h.1) (x + (p.1 : Square)) =
      fun k => column (sosSpin h.1) x (k - Q.heightOffset p) := by
    funext k
    simpa using hgraph (k - Q.heightOffset p)
  have hEq : column σ.1 (x + (p.1 : Square)) =
      column (sosSpin h.1) (x + (p.1 : Square)) ↔
      column σ.1 x = column (sosSpin h.1) x := by
    rw [hspinShift, hgraphShift]
    constructor
    · intro heq
      funext k
      have hk := congrFun heq (k + Q.heightOffset p)
      simpa using hk
    · intro heq
      funext k
      exact congrFun heq (k - Q.heightOffset p)
  simp only [PlaneDiffSupport, Set.mem_setOf_eq]
  exact not_congr hEq.symm

/-- The representative support lifts to the complete disagreement set in the covering plane,
including every prescribed offset translate. -/
theorem quotientFiberDefectSupport_lift (Q : FiniteTransverseQuotient)
    (h : QuotientPeriodicHeight Q) (σ : QuotientOneStepFiber Q h) :
    PlaneDiffSupport σ.1 h.1 =
      quotientSupportLift Q (quotientFiberDefectSupportFinset Q h σ : Set
        (TransverseQuotientSites Q)) := by
  ext x
  constructor
  · intro hx
    change QuotientAddGroup.mk x ∈
      (quotientFiberDefectSupportFinset Q h σ : Set (TransverseQuotientSites Q))
    have hp := quotientRepresentative_period Q x
    obtain ⟨p, hp⟩ := hp
    let rep := quotientSiteRepresentative Q (QuotientAddGroup.mk x)
    have hper := quotientColumn_diff_iff_period (h := h) (σ := σ) rep p
    have hmem : rep ∈ PlaneDiffSupport σ.1 h.1 := by
      have htranslated : rep + (p.1 : Square) ∈ PlaneDiffSupport σ.1 h.1 := by
        rw [← hp]
        exact hx
      exact hper.mpr htranslated
    simpa [quotientFiberDefectSupportFinset, quotientFiberDefectSupport] using hmem
  · intro hx
    have hmem : QuotientAddGroup.mk x ∈
        quotientFiberDefectSupportFinset Q h σ := by
      change QuotientAddGroup.mk x ∈
        (quotientFiberDefectSupportFinset Q h σ : Set (TransverseQuotientSites Q)) at hx
      exact hx
    let rep := quotientSiteRepresentative Q (QuotientAddGroup.mk x)
    have hrep : rep ∈
        PlaneDiffSupport σ.1 h.1 := by
      simpa [quotientFiberDefectSupportFinset, quotientFiberDefectSupport] using hmem
    obtain ⟨p, hp⟩ := quotientRepresentative_period Q x
    have hper := quotientColumn_diff_iff_period (h := h) (σ := σ) rep p
    have htranslated : rep + (p.1 : Square) ∈ PlaneDiffSupport σ.1 h.1 :=
      hper.mp hrep
    rw [hp]
    exact htranslated

/-- The quotient excess of an actual one-step fiber state, counted once on each geometric
vertex and direction-labelled edge orbit. -/
noncomputable def quotientFiberExcess (Q : FiniteTransverseQuotient)
    (h : QuotientPeriodicHeight Q) (σ : QuotientOneStepFiber Q h) : ℕ :=
  quotientPreimageExcessOn Q σ.1 (quotientFiberDefectSupport Q h σ)

/-- Every actual quotient preimage has at least two units of excess per supported transverse
class, including wrapped and whole-quotient supports (the proof of Lemma 2.15 [`lem:quotient-one-step`]). -/
theorem quotientFiberExcess_ge_two_card (Q : FiniteTransverseQuotient)
    (h : QuotientPeriodicHeight Q) (σ : QuotientOneStepFiber Q h) :
    2 * (quotientFiberDefectSupportFinset Q h σ).card ≤ quotientFiberExcess Q h σ := by
  let D := quotientFiberDefectSupportFinset Q h σ
  have hmod : IsQuotientModification Q σ.1 h (D : Set (TransverseQuotientSites Q)) := by
    refine ⟨σ.2.1, σ.2.2.1, σ.2.2.2, ?_⟩
    simpa [D] using quotientFiberDefectSupport_lift Q h σ
  have hbound := quotientPreimageExcessOn_ge_two_card D hmod
  simpa [D, quotientFiberExcess, quotientFiberDefectSupportFinset,
    quotientFiberDefectSupport] using hbound

/-- The actual Boltzmann weight of a state in the quotient fiber, using its quotient excess
and the source inverse-temperature parameter β (the proof of Lemma 2.15 [`lem:quotient-one-step`]). -/
noncomputable def quotientFiberBoltzmannWeight (β : ℝ) (Q : FiniteTransverseQuotient)
    (h : QuotientPeriodicHeight Q) (σ : QuotientOneStepFiber Q h) : ℝ :=
  Real.exp (-β * (quotientFiberExcess Q h σ : ℝ))

/-- The actual normalized-fiber partition series before the summability estimate is established.
This is a tsum over quotient-periodic configurations, rather than a cardinality-only support
model. -/
noncomputable def quotientFiberBoltzmannSeries (β : ℝ) (Q : FiniteTransverseQuotient)
    (h : QuotientPeriodicHeight Q) : ℝ :=
  ∑' σ : QuotientOneStepFiber Q h, quotientFiberBoltzmannWeight β Q h σ

/-- The actual quotient defect activity: the excess-weighted sum over all one-step quotient
preimages whose disagreement support is exactly `D`, as in §2.2 [`sec:enumeration`]. -/
noncomputable def quotientDefectActivity (β : ℝ) (Q : FiniteTransverseQuotient)
    (h : QuotientPeriodicHeight Q) (D : Set (TransverseQuotientSites Q)) : ENNReal :=
  ∑' σ : {s : QuotientOneStepFiber Q h // quotientFiberDefectSupport Q h s = D},
    ENNReal.ofReal (quotientFiberBoltzmannWeight β Q h σ.1)

/-- Each actual quotient fiber atom has strictly positive Boltzmann weight. -/
theorem quotientFiberBoltzmannWeight_pos (β : ℝ) (Q : FiniteTransverseQuotient)
    (h : QuotientPeriodicHeight Q) (σ : QuotientOneStepFiber Q h) :
    0 < quotientFiberBoltzmannWeight β Q h σ := by
  exact Real.exp_pos _

/-- Once the actual excess-weighted series is summable, the source's increasing finite cutoffs
condition it and converge in total variation. The remaining quotient-estimates obligation is to
prove this summability for all sufficiently large β with constants uniform in the quotient. -/
theorem quotientFiber_actual_truncation_tv (β : ℝ) (Q : FiniteTransverseQuotient)
    (h : QuotientPeriodicHeight Q)
    (hsummable : Summable (quotientFiberBoltzmannWeight β Q h)) :
    (∀ J, quotientCutoffTV (quotientFiberBoltzmannWeight β Q h)
        ((quotientOneStepFiber_cutoffs Q h).sets J) =
      quotientOmittedMass (quotientFiberBoltzmannWeight β Q h)
        ((quotientOneStepFiber_cutoffs Q h).sets J)) ∧
      Tendsto (fun J => quotientCutoffTV (quotientFiberBoltzmannWeight β Q h)
        ((quotientOneStepFiber_cutoffs Q h).sets J)) atTop (𝓝 0) := by
  letI : Countable (QuotientOneStepFiber Q h) := quotientOneStepFiber_countable Q h
  exact quotientCutoff_tv_tendsto (quotientFiberBoltzmannWeight β Q h) hsummable
    (quotientFiberBoltzmannWeight_pos β Q h) (quotientOneStepFiber_cutoffs Q h)

end TiltedIsing.Impl.Tetris

end
