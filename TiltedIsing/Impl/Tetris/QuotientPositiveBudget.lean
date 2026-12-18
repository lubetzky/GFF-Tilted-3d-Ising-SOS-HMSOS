-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Tetris.QuotientReferenceBudget

import Mathlib.Analysis.SpecialFunctions.Exp

@[expose] public section

open scoped Classical

namespace TiltedIsing.Impl.Tetris

/-- The finite quotient carrier of all reference dots and directional arrow occurrences for a
periodic height (the proof of Lemma 2.15 [`lem:quotient-one-step`]). -/
noncomputable def quotientReferenceWindowAll (Q : FiniteTransverseQuotient)
    (h : QuotientPeriodicHeight Q) : Finset (QuotientReferencePlaquette Q h) := by
  classical
  letI : Finite (TransverseQuotientSites Q) := transverseQuotientSites_finite Q
  letI : Fintype (TransverseQuotientSites Q) := Fintype.ofFinite _
  letI : Fintype (QuotientEdgeOrbit Q) := inferInstance
  letI : Fintype (QuotientReferenceArrowOccurrence Q h) := inferInstance
  exact (Finset.univ.image QuotientReferencePlaquette.dot) ∪
    (Finset.univ.image QuotientReferencePlaquette.arrow)

theorem quotientReferenceWindowAll_incident (Q : FiniteTransverseQuotient)
    (h : QuotientPeriodicHeight Q) (D : Finset (TransverseQuotientSites Q))
    (q : QuotientReferencePlaquette Q h) :
    quotientReferenceIncident Q h D q → q ∈ quotientReferenceWindowAll Q h := by
  classical
  intro _
  cases q with
  | dot v =>
      simp [quotientReferenceWindowAll]
  | arrow a =>
      simp [quotientReferenceWindowAll]

private theorem quotientReferenceFamily_bound (β : ℝ)
    (Q : FiniteTransverseQuotient) (h : QuotientPeriodicHeight Q)
    (W : Finset (QuotientReferencePlaquette Q h))
    (hactivity : ∀ D : Finset (TransverseQuotientSites Q), D.Nonempty →
      ((quotientSupportGraph Q).induce (D : Set (TransverseQuotientSites Q))).Connected →
      quotientDefectActivity β Q h (D : Set (TransverseQuotientSites Q)) ≤
        ENNReal.ofReal
          (2 * Real.exp (2 * Real.exp (-β / 64) *
            (quotientReferenceArrowCount Q h D : ℝ) - β * (D.card : ℝ))))
    (F : Finset (Finset (TransverseQuotientSites Q)))
    (hF : QuotientActualSupportsCompatible F)
    (hallowed : ∀ D ∈ F, IsQuotientReferenceBudgetSupport Q h W D) :
    (∏ D ∈ F, quotientDefectActivity β Q h
        (D : Set (TransverseQuotientSites Q))) ≤
      ENNReal.ofReal (Real.exp (36 * Real.exp (-β / 64) * (W.card : ℝ)) *
        ∏ D ∈ F, (2 * Real.exp (-β * (D.card : ℝ)))) := by
  let t : ℝ := Real.exp (-β / 64)
  let a : Finset (TransverseQuotientSites Q) → ℝ := fun D =>
    quotientReferenceArrowCount Q h D
  let b : Finset (TransverseQuotientSites Q) → ℝ := fun D =>
    2 * Real.exp (2 * t * a D - β * (D.card : ℝ))
  let w : Finset (TransverseQuotientSites Q) → ℝ := fun D =>
    2 * Real.exp (-β * (D.card : ℝ))
  let c : ℝ := Real.exp (36 * t * (W.card : ℝ))
  have hb (D : Finset (TransverseQuotientSites Q)) : 0 ≤ b D := by
    positivity [b]
  have hprod : (∏ D ∈ F, quotientDefectActivity β Q h
      (D : Set (TransverseQuotientSites Q))) ≤ ENNReal.ofReal (∏ D ∈ F, b D) := by
    rw [ENNReal.ofReal_prod_of_nonneg (fun D _ => hb D)]
    apply Finset.prod_le_prod'
    intro D hD
    have hd := hallowed D hD
    have hact := hactivity D hd.1 hd.2.1
    simpa [b, a, t] using hact
  have hsplit (D : Finset (TransverseQuotientSites Q)) :
      b D = Real.exp (2 * t * a D) * w D := by
    dsimp [b, w]
    rw [sub_eq_add_neg, Real.exp_add, neg_mul]
    ring
  have htotalNat :
      (∑ D ∈ F, quotientReferenceArrowCount Q h D) ≤ 18 * W.card :=
    quotientCompatibleReferenceArrowCount_sum_le Q h W F hF hallowed
  have htotal :
      (∑ D ∈ F, (a D : ℝ)) ≤ 18 * (W.card : ℝ) := by
    dsimp [a]
    exact_mod_cast htotalNat
  have ht : 0 ≤ 2 * t := by positivity [t]
  have hexp : Real.exp (∑ D ∈ F, 2 * t * a D) ≤ c := by
    apply Real.exp_le_exp.mpr
    rw [← Finset.mul_sum]
    nlinarith [mul_le_mul_of_nonneg_left htotal ht]
  have hprodReal : (∏ D ∈ F, b D) =
      Real.exp (∑ D ∈ F, 2 * t * a D) * ∏ D ∈ F, w D := by
    simp_rw [hsplit]
    rw [Finset.prod_mul_distrib, ← Real.exp_sum]
  calc
    _ ≤ ENNReal.ofReal (∏ D ∈ F, b D) := hprod
    _ = ENNReal.ofReal
        (Real.exp (∑ D ∈ F, 2 * t * a D) * ∏ D ∈ F, w D) := by rw [hprodReal]
    _ ≤ ENNReal.ofReal (c * ∏ D ∈ F, w D) := by
      apply ENNReal.ofReal_le_ofReal
      exact mul_le_mul_of_nonneg_right hexp (Finset.prod_nonneg fun D _ => by positivity [w])

/-- The finite compatible-family gas of actual quotient activities is bounded by the source
gradient factor and the unrestricted support product (the proof of Lemma 2.15 [`lem:quotient-one-step`]). -/
theorem quotientReferenceBudget_gasBound :
    ∃ β₀ : ℝ, ∀ (β : ℝ) (Q : FiniteTransverseQuotient)
      (h : QuotientPeriodicHeight Q) (W : Finset (QuotientReferencePlaquette Q h)),
      β₀ ≤ β →
      quotientReferenceBudgetSum β Q h W ≤
        ENNReal.ofReal (Real.exp (36 * Real.exp (-β / 64) * (W.card : ℝ)) *
          ∏ D ∈ quotientReferenceBudgetSupports Q h W,
            (1 + 2 * Real.exp (-β * (D.card : ℝ)))) ∧
      quotientReferenceBudgetSum β Q h W ≤
        ENNReal.ofReal (Real.exp (36 * Real.exp (-β / 64) * (W.card : ℝ) +
          2 * ∑ D ∈ quotientReferenceBudgetSupports Q h W,
            Real.exp (-β * (D.card : ℝ)))) := by
  obtain ⟨βactivity, hactivity⟩ := quotientActivities
  refine ⟨max 320 βactivity, ?_⟩
  intro β Q h W hβ
  have hβ320 : 320 ≤ β := (le_max_left _ _).trans hβ
  have hβactivity : βactivity ≤ β := (le_max_right _ _).trans hβ
  have hactivity' (D : Finset (TransverseQuotientSites Q)) (hD : D.Nonempty)
      (hconn : ((quotientSupportGraph Q).induce (D : Set _)).Connected) :
      quotientDefectActivity β Q h (D : Set _) ≤ ENNReal.ofReal
        (2 * Real.exp (2 * Real.exp (-β / 64) *
          (quotientReferenceArrowCount Q h D : ℝ) - β * (D.card : ℝ))) :=
    hactivity β Q h D hβactivity hD hconn
  classical
  let S := quotientReferenceBudgetSupports Q h W
  let A := S.powerset.filter QuotientActualSupportsCompatible
  let t := Real.exp (-β / 64)
  let c := Real.exp (36 * t * (W.card : ℝ))
  let w : Finset (TransverseQuotientSites Q) → ℝ := fun D =>
    2 * Real.exp (-β * (D.card : ℝ))
  have hw (D : Finset (TransverseQuotientSites Q)) : 0 ≤ w D := by positivity [w]
  have hreal : (∑ F ∈ A, c * ∏ D ∈ F, w D) ≤ c * ∏ D ∈ S, (1 + w D) := by
    rw [Finset.prod_one_add, Finset.mul_sum]
    apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
    intro F hF hFA
    exact mul_nonneg (by positivity [c]) (Finset.prod_nonneg fun D _ => hw D)
  have hgas : quotientReferenceBudgetSum β Q h W ≤
      ENNReal.ofReal (c * ∏ D ∈ S, (1 + w D)) := by
    change (∑ F ∈ A, ∏ D ∈ F, quotientDefectActivity β Q h (D : Set _)) ≤ _
    calc
      (∑ F ∈ A,
          ∏ D ∈ F, quotientDefectActivity β Q h (D : Set _)) ≤
          ∑ F ∈ A,
            ENNReal.ofReal (c * ∏ D ∈ F, w D) := by
              apply Finset.sum_le_sum
              intro F hF
              have hFS : F ⊆ quotientReferenceBudgetSupports Q h W :=
                Finset.mem_powerset.mp (Finset.mem_filter.mp hF).1
              have hcompat : QuotientActualSupportsCompatible F :=
                (Finset.mem_filter.mp hF).2
              have hallowed (D : Finset (TransverseQuotientSites Q)) (hD : D ∈ F) :
                  IsQuotientReferenceBudgetSupport Q h W D :=
                (mem_quotientReferenceBudgetSupports Q h W D).mp (hFS hD) |>.2
              exact quotientReferenceFamily_bound β Q h W hactivity' F hcompat hallowed
      _ = ENNReal.ofReal (∑ F ∈ A,
            c * ∏ D ∈ F, w D) := by
              symm
              exact ENNReal.ofReal_sum_of_nonneg (fun F _ => by
                positivity [c, w])
      _ ≤ ENNReal.ofReal (c * ∏ D ∈ S, (1 + w D)) :=
        ENNReal.ofReal_le_ofReal hreal
  have hprod : (∏ D ∈ S, (1 + w D)) ≤ Real.exp (∑ D ∈ S, w D) :=
    Real.prod_one_add_le_exp_sum S (fun D => hw D)
  have hgas' : quotientReferenceBudgetSum β Q h W ≤
      ENNReal.ofReal (Real.exp (36 * t * (W.card : ℝ) +
        2 * ∑ D ∈ S, Real.exp (-β * (D.card : ℝ)))) := by
    apply hgas.trans
    apply ENNReal.ofReal_le_ofReal
    calc
      c * ∏ D ∈ S, (1 + w D) ≤ c * Real.exp (∑ D ∈ S, w D) :=
        mul_le_mul_of_nonneg_left hprod (by positivity [c])
      _ = Real.exp (36 * t * (W.card : ℝ) +
          2 * ∑ D ∈ S, Real.exp (-β * (D.card : ℝ))) := by
        rw [← Real.exp_add]
        simp [c, w, t, Finset.mul_sum]
  constructor
  · simpa [c, t, S, w] using hgas
  · simpa [t, S] using hgas'

/-- Uniform positive-budget estimate for the actual quotient activities. The constants are
independent of the finite-index subgroup and its offset homomorphism
(the proof of Lemma 2.15 [`lem:quotient-one-step`]). -/
theorem quotientReferenceBudget_positive :
    ∃ C β₀ : ℝ, 0 < C ∧ ∀ (Q : FiniteTransverseQuotient)
      (h : QuotientPeriodicHeight Q)
      (W : Finset (QuotientReferencePlaquette Q h)) (β : ℝ),
      β₀ ≤ β →
      quotientReferenceBudgetSum β Q h W ≤
        ENNReal.ofReal (Real.exp (C * Real.exp (-β / 64) * (W.card : ℝ))) := by
  obtain ⟨βg, hgas⟩ := quotientReferenceBudget_gasBound
  refine ⟨292, max βg 128, by norm_num, ?_⟩
  intro Q h W β hβ
  have hβg : βg ≤ β := (le_max_left _ _).trans hβ
  have hβ128 : 128 ≤ β := (le_max_right _ _).trans hβ
  have hgas := hgas β Q h W hβg
  have htail := quotientReferenceBudget_supportWeight_bound Q h W β hβ128
  have hexpTail : Real.exp (-β) ≤ Real.exp (-β / 64) :=
    Real.exp_le_exp.mpr (by linarith)
  have htail' := mul_le_mul_of_nonneg_left hexpTail (by norm_num : (0 : ℝ) ≤ 256)
  have htail'' := mul_le_mul_of_nonneg_right htail' (Nat.cast_nonneg W.card)
  have harg : 36 * Real.exp (-β / 64) * (W.card : ℝ) +
        2 * ∑ D ∈ quotientReferenceBudgetSupports Q h W,
          Real.exp (-β * (D.card : ℝ)) ≤
      292 * Real.exp (-β / 64) * (W.card : ℝ) := by
    have htailCast : 2 * ∑ D ∈ quotientReferenceBudgetSupports Q h W,
        Real.exp (-β * (D.card : ℝ)) ≤ 256 * Real.exp (-β) * (W.card : ℝ) := htail
    nlinarith [htailCast, htail'']
  exact hgas.2.trans (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr harg))

end TiltedIsing.Impl.Tetris

end
