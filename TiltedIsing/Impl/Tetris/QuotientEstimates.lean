-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Tetris.QuotientOneStep
public import TiltedIsing.Impl.Tetris.QuotientInjectivity

@[expose] public section

namespace TiltedIsing.Impl.Tetris

/-- Finite nonempty quotient supports contained in the chosen root set, with connected support
graph. -/
noncomputable def quotientBudgetSupports (Q : FiniteTransverseQuotient)
    (W : Finset (TransverseQuotientSites Q)) : Finset (Finset (TransverseQuotientSites Q)) := by
  classical
  exact W.powerset.filter fun D =>
    D.Nonempty ∧ ((quotientSupportGraph Q).induce (D : Set _)).Connected

@[simp] theorem mem_quotientBudgetSupports (Q : FiniteTransverseQuotient)
    (W : Finset (TransverseQuotientSites Q)) (D : Finset (TransverseQuotientSites Q)) :
    D ∈ quotientBudgetSupports Q W ↔
      D ⊆ W ∧ D.Nonempty ∧
        ((quotientSupportGraph Q).induce (D : Set _)).Connected := by
  classical
  simp [quotientBudgetSupports]

/-- The finite single-support energy sum on a generic quotient. -/
noncomputable def quotientSupportWeightSum (Q : FiniteTransverseQuotient)
    (W : Finset (TransverseQuotientSites Q)) (t : ℝ) : ℝ :=
  ∑ D ∈ quotientBudgetSupports Q W, Real.exp (-t * (D.card : ℝ))

/-- The quotient rooted-support count bounds the weighted single-polymer sum by its finite
geometric size-series (the proof of Lemma 2.15 [`lem:quotient-one-step`]).

```lean
theorem quotientSupportWeightSum_le_count (Q : FiniteTransverseQuotient)
    (W : Finset (TransverseQuotientSites Q)) (t : ℝ) :
    quotientSupportWeightSum Q W t ≤
      (W.card : ℝ) * ∑ m ∈ Finset.range W.card,
        (64 : ℝ) ^ (m + 1) * Real.exp (-t * ((m + 1 : ℕ) : ℝ))
```
* `Q` is a finite-index transverse quotient, `W` is the finite root set, and `t` is the weight
  parameter.
* The sum ranges over nonempty connected supports contained in `W`.
* The conclusion bounds their total weight by the rooted count at each support size.
-/
theorem quotientSupportWeightSum_le_count (Q : FiniteTransverseQuotient)
    (W : Finset (TransverseQuotientSites Q)) (t : ℝ) :
    quotientSupportWeightSum Q W t ≤
      (W.card : ℝ) * ∑ m ∈ Finset.range W.card,
        (64 : ℝ) ^ (m + 1) * Real.exp (-t * ((m + 1 : ℕ) : ℝ)) := by
  classical
  let S := quotientBudgetSupports Q W
  have hmaps (D : Finset (TransverseQuotientSites Q)) (hD : D ∈ S) :
      D.card - 1 ∈ Finset.range W.card := by
    have hmem := (mem_quotientBudgetSupports Q W D).mp hD
    have hcard := Finset.card_le_card hmem.1
    have hpos := Finset.card_pos.mpr hmem.2.1
    exact Finset.mem_range.mpr (by omega)
  have hgroup := Finset.sum_fiberwise_of_maps_to hmaps
    (fun D : Finset (TransverseQuotientSites Q) =>
      Real.exp (-t * (D.card : ℝ)))
  rw [quotientSupportWeightSum, ← hgroup]
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro m hm
  let A := S.filter fun D => D.card - 1 = m
  have hsub : (↑A : Set (Finset (TransverseQuotientSites Q))) ⊆
      quotientAllowedDefectSupports Q W (m + 1) := by
    intro D hD
    have hfilter := Finset.mem_filter.mp hD
    have hsupport := (mem_quotientBudgetSupports Q W D).mp hfilter.1
    have hpos := Finset.card_pos.mpr hsupport.2.1
    have hsize : D.card = m + 1 := by omega
    exact ⟨hsize, hsupport.2.1, hsupport.2.2,
      fun v hv => hsupport.1 hv⟩
  have hfinite : (quotientAllowedDefectSupports Q W (m + 1)).Finite := by
    apply W.powerset.finite_toSet.subset
    intro D hD
    rcases hD with ⟨_, _, _, hroot⟩
    exact Finset.mem_powerset.mpr hroot
  have hcard := Set.ncard_le_ncard hsub hfinite
  rw [Set.ncard_coe_finset] at hcard
  have hcardReal : (A.card : ℝ) ≤ (W.card : ℝ) * (64 : ℝ) ^ (m + 1) := by
    exact_mod_cast hcard.trans (quotientSupportCount Q W (m + 1))
  have hsum : (∑ D ∈ A, Real.exp (-t * (D.card : ℝ))) =
      (A.card : ℝ) * Real.exp (-t * ((m + 1 : ℕ) : ℝ)) := by
    have hterm (D : Finset (TransverseQuotientSites Q)) (hD : D ∈ A) :
        Real.exp (-t * (D.card : ℝ)) =
          Real.exp (-t * ((m + 1 : ℕ) : ℝ)) := by
      have heq := (Finset.mem_filter.mp hD).2
      have hsupport := (mem_quotientBudgetSupports Q W D).mp
        (Finset.mem_filter.mp hD).1
      have hpos := Finset.card_pos.mpr hsupport.2.1
      have hsize : D.card = m + 1 := by omega
      rw [hsize]
    rw [Finset.sum_congr rfl hterm]
    simp
  calc
    (∑ D ∈ A, Real.exp (-t * (D.card : ℝ))) =
        (A.card : ℝ) * Real.exp (-t * ((m + 1 : ℕ) : ℝ)) := hsum
    _ ≤ (W.card : ℝ) * (64 : ℝ) ^ (m + 1) *
        Real.exp (-t * ((m + 1 : ℕ) : ℝ)) :=
      mul_le_mul_of_nonneg_right hcardReal (Real.exp_nonneg _)
    _ = (W.card : ℝ) * ((64 : ℝ) ^ (m + 1) *
        Real.exp (-t * ((m + 1 : ℕ) : ℝ))) := by ring

/-- The quotient exact excess contains at least two units for each supported transverse class.
The lower bound is the local dot-first estimate transferred through the quotient lift; the
direction-labelled arrow excess is nonnegative. (the proof of Lemma 2.15 [`lem:quotient-one-step`].) -/
theorem quotientPreimageExcessOn_ge_two_card {Q : FiniteTransverseQuotient}
    {h : QuotientPeriodicHeight Q} {σ : Cube → Bool}
    (D : Finset (TransverseQuotientSites Q))
    (hmod : IsQuotientModification Q σ h (D : Set (TransverseQuotientSites Q))) :
    2 * D.card ≤ quotientPreimageExcessOn Q σ (D : Set (TransverseQuotientSites Q)) := by
  classical
  letI : Finite (TransverseQuotientSites Q) := transverseQuotientSites_finite Q
  letI : Fintype (TransverseQuotientSites Q) := Fintype.ofFinite _
  let f : TransverseQuotientSites Q → ℕ := fun v =>
    dots σ (quotientSiteRepresentative Q v) - 1
  have hadm : AdmissibleOneStep σ := quotientModification_admissible hmod
  have hpre : IsAdmissiblePreimage σ h.1 := ⟨hadm, hmod.2.2.1⟩
  have hT : T3EqHeight σ h.1 := by
    have hEq := (admissiblePreimage_iff_tetris_eq σ h.1).mp hpre
    intro x k
    have hp := congrFun hEq.2 (x.1, x.2, k)
    simpa [sosSpin] using hp
  have hlocal (v : TransverseQuotientSites Q) (hv : v ∈ D) : 2 ≤ f v := by
    have hdiff : quotientSiteRepresentative Q v ∈ PlaneDiffSupport σ h.1 := by
      rw [hmod.2.2.2]
      change QuotientAddGroup.mk (quotientSiteRepresentative Q v) ∈ D
      rw [quotientSiteRepresentative_spec Q v]
      exact hv
    have hneq : dots σ (quotientSiteRepresentative Q v) ≠ 1 := by
      intro hdot
      have hgraph := (dots_eq_one_iff_sosGraph_of_T3 σ hadm h.1 hT
        (quotientSiteRepresentative Q v)).mp hdot
      exact hdiff hgraph
    have hodd := dots_odd σ hadm (quotientSiteRepresentative Q v)
    have hthree : 3 ≤ dots σ (quotientSiteRepresentative Q v) := by
      rcases hodd with ⟨k, hk⟩
      have hkneq : 2 * k + 1 ≠ 1 := by
        intro heq
        apply hneq
        omega
      rw [hk]
      omega
    dsimp [f]
    omega
  letI : DecidablePred (fun v : TransverseQuotientSites Q =>
      v ∈ (D : Set (TransverseQuotientSites Q))) := fun v => Classical.propDecidable _
  have hcardSum : 2 * D.card = ∑ v : TransverseQuotientSites Q,
      (if v ∈ (D : Set (TransverseQuotientSites Q)) then (2 : ℕ) else 0) := by
    simp [Finset.sum_ite_mem, Nat.mul_comm]
  have hdotSum : (∑ v : TransverseQuotientSites Q,
      (if v ∈ (D : Set (TransverseQuotientSites Q)) then (2 : ℕ) else 0)) ≤
      ∑ v : TransverseQuotientSites Q,
        (if v ∈ (D : Set (TransverseQuotientSites Q)) then f v else 0) := by
    apply Finset.sum_le_sum
    intro v hv
    by_cases hvD : v ∈ (D : Set (TransverseQuotientSites Q))
    · simp [hvD, hlocal v hvD]
    · simp [hvD]
  have hdotTotal : 2 * D.card ≤ ∑ v : TransverseQuotientSites Q,
      (if v ∈ (D : Set (TransverseQuotientSites Q)) then
        dots σ (quotientSiteRepresentative Q v) - 1 else 0) := by
    calc
      2 * D.card = ∑ v : TransverseQuotientSites Q,
          (if v ∈ (D : Set (TransverseQuotientSites Q)) then (2 : ℕ) else 0) :=
        hcardSum
      _ ≤ ∑ v : TransverseQuotientSites Q,
          (if v ∈ (D : Set (TransverseQuotientSites Q)) then f v else 0) := hdotSum
      _ = _ := by rfl
  unfold quotientPreimageExcessOn
  exact le_trans hdotTotal (Nat.le_add_right
    (∑ v : TransverseQuotientSites Q,
      if v ∈ (D : Set (TransverseQuotientSites Q)) then
        dots σ (quotientSiteRepresentative Q v) - 1 else 0)
    (2 * (∑ e : QuotientEdgeOrbit Q,
      if quotientEdgeTouchesSupport (D : Set (TransverseQuotientSites Q)) e then
        arrMin σ (quotientEdgeLift Q e) else 0)))

end TiltedIsing.Impl.Tetris

end
