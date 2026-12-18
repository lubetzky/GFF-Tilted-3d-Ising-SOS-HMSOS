-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Sos.InnerGasEnergy
public import TiltedIsing.Impl.Tetris.QuotientEstimatesNode

@[expose] public section

namespace TiltedIsing.Impl.Sos

open TiltedIsing.Impl.Tetris

/-- A quotient defect of the inner SOS gas: the one-step preimage has exactly support `D` and
retains the transverse monotonicity of the SOS surface.
The coordinate swap identifies this condition with monotonicity in direction one. -/
abbrev SosInnerDefectPreimages (Q : FiniteTransverseQuotient)
    (h : QuotientPeriodicHeight Q) (D : Set (TransverseQuotientSites Q)) :=
  {s : {q : QuotientOneStepFiber Q h // quotientFiberDefectSupport Q h q = D} //
    AntitoneIn 1 s.1.1}

/-- The activity `z_{t,H}^{(2)}(D)`: sum the actual excess Boltzmann weights over precisely the
quotient defects that are monotone in the original `x₃` sorting direction. -/
noncomputable def sosInnerDefectActivity (t : ℝ) (Q : FiniteTransverseQuotient)
    (h : QuotientPeriodicHeight Q) (D : Set (TransverseQuotientSites Q)) : ENNReal :=
  ∑' s : SosInnerDefectPreimages Q h D,
    ENNReal.ofReal (quotientFiberBoltzmannWeight t Q h s.1.1)

/-- The SOS activity is bounded by the activity summing over all one-step quotient defects of the
same support. -/
theorem sosInnerDefectActivity_le_quotient (t : ℝ) (Q : FiniteTransverseQuotient)
    (h : QuotientPeriodicHeight Q) (D : Set (TransverseQuotientSites Q)) :
    sosInnerDefectActivity t Q h D ≤ quotientDefectActivity t Q h D := by
  classical
  let A := {q : QuotientOneStepFiber Q h // quotientFiberDefectSupport Q h q = D}
  let P : A → Prop := fun q => AntitoneIn 1 q.1.1
  let f : A → ENNReal := fun q => ENNReal.ofReal (quotientFiberBoltzmannWeight t Q h q.1)
  let S : Set A := {q | P q}
  rw [quotientDefectActivity]
  change (∑' s : S, f s.1) ≤ ∑' q : A, f q
  rw [tsum_subtype S f]
  apply ENNReal.tsum_le_tsum
  intro q
  by_cases hP : P q <;> simp [S, P, f, hP]

/-- The generic quotient correct-count and activity estimates apply to the restricted SOS
defects, since the x₃ monotonicity is a predicate on candidates and therefore only removes
preimages. -/
theorem sosInnerDefect_activity_bound_from_quotient :
    ∃ t₀ : ℝ, ∀ (t : ℝ) (Q : FiniteTransverseQuotient)
      (h : QuotientPeriodicHeight Q) (D : Finset (TransverseQuotientSites Q)),
      t₀ ≤ t →
      sosInnerDefectActivity t Q h (D : Set (TransverseQuotientSites Q)) ≤
        ENNReal.ofReal
          (2 * Real.exp (2 * Real.exp (-t / 64) *
            (quotientReferenceArrowCount Q h D : ℝ) - t * (D.card : ℝ))) := by
  obtain ⟨_, _, _, ⟨t₀, hactivity⟩, _⟩ := quotientOneStep_estimates_node
  refine ⟨t₀, ?_⟩
  intro t Q h D ht
  exact (sosInnerDefectActivity_le_quotient t Q h (D : Set _)).trans
    (hactivity t Q h D ht)

/-- Fixed-support fixed-excess inner SOS defects, a subset of the corresponding preimage
fiber. -/
abbrev SosInnerDefectPreimagesAtExcess (Q : FiniteTransverseQuotient)
    (h : QuotientPeriodicHeight Q) (D : Finset (TransverseQuotientSites Q)) (E : ℕ) :=
  {s : QuotientDefectPreimages Q h (D : Set (TransverseQuotientSites Q)) E //
    AntitoneIn 1 s.1.1}

/-- The source correct-count bound holds for the monotone SOS defects, by restricting the larger
quotient defect fiber. -/
theorem sosInnerDefect_correctCount (Q : FiniteTransverseQuotient)
    (h : QuotientPeriodicHeight Q) (D : Finset (TransverseQuotientSites Q))
    (E : ℕ) (hE : 2 * D.card ≤ E) :
    Nat.card (SosInnerDefectPreimagesAtExcess Q h D E) ≤
      2 ^ (64 * E) * Nat.choose
        (2 * quotientReferenceArrowCount Q h D + 16 * E) (16 * E) := by
  classical
  let P := QuotientDefectPreimages Q h (D : Set (TransverseQuotientSites Q)) E
  letI : Finite P := quotientDefectPreimages_finite Q h D E
  have hinj : Function.Injective
      (fun s : SosInnerDefectPreimagesAtExcess Q h D E => s.1) := by
    intro s t hst
    exact Subtype.ext hst
  have hcard : Nat.card (SosInnerDefectPreimagesAtExcess Q h D E) ≤ Nat.card P :=
    Nat.card_le_card_of_injective (fun s => s.1) hinj
  have hcount := quotientPreimageCount_le Q h D E hE
  calc
    Nat.card (SosInnerDefectPreimagesAtExcess Q h D E) ≤ Nat.card P := hcard
    _ ≤ 2 ^ (53 * E) * Nat.choose
        (2 * quotientReferenceArrowCount Q h D + 16 * E) (16 * E) := hcount
    _ ≤ 2 ^ (64 * E) * Nat.choose
        (2 * quotientReferenceArrowCount Q h D + 16 * E) (16 * E) := by
          apply Nat.mul_le_mul_right
          exact Nat.pow_le_pow_right (by norm_num) (by omega)

/-- The exact quotient excess of a fixed-support preimage is even: every supported column has an
odd number of dots, and the arrow contribution is twice the minimum opposite-arrow count
(Proposition 2.12 [`prop:correct-count`]; the proof of Proposition 2.12 [`prop:correct-count`]). -/
theorem quotientDefectPreimage_excess_even (Q : FiniteTransverseQuotient)
    (h : QuotientPeriodicHeight Q) (D : Finset (TransverseQuotientSites Q))
    (E : ℕ) (s : QuotientDefectPreimages Q h (D : Set (TransverseQuotientSites Q)) E) :
    Even E := by
  classical
  let q := s.1
  letI : Finite (TransverseQuotientSites Q) := transverseQuotientSites_finite Q
  letI : Fintype (TransverseQuotientSites Q) := Fintype.ofFinite _
  let halfDot (v : TransverseQuotientSites Q) : ℕ :=
    (dots q.1 (quotientSiteRepresentative Q v) - 1) / 2
  have hdotHalf (v : TransverseQuotientSites Q) :
      dots q.1 (quotientSiteRepresentative Q v) - 1 = 2 * halfDot v := by
    have hodd := dots_odd q.1 (quotientFiber_admissibleOneStep Q h q)
      (quotientSiteRepresentative Q v)
    rcases hodd with ⟨k, hk⟩
    dsimp [halfDot]
    rw [hk]
    have hsub : (2 * k + 1) - 1 = 2 * k := by omega
    rw [hsub]
    have hdiv : (2 * k) / 2 = k := by omega
    rw [hdiv]
  have hdotSum :
      (∑ v : TransverseQuotientSites Q,
        if v ∈ quotientFiberDefectSupport Q h q then
          dots q.1 (quotientSiteRepresentative Q v) - 1 else 0) =
        2 * (∑ v : TransverseQuotientSites Q,
          if v ∈ quotientFiberDefectSupport Q h q then halfDot v else 0) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro v _
    by_cases hv : v ∈ quotientFiberDefectSupport Q h q
    · simp [hv, hdotHalf]
    · simp [hv]
  have hdouble : quotientFiberExcess Q h q =
      2 * ((∑ v : TransverseQuotientSites Q,
            if v ∈ quotientFiberDefectSupport Q h q then halfDot v else 0) +
        ∑ e : QuotientEdgeOrbit Q,
          if quotientEdgeTouchesSupport (quotientFiberDefectSupport Q h q) e then
            arrMin q.1 (quotientEdgeLift Q e) else 0) := by
    unfold quotientFiberExcess quotientPreimageExcessOn
    rw [hdotSum]
    ring
  refine ⟨(∑ v : TransverseQuotientSites Q,
        if v ∈ quotientFiberDefectSupport Q h q then halfDot v else 0) +
      ∑ e : QuotientEdgeOrbit Q,
        if quotientEdgeTouchesSupport (quotientFiberDefectSupport Q h q) e then
          arrMin q.1 (quotientEdgeLift Q e) else 0, ?_⟩
  rw [← s.2.2, hdouble]
  ring

/-- Odd excess fibers are empty, so the fixed-support correct count vanishes at every odd `E`
(Proposition 2.12 [`prop:correct-count`]). -/
theorem sosInnerDefect_correctCount_zero_of_odd (Q : FiniteTransverseQuotient)
    (h : QuotientPeriodicHeight Q) (D : Finset (TransverseQuotientSites Q))
    (E : ℕ) (hE : Odd E) :
    Nat.card (SosInnerDefectPreimagesAtExcess Q h D E) = 0 := by
  classical
  haveI : IsEmpty (SosInnerDefectPreimagesAtExcess Q h D E) := ⟨fun s => by
    obtain ⟨k, hk⟩ := quotientDefectPreimage_excess_even Q h D E s.1
    obtain ⟨l, hl⟩ := hE
    omega⟩
  simp

/-- The complete correct-count statement for the SOS-restricted defects, including both zero
cases and the source multiplicity bound (Proposition 2.12 [`prop:correct-count`]). -/
theorem sosInnerDefect_correctCount_full (Q : FiniteTransverseQuotient)
    (h : QuotientPeriodicHeight Q) (D : Finset (TransverseQuotientSites Q))
    (hDne : D.Nonempty) (hDconn : ((quotientSupportGraph Q).induce
      (D : Set (TransverseQuotientSites Q))).Connected) :
    (∀ E : ℕ, 2 * D.card ≤ E →
      Nat.card (SosInnerDefectPreimagesAtExcess Q h D E) ≤
        2 ^ (64 * E) * Nat.choose
          (2 * quotientReferenceArrowCount Q h D + 16 * E) (16 * E)) ∧
    ∀ E : ℕ, Odd E ∨ E < 2 * D.card →
      Nat.card (SosInnerDefectPreimagesAtExcess Q h D E) = 0 := by
  refine ⟨fun E hE => sosInnerDefect_correctCount Q h D E hE, ?_⟩
  intro E hbad
  rcases hbad with hodd | hsmall
  · exact sosInnerDefect_correctCount_zero_of_odd Q h D E hodd
  · classical
    haveI : IsEmpty (SosInnerDefectPreimagesAtExcess Q h D E) := ⟨fun s => by
      have hs := quotientFiberExcess_ge_two_card Q h s.1.1
      have hsupport : quotientFiberDefectSupportFinset Q h s.1.1 = D := by
        apply Finset.coe_injective
        simpa [quotientFiberDefectSupportFinset] using s.1.2.1
      rw [hsupport, s.1.2.2] at hs
      omega⟩
    simp

/-- The SOS-restricted compatible-family gas in a finite set of quotient reference plaquettes.
Its supports are precisely the nonempty connected supports whose required reference dots and
arrows lie in the specified window. -/
noncomputable def sosInnerReferenceBudgetSum (t : ℝ) (Q : FiniteTransverseQuotient)
    (h : QuotientPeriodicHeight Q)
    (W : Finset (QuotientReferencePlaquette Q h)) : ENNReal := by
  classical
  let S := quotientReferenceBudgetSupports Q h W
  let A := S.powerset.filter QuotientActualSupportsCompatible
  exact ∑ F ∈ A, ∏ D ∈ F, sosInnerDefectActivity t Q h (D : Set _)

/-- Restricting each defect activity to SOS defects can only decrease the compatible-family gas.
-/
theorem sosInnerReferenceBudgetSum_le_quotient (t : ℝ) (Q : FiniteTransverseQuotient)
    (h : QuotientPeriodicHeight Q)
    (W : Finset (QuotientReferencePlaquette Q h)) :
    sosInnerReferenceBudgetSum t Q h W ≤ quotientReferenceBudgetSum t Q h W := by
  classical
  unfold sosInnerReferenceBudgetSum quotientReferenceBudgetSum
  apply Finset.sum_le_sum
  intro F hF
  apply Finset.prod_le_prod'
  intro D hD
  exact sosInnerDefectActivity_le_quotient t Q h (D : Set _)

/-- The restricted inner-gas sum obeys the positive-budget estimate, with constants
independent of the finite-index quotient and period offsets. -/
theorem sosInnerReferenceBudget_positive :
    ∃ C t₀ : ℝ, 0 < C ∧ ∀ (t : ℝ) (Q : FiniteTransverseQuotient)
      (h : QuotientPeriodicHeight Q)
      (W : Finset (QuotientReferencePlaquette Q h)),
      t₀ ≤ t →
      sosInnerReferenceBudgetSum t Q h W ≤
        ENNReal.ofReal (Real.exp (C * Real.exp (-t / 64) * (W.card : ℝ))) := by
  obtain ⟨C, t₀, hC, hbudget⟩ := quotientReferenceBudget_positive
  refine ⟨C, t₀, hC, ?_⟩
  intro t Q h W ht
  exact (sosInnerReferenceBudgetSum_le_quotient t Q h W).trans
    (hbudget Q h W t ht)

end TiltedIsing.Impl.Sos

end

/-!
## Lemma 3.15 [`lem:sos-inner-gas`]

Lean declaration, verbatim:

```lean
noncomputable def sosInnerDefectActivity (t : ℝ) (Q : FiniteTransverseQuotient)
    (h : QuotientPeriodicHeight Q) (D : Set (TransverseQuotientSites Q)) : ENNReal :=
  ∑' s : SosInnerDefectPreimages Q h D,
    ENNReal.ofReal (quotientFiberBoltzmannWeight t Q h s.1.1)
```

* HMSOS reference: `Q` and `h` are the finite transverse quotient and periodic reference height.
* Temperature and support: `t` and `D` are explicit arguments; the source uses the definition on
  nonempty connected transverse supports, while this same formula is defined for every set `D`.
* SOS defect restriction: `SosInnerDefectPreimages Q h D` requires support exactly `D` and
  monotonicity in the original `x₃` direction.
* Boltzmann activity: each summand is the actual `e^(−t E₂)` weight encoded by
  `quotientFiberBoltzmannWeight`.
* The sum ranges over precisely the SOS defects of the inner gas; no auxiliary value is assigned
  outside the source support family.
-/
