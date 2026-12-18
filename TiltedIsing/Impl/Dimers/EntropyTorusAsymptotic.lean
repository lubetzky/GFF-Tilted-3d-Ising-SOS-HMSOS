-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Dimers.EntropyTorusFinite
public import TiltedIsing.External.Defs.HexCoord
public import TiltedIsing.External.Defs.LiquidHoneycombWeights
public import TiltedIsing.External.Defs.PlaneOrientationWeight
import Mathlib.Tactic

/-!
# Conditional filling probabilities and torus block estimates

The finite conditional probability is written as an event ratio for the frozen torus PMF
(the proof of Lemma 5.3 [`lem:entropy-patch`] and the entropy route of the free-liquid entropy–pressure input).
-/

@[expose] public section

namespace TiltedIsing.Impl.Dimers

open TiltedIsing.Impl.Lozenge TiltedIsing.Impl.RG
open scoped BigOperators

/-- PMF mass of the event that the exterior and block orientation records take the specified
values. -/
@[expose] noncomputable def squareTorusBlockPMFEventMass (n : ℕ)
    (w : LiquidHoneycombWeights)
    (B : Finset (HexCoord ⧸ squareHoneycombPeriod n))
    (ξ : {q : HexCoord ⧸ squareHoneycombPeriod n // q ∉ B} → Fin 3)
    (η : B → Fin 3) : ℝ := by
  classical
  letI := squareTorusOrientationMatchingFintype n
  exact ∑ M : SquareTorusOrientationMatching n,
    if squareTorusMatchingExteriorRecord B M = ξ ∧
        squareTorusBlackRecord B M = η
    then squareTorusMatchingRealMass n w M else 0

/-- PMF mass of an exterior-record event. -/
@[expose] noncomputable def squareTorusExteriorPMFEventMass (n : ℕ)
    (w : LiquidHoneycombWeights)
    (B : Finset (HexCoord ⧸ squareHoneycombPeriod n))
    (ξ : {q : HexCoord ⧸ squareHoneycombPeriod n // q ∉ B} → Fin 3) : ℝ := by
  classical
  letI := squareTorusOrientationMatchingFintype n
  exact ∑ M : SquareTorusOrientationMatching n,
    if squareTorusMatchingExteriorRecord B M = ξ
    then squareTorusMatchingRealMass n w M else 0

/-- The exterior factor in the Boltzmann weight of a glued orientation assignment. -/
@[expose] noncomputable def squareTorusExteriorWeightFactor {n : ℕ}
    (w : LiquidHoneycombWeights)
    (B : Finset (HexCoord ⧸ squareHoneycombPeriod n))
    (ξ : {q : HexCoord ⧸ squareHoneycombPeriod n // q ∉ B} → Fin 3) : ℝ :=
  ∏ q ∈ (Finset.univ : Finset (HexCoord ⧸ squareHoneycombPeriod n)).filter
      (fun q => q ∉ B),
    planeOrientationWeight w
      (if hq : q ∉ B then ξ ⟨q, hq⟩ else 0)

theorem squareTorusGlueBlockProduct_eq {n : ℕ}
    (w : LiquidHoneycombWeights)
    (B : Finset (HexCoord ⧸ squareHoneycombPeriod n))
    (ξ : {q : HexCoord ⧸ squareHoneycombPeriod n // q ∉ B} → Fin 3)
    (η : B → Fin 3) :
    (∏ q ∈ (Finset.univ : Finset (HexCoord ⧸ squareHoneycombPeriod n))
        with q ∈ B,
      planeOrientationWeight w (squareTorusGlueBlackAssignment B η ξ q)) =
      ∏ q : B, planeOrientationWeight w (η q) := by
  classical
  let ηext : HexCoord ⧸ squareHoneycombPeriod n → Fin 3 :=
    fun q => if hq : q ∈ B then η ⟨q, hq⟩ else 0
  have hbase :
      (∏ q ∈ (Finset.univ : Finset (HexCoord ⧸ squareHoneycombPeriod n))
          with q ∈ B,
        planeOrientationWeight w (squareTorusGlueBlackAssignment B η ξ q)) =
        ∏ q ∈ B, planeOrientationWeight w (ηext q) := by
    have hfilter :
        (Finset.univ : Finset (HexCoord ⧸ squareHoneycombPeriod n)).filter
            (fun q => q ∈ B) = B := by
      ext q
      simp
    rw [show (∏ q ∈ (Finset.univ : Finset
        (HexCoord ⧸ squareHoneycombPeriod n)) with q ∈ B,
        planeOrientationWeight w (squareTorusGlueBlackAssignment B η ξ q)) =
          ∏ q ∈ (Finset.univ : Finset
            (HexCoord ⧸ squareHoneycombPeriod n)).filter
            (fun q => q ∈ B),
            planeOrientationWeight w (squareTorusGlueBlackAssignment B η ξ q) by rfl]
    rw [hfilter]
    apply Finset.prod_congr
    · rfl
    · intro q hq
      simp [ηext, squareTorusGlueBlackAssignment, hq]
  rw [hbase]
  calc
    (∏ q ∈ B, planeOrientationWeight w (ηext q)) =
        ∏ q : B, planeOrientationWeight w (η q) := by
      calc
        (∏ q ∈ B, planeOrientationWeight w (ηext q)) =
            ∏ q ∈ B.attach, planeOrientationWeight w (ηext q) := by
          rw [← Finset.prod_attach]
        _ = ∏ q : B, planeOrientationWeight w (η q) := by
          rw [← Finset.prod_coe_sort_eq_attach]
          apply Finset.prod_congr rfl
          intro q hq
          simp [ηext]

theorem squareTorusGlueExteriorProduct_eq {n : ℕ}
    (w : LiquidHoneycombWeights)
    (B : Finset (HexCoord ⧸ squareHoneycombPeriod n))
    (ξ : {q : HexCoord ⧸ squareHoneycombPeriod n // q ∉ B} → Fin 3)
    (η : B → Fin 3) :
    (∏ q ∈ (Finset.univ : Finset (HexCoord ⧸ squareHoneycombPeriod n))
        with ¬q ∈ B,
      planeOrientationWeight w (squareTorusGlueBlackAssignment B η ξ q)) =
      squareTorusExteriorWeightFactor w B ξ := by
  classical
  unfold squareTorusExteriorWeightFactor
  apply Finset.prod_congr rfl
  intro q hq
  have hnot : q ∉ B := (Finset.mem_filter.mp hq).2
  simp [squareTorusGlueBlackAssignment, hnot]

/-- The weight of a compatible glued matching factors into its block and exterior products. -/
theorem squareTorusMatchingWeight_glueFactor {n : ℕ}
    (w : LiquidHoneycombWeights)
    (B : Finset (HexCoord ⧸ squareHoneycombPeriod n))
    (ξ : {q : HexCoord ⧸ squareHoneycombPeriod n // q ∉ B} → Fin 3)
    (η : B → Fin 3)
    (hinj : Function.Injective
      (squareTorusBlackToWhite n (squareTorusGlueBlackAssignment B η ξ))) :
    squareTorusMatchingWeight w
        (squareTorusMatchingOfBlackAssignment n
          (squareTorusGlueBlackAssignment B η ξ) hinj) =
      (∏ q : B, planeOrientationWeight w (η q)) *
        squareTorusExteriorWeightFactor w B ξ := by
  classical
  let o := squareTorusGlueBlackAssignment B η ξ
  let M₀ := squareTorusMatchingOfBlackAssignment n o hinj
  have hM₀ : (fun q : HexCoord ⧸ squareHoneycombPeriod n => M₀.val (q, true)) = o := by
    have h := (squareTorusMatchingBlackAssignmentEquiv n).right_inv ⟨o, hinj⟩
    exact congrArg Subtype.val h
  have hfull : squareTorusMatchingWeight w M₀ =
      ∏ q : HexCoord ⧸ squareHoneycombPeriod n,
        planeOrientationWeight w (o q) := by
    unfold squareTorusMatchingWeight
    exact congrArg (fun f : HexCoord ⧸ squareHoneycombPeriod n → Fin 3 =>
      ∏ q : HexCoord ⧸ squareHoneycombPeriod n, planeOrientationWeight w (f q)) hM₀
  have hsplit := Finset.prod_filter_mul_prod_filter_not
    (s := (Finset.univ : Finset (HexCoord ⧸ squareHoneycombPeriod n)))
    (p := fun q => q ∈ B) (f := fun q => planeOrientationWeight w (o q))
  have hin := squareTorusGlueBlockProduct_eq w B ξ η
  have hout := squareTorusGlueExteriorProduct_eq w B ξ η
  exact hfull.trans (hsplit.symm.trans (by rw [hin, hout]))

/-- For any exterior assignment and block filling, the corresponding PMF event mass is the
common exterior factor times the normalized compatible-filling weight. -/
theorem squareTorusBlockPMFEventMass_eq_factor_mul_filling (n : ℕ)
    (w : LiquidHoneycombWeights)
    (B : Finset (HexCoord ⧸ squareHoneycombPeriod n))
    (ξ : {q : HexCoord ⧸ squareHoneycombPeriod n // q ∉ B} → Fin 3)
    (η : B → Fin 3) :
    squareTorusBlockPMFEventMass n w B ξ η =
      (squareTorusExteriorWeightFactor w B ξ /
        squareTorusPartitionFunction n w) * squareTorusBlockFillingWeight w B ξ η := by
  classical
  letI := squareTorusOrientationMatchingFintype n
  let o := squareTorusGlueBlackAssignment B η ξ
  have hevent (M : SquareTorusOrientationMatching n) :
      (squareTorusMatchingExteriorRecord B M = ξ ∧
        squareTorusBlackRecord B M = η) ↔
      (fun q : HexCoord ⧸ squareHoneycombPeriod n => M.val (q, true)) = o := by
    constructor
    · rintro ⟨hext, hblock⟩
      funext q
      by_cases hq : q ∈ B
      · have h := congrFun hblock ⟨q, hq⟩
        simpa [o, squareTorusGlueBlackAssignment, squareTorusBlackRecord, hq] using h
      · have h := congrFun hext ⟨q, hq⟩
        simpa [o, squareTorusGlueBlackAssignment,
          squareTorusMatchingExteriorRecord, hq] using h
    · intro h
      constructor
      · funext q
        have hq : q.1 ∉ B := q.2
        have h' := congrFun h q.1
        simpa [o, squareTorusGlueBlackAssignment,
          squareTorusMatchingExteriorRecord, hq] using h'
      · funext q
        have h' := congrFun h q.1
        simpa [o, squareTorusGlueBlackAssignment, squareTorusBlackRecord, q.2] using h'
  by_cases hinj : Function.Injective (squareTorusBlackToWhite n o)
  · let M₀ := squareTorusMatchingOfBlackAssignment n o hinj
    have hM₀ : (fun q : HexCoord ⧸ squareHoneycombPeriod n => M₀.val (q, true)) = o := by
      have h := (squareTorusMatchingBlackAssignmentEquiv n).right_inv ⟨o, hinj⟩
      exact congrArg Subtype.val h
    have hsum : squareTorusBlockPMFEventMass n w B ξ η =
        squareTorusMatchingRealMass n w M₀ := by
      unfold squareTorusBlockPMFEventMass
      rw [Finset.sum_eq_single M₀]
      · simp [hevent, hM₀]
      · intro M hM hne
        have hnot : ¬(squareTorusMatchingExteriorRecord B M = ξ ∧
            squareTorusBlackRecord B M = η) := by
          intro he
          have hblack := (hevent M).mp he
          have hmatch : M = M₀ := by
            apply squareTorusOrientationMatching_ext_black n M M₀
            intro q
            calc
              M.val (q, true) = o q := congrFun hblack q
              _ = M₀.val (q, true) := (congrFun hM₀ q).symm
          exact hne hmatch
        simp [hnot]
      · simp
    rw [hsum]
    change ((freeSquareTorusPMF n w) M₀).toReal = _
    rw [freeSquareTorusPMF_toReal_eq_weight_div]
    have hweight : squareTorusMatchingWeight w M₀ =
        (∏ q : B, planeOrientationWeight w (η q)) *
          squareTorusExteriorWeightFactor w B ξ := by
      simpa [M₀, o] using squareTorusMatchingWeight_glueFactor w B ξ η hinj
    rw [hweight]
    unfold squareTorusBlockFillingWeight
    rw [if_pos hinj]
    ring
  · have hzero : ∀ M : SquareTorusOrientationMatching n,
        ¬(squareTorusMatchingExteriorRecord B M = ξ ∧
          squareTorusBlackRecord B M = η) := by
      intro M he
      have hblack := (hevent M).mp he
      apply hinj
      intro q r hqr
      have hM := squareTorusBlackToWhite_injective n M
      apply hM
      simpa [hblack] using hqr
    have hfill : squareTorusBlockFillingWeight w B ξ η = 0 := by
      unfold squareTorusBlockFillingWeight
      rw [if_neg hinj]
    have heventMass : squareTorusBlockPMFEventMass n w B ξ η = 0 := by
      unfold squareTorusBlockPMFEventMass
      apply Finset.sum_eq_zero
      intro M hM
      simp [hzero M]
    rw [heventMass, hfill]
    simp

/-- Summing the joint block/exterior PMF events over all block records gives the exterior
PMF event mass. -/
theorem sum_squareTorusBlockPMFEventMass_eq_exterior (n : ℕ)
    (w : LiquidHoneycombWeights)
    (B : Finset (HexCoord ⧸ squareHoneycombPeriod n))
    (ξ : {q : HexCoord ⧸ squareHoneycombPeriod n // q ∉ B} → Fin 3) :
    (∑ η : B → Fin 3, squareTorusBlockPMFEventMass n w B ξ η) =
      squareTorusExteriorPMFEventMass n w B ξ := by
  classical
  letI := squareTorusOrientationMatchingFintype n
  unfold squareTorusBlockPMFEventMass squareTorusExteriorPMFEventMass
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro M hM
  have hinner :
      (∑ η : B → Fin 3,
        if squareTorusMatchingExteriorRecord B M = ξ ∧
          squareTorusBlackRecord B M = η
        then squareTorusMatchingRealMass n w M else 0) =
        if squareTorusMatchingExteriorRecord B M = ξ
        then squareTorusMatchingRealMass n w M else 0 := by
    by_cases hext : squareTorusMatchingExteriorRecord B M = ξ
    · simp only [hext, true_and]
      rw [Finset.sum_eq_single (squareTorusBlackRecord B M)]
      · simp
      · intro η hη hne
        have hne' : squareTorusBlackRecord B M ≠ η := fun h => hne h.symm
        simp [hne']
      · simp
    · simp [hext]
  exact hinner

/-- The normalized filling law is exactly the conditional probability under the frozen torus
PMF, written as the ratio of the corresponding event masses. -/
theorem squareTorusBlockConditionalFillingProbability_eq_PMF_event_ratio {n : ℕ}
    (w : LiquidHoneycombWeights)
    (B : Finset (HexCoord ⧸ squareHoneycombPeriod n))
    (M : SquareTorusOrientationMatching n) (η : B → Fin 3) :
    squareTorusBlockConditionalFillingProbability w B
        (squareTorusMatchingExteriorRecord B M) η =
      squareTorusBlockPMFEventMass n w B
          (squareTorusMatchingExteriorRecord B M) η /
        squareTorusExteriorPMFEventMass n w B
          (squareTorusMatchingExteriorRecord B M) := by
  classical
  let ξ := squareTorusMatchingExteriorRecord B M
  let c := squareTorusExteriorWeightFactor w B ξ /
    squareTorusPartitionFunction n w
  have hc : 0 < c := by
    dsimp [c, squareTorusExteriorWeightFactor]
    apply div_pos
    · apply Finset.prod_pos
      intro q hq
      have hnot : q ∉ B := (Finset.mem_filter.mp hq).2
      simp [hnot]
      exact planeOrientationWeight_pos w (ξ ⟨q, hnot⟩)
    · exact squareTorusPartitionFunction_pos n w
  have hfillpos : 0 < ∑ ζ : B → Fin 3,
      squareTorusBlockFillingWeight w B ξ ζ := by
    exact squareTorusBlockFillingWeight_sum_pos_of_matching w B M
  have hnum : squareTorusBlockPMFEventMass n w B ξ η =
      c * squareTorusBlockFillingWeight w B ξ η := by
    rw [squareTorusBlockPMFEventMass_eq_factor_mul_filling]
  have hden : squareTorusExteriorPMFEventMass n w B ξ =
      c * ∑ ζ : B → Fin 3, squareTorusBlockFillingWeight w B ξ ζ := by
    rw [← sum_squareTorusBlockPMFEventMass_eq_exterior]
    simp_rw [squareTorusBlockPMFEventMass_eq_factor_mul_filling]
    change (∑ ζ : B → Fin 3,
        (squareTorusExteriorWeightFactor w B ξ / squareTorusPartitionFunction n w) *
          squareTorusBlockFillingWeight w B ξ ζ) = _
    rw [Finset.mul_sum]
  unfold squareTorusBlockConditionalFillingProbability
  change squareTorusBlockFillingWeight w B ξ η /
      (∑ ζ : B → Fin 3, squareTorusBlockFillingWeight w B ξ ζ) =
    squareTorusBlockPMFEventMass n w B ξ η /
      squareTorusExteriorPMFEventMass n w B ξ
  rw [hnum, hden]
  field_simp [hc.ne', hfillpos.ne']

/-- A contact-collar site must be the translate of a block site by a difference of two
honeycomb orientation offsets. This finite counting bound is a preliminary form of the
square-block collar estimate in the entropy route (the proof of Lemma 5.3 [`lem:entropy-patch`]). -/
def squareTorusDistinctOrientationPairs : Finset (Fin 3 × Fin 3) :=
  {(0, 1), (0, 2), (1, 0), (1, 2), (2, 0), (2, 1)}

theorem squareTorusBlackContactBoundary_card_le_orientationPairs (n : ℕ)
    (B : Finset (HexCoord ⧸ squareHoneycombPeriod n)) :
    (squareTorusBlackContactBoundary n B).card ≤ 6 * B.card := by
  classical
  let candidates := (B.product squareTorusDistinctOrientationPairs).image
    (fun x => x.1 + QuotientAddGroup.mk
      (honeycombOffset x.2.1 - honeycombOffset x.2.2))
  have hsubset : squareTorusBlackContactBoundary n B ⊆ candidates := by
    intro r hr
    rcases (Finset.mem_filter.mp hr).2 with ⟨hnot, q, hq, i, j, heq⟩
    have hij : i ≠ j := by
      intro h
      subst j
      have hqr : q = r := add_right_cancel heq
      exact hnot (hqr ▸ hq)
    have hval : q + QuotientAddGroup.mk
        (honeycombOffset i - honeycombOffset j) = r := by
      rw [QuotientAddGroup.mk_sub]
      calc
        q + (QuotientAddGroup.mk (honeycombOffset i) -
            QuotientAddGroup.mk (honeycombOffset j)) =
            (q + QuotientAddGroup.mk (honeycombOffset i)) -
              QuotientAddGroup.mk (honeycombOffset j) := by abel
        _ = (r + QuotientAddGroup.mk (honeycombOffset j)) -
              QuotientAddGroup.mk (honeycombOffset j) := by rw [heq]
        _ = r := by abel
    change r ∈ candidates
    exact Finset.mem_image.mpr
      ⟨(q, (i, j)), Finset.mem_product.mpr ⟨hq, by
        fin_cases i <;> fin_cases j <;> simp_all [squareTorusDistinctOrientationPairs]⟩,
        hval⟩
  calc
    (squareTorusBlackContactBoundary n B).card ≤ candidates.card := Finset.card_le_card hsubset
    _ ≤ (B.product squareTorusDistinctOrientationPairs).card := Finset.card_image_le
    _ = 6 * B.card := by simp [Finset.card_product, squareTorusDistinctOrientationPairs, mul_comm]

/-!
### Statement — `squareTorusBlackContactBoundary_card_le_orientationPairs`

Lean statement, verbatim:

```lean
theorem squareTorusBlackContactBoundary_card_le_orientationPairs (n : ℕ)
    (B : Finset (HexCoord ⧸ squareHoneycombPeriod n)) :
    (squareTorusBlackContactBoundary n B).card ≤ 6 * B.card
```

- Torus side parameter: `n`.
- Block: `B`, a finite set of black quotient vertices.
- Contact collar: `squareTorusBlackContactBoundary n B`, defined by the possible endpoint
  collisions between a block site and an exterior site.
- Conclusion: each block site contributes at most the six distinct ordered pairs of unequal
  honeycomb orientations to the collar candidate set.
- Scope: this is the general finite-set bound. The geometric square-block estimate `4L+4` and
  the square-grid cover are still separate lemmas.
-/

/-!
### Statement — `squareTorusBlockConditionalFillingProbability_eq_PMF_event_ratio`

Lean statement, verbatim:

```lean
theorem squareTorusBlockConditionalFillingProbability_eq_PMF_event_ratio {n : ℕ}
    (w : LiquidHoneycombWeights)
    (B : Finset (HexCoord ⧸ squareHoneycombPeriod n))
    (M : SquareTorusOrientationMatching n) (η : B → Fin 3) :
    squareTorusBlockConditionalFillingProbability w B
        (squareTorusMatchingExteriorRecord B M) η =
      squareTorusBlockPMFEventMass n w B
          (squareTorusMatchingExteriorRecord B M) η /
        squareTorusExteriorPMFEventMass n w B
          (squareTorusMatchingExteriorRecord B M)
```

- Weights and torus size: `w` and `n`.
- Block: `B`; block filling record: `η`.
- Exterior event: the record of the supported matching `M` on `Bᶜ`.
- Finite probability law: the frozen unconditioned torus PMF in `squareTorusMatchingRealMass`.
- Conclusion: the normalized compatible-filling ratio equals the joint event mass divided by
  the exterior event mass.
-/

end TiltedIsing.Impl.Dimers

end
