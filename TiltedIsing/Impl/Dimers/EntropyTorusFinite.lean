-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Dimers.EntropyTorusGibbs
public import TiltedIsing.Impl.Dimers.EntropyTorusComparison
public import TiltedIsing.External.Defs.LiquidHoneycombWeights
import Mathlib.Tactic

/-!
# Finite records on the square honeycomb torus

The record at a finite set of black quotient vertices is the corresponding restriction of the
orientation field of a square-torus perfect matching. The finite entropy comparisons here are
the concrete finite-probability steps in the internal route to the free-liquid entropy–pressure input (the proof of Lemma 5.3 [`lem:entropy-patch`]).
-/

@[expose] public section

namespace TiltedIsing.Impl.Dimers

open scoped BigOperators
open TiltedIsing.Impl.Lozenge
open TiltedIsing.Impl.RG

/-- The probability mass of a torus matching, viewed as a real number. -/
@[expose] noncomputable def squareTorusMatchingRealMass (n : ℕ)
    (w : LiquidHoneycombWeights) (M : SquareTorusOrientationMatching n) : ℝ :=
  ((freeSquareTorusPMF n w) M).toReal

/-- The finite torus matching masses form a probability vector. -/
theorem squareTorusMatchingRealMass_probability (n : ℕ) (w : LiquidHoneycombWeights) :
    IsFiniteProbability (squareTorusMatchingRealMass n w) := by
  classical
  letI := squareTorusOrientationMatchingFintype n
  refine ⟨fun M => ENNReal.toReal_nonneg, ?_⟩
  have hsumENN : (∑ M : SquareTorusOrientationMatching n,
      (freeSquareTorusPMF n w) M) = 1 := by
    simpa only [tsum_fintype] using (freeSquareTorusPMF n w).tsum_coe
  have hsum := congrArg ENNReal.toReal hsumENN
  rw [ENNReal.toReal_sum] at hsum
  · simpa [squareTorusMatchingRealMass] using hsum
  · intro M hM
    exact (freeSquareTorusPMF n w).apply_ne_top M

/-- The black-orientation record of a torus matching on a finite set of quotient coordinates. -/
@[expose] def squareTorusBlackRecord {n : ℕ} (S : Finset (HexCoord ⧸ squareHoneycombPeriod n)) :
    SquareTorusOrientationMatching n → (S → Fin 3) :=
  fun M q => M.val (q.1, true)

/-- The white endpoint selected by a black-orientation assignment. This map is the local
matching constraint behind the finite-torus collar argument (the proof of Lemma 5.3 [`lem:entropy-patch`]). -/
@[expose] def squareTorusBlackToWhite (n : ℕ)
    (o : (HexCoord ⧸ squareHoneycombPeriod n) → Fin 3)
    (q : HexCoord ⧸ squareHoneycombPeriod n) :
    HexCoord ⧸ squareHoneycombPeriod n :=
  q + QuotientAddGroup.mk (honeycombOffset (o q))

/-- Every valid square-torus matching gives an injective black-to-white endpoint map. -/
theorem squareTorusBlackToWhite_injective (n : ℕ)
    (M : SquareTorusOrientationMatching n) :
    Function.Injective (squareTorusBlackToWhite n (fun q => M.val (q, true))) := by
  intro q r h
  have hq : M.val (squareTorusBlackToWhite n (fun z => M.val (z, true)) q, false) =
      M.val (q, true) := by
    have hm := M.property (q, true)
    simpa [squareTorusBlackToWhite, quotientNeighbor] using hm
  have hr : M.val (squareTorusBlackToWhite n (fun z => M.val (z, true)) r, false) =
      M.val (r, true) := by
    have hm := M.property (r, true)
    simpa [squareTorusBlackToWhite, quotientNeighbor] using hm
  have hwhite :
      (squareTorusBlackToWhite n (fun z => M.val (z, true)) q, false) =
        (squareTorusBlackToWhite n (fun z => M.val (z, true)) r, false) :=
    congrArg (fun z => (z, false)) h
  rw [hwhite] at hq
  have horient : M.val (q, true) = M.val (r, true) := hq.symm.trans hr
  have hcoord := h
  rw [squareTorusBlackToWhite, squareTorusBlackToWhite, horient] at hcoord
  exact add_right_cancel hcoord

/-- A black-orientation assignment with an injective endpoint map extends to a unique
square-torus perfect matching. -/
@[expose] noncomputable def squareTorusMatchingOfBlackAssignment (n : ℕ)
    (o : (HexCoord ⧸ squareHoneycombPeriod n) → Fin 3)
    (hinj : Function.Injective (squareTorusBlackToWhite n o)) :
    SquareTorusOrientationMatching n := by
  let e : (HexCoord ⧸ squareHoneycombPeriod n) ≃
      (HexCoord ⧸ squareHoneycombPeriod n) :=
    Equiv.ofBijective (squareTorusBlackToWhite n o)
      ⟨hinj, Finite.surjective_of_injective hinj⟩
  refine ⟨fun v => if v.2 then o v.1 else o (e.symm v.1), ?_⟩
  intro v
  rcases v with ⟨q, side⟩
  cases side
  · let b := e.symm q
    have hb : squareTorusBlackToWhite n o b = q := e.apply_symm_apply q
    have hcoord : q - QuotientAddGroup.mk (honeycombOffset (o b)) = b := by
      rw [← hb]
      simp [squareTorusBlackToWhite, add_sub_cancel_right]
    change o (q - QuotientAddGroup.mk (honeycombOffset (o b))) = o b
    rw [hcoord]
  · change o (e.symm (q + QuotientAddGroup.mk (honeycombOffset (o q)))) = o q
    exact congrArg o (e.symm_apply_apply q)

/-- Black orientation records identify torus matchings with injective endpoint assignments. -/
@[expose] noncomputable def squareTorusMatchingBlackAssignmentEquiv (n : ℕ) :
    SquareTorusOrientationMatching n ≃
      {o : (HexCoord ⧸ squareHoneycombPeriod n) → Fin 3 //
        Function.Injective (squareTorusBlackToWhite n o)} where
  toFun M := ⟨fun q => M.val (q, true), squareTorusBlackToWhite_injective n M⟩
  invFun o := squareTorusMatchingOfBlackAssignment n o.1 o.2
  left_inv M := by
    apply squareTorusOrientationMatching_ext_black
    intro q
    rfl
  right_inv o := by
    apply Subtype.ext
    funext q
    rfl

/-- The exterior black sites whose chosen white endpoint could meet an endpoint chosen from
`B`. This is the finite one-cell collar in orientation coordinates. -/
@[expose] noncomputable def squareTorusBlackContactBoundary (n : ℕ)
    (B : Finset (HexCoord ⧸ squareHoneycombPeriod n)) :
    Finset (HexCoord ⧸ squareHoneycombPeriod n) :=
  Finset.univ.filter fun r => r ∉ B ∧ ∃ q ∈ B, ∃ i j : Fin 3,
    q + QuotientAddGroup.mk (honeycombOffset i) =
      r + QuotientAddGroup.mk (honeycombOffset j)

/-- With the same block assignment and the same contact-collar assignment, injectivity of the
black-to-white map is determined by the outside assignment. The hypotheses state that the
outside assignments are each already collision-free; all remaining collision tests involve a
block site and an exterior site in `squareTorusBlackContactBoundary`. This is the local
constraint step for the finite-torus collar Markov property (the proof of Lemma 5.3 [`lem:entropy-patch`]). -/
theorem squareTorusBlackToWhite_injective_iff_of_same_block_collar (n : ℕ)
    (B : Finset (HexCoord ⧸ squareHoneycombPeriod n))
    (o o' : (HexCoord ⧸ squareHoneycombPeriod n) → Fin 3)
    (hB : ∀ q, q ∈ B → o q = o' q)
    (hC : ∀ q, q ∈ squareTorusBlackContactBoundary n B → o q = o' q)
    (hout : ∀ q r, q ∉ B → r ∉ B →
      squareTorusBlackToWhite n o q = squareTorusBlackToWhite n o r → q = r)
    (hout' : ∀ q r, q ∉ B → r ∉ B →
      squareTorusBlackToWhite n o' q = squareTorusBlackToWhite n o' r → q = r) :
    Function.Injective (squareTorusBlackToWhite n o) ↔
      Function.Injective (squareTorusBlackToWhite n o') := by
  constructor
  · intro hinj q r h
    by_cases hq : q ∈ B
    · by_cases hr : r ∈ B
      · apply hinj
        simpa [squareTorusBlackToWhite, hB q hq, hB r hr] using h
      · have hqC : q + QuotientAddGroup.mk (honeycombOffset (o' q)) =
            r + QuotientAddGroup.mk (honeycombOffset (o' r)) := h
        have hrC : r ∈ squareTorusBlackContactBoundary n B := by
          apply Finset.mem_filter.mpr
          refine ⟨Finset.mem_univ _, hr, q, hq, o' q, o' r, hqC⟩
        have horient : o q = o' q := hB q hq
        have hcollar : o r = o' r := hC r hrC
        apply hinj
        simpa [squareTorusBlackToWhite, horient, hcollar] using h
    · by_cases hr : r ∈ B
      · have hrC : q + QuotientAddGroup.mk (honeycombOffset (o' q)) =
            r + QuotientAddGroup.mk (honeycombOffset (o' r)) := h
        have hqC : q ∈ squareTorusBlackContactBoundary n B := by
          apply Finset.mem_filter.mpr
          refine ⟨Finset.mem_univ _, hq, r, hr, o' r, o' q, hrC.symm⟩
        have horient : o q = o' q := hC q hqC
        have hblock : o r = o' r := hB r hr
        apply hinj
        simpa [squareTorusBlackToWhite, horient, hblock] using h
      · exact hout' q r hq hr h
  · intro hinj q r h
    by_cases hq : q ∈ B
    · by_cases hr : r ∈ B
      · apply hinj
        simpa [squareTorusBlackToWhite, hB q hq, hB r hr] using h
      · have hqC : q + QuotientAddGroup.mk (honeycombOffset (o q)) =
            r + QuotientAddGroup.mk (honeycombOffset (o r)) := h
        have hrC : r ∈ squareTorusBlackContactBoundary n B := by
          apply Finset.mem_filter.mpr
          refine ⟨Finset.mem_univ _, hr, q, hq, o q, o r, hqC⟩
        have horient : o' q = o q := (hB q hq).symm
        have hcollar : o' r = o r := (hC r hrC).symm
        apply hinj
        simpa [squareTorusBlackToWhite, horient, hcollar] using h
    · by_cases hr : r ∈ B
      · have hrC : q + QuotientAddGroup.mk (honeycombOffset (o q)) =
            r + QuotientAddGroup.mk (honeycombOffset (o r)) := h
        have hqC : q ∈ squareTorusBlackContactBoundary n B := by
          apply Finset.mem_filter.mpr
          refine ⟨Finset.mem_univ _, hq, r, hr, o r, o q, hrC.symm⟩
        have horient : o' q = o q := (hC q hqC).symm
        have hblock : o' r = o r := (hB r hr).symm
        apply hinj
        simpa [squareTorusBlackToWhite, horient, hblock] using h
      · exact hout q r hq hr h

/-- Join a block orientation assignment to an exterior orientation assignment. -/
@[expose] def squareTorusGlueBlackAssignment {n : ℕ}
    (B : Finset (HexCoord ⧸ squareHoneycombPeriod n))
    (η : B → Fin 3)
    (ξ : {q : HexCoord ⧸ squareHoneycombPeriod n // q ∉ B} → Fin 3) :
    (HexCoord ⧸ squareHoneycombPeriod n) → Fin 3 := fun q =>
  if hq : q ∈ B then η ⟨q, hq⟩ else ξ ⟨q, hq⟩

/-- Evaluate an exterior orientation assignment at a black site known to be outside `B`. -/
@[expose] def squareTorusExteriorValue {n : ℕ}
    (B : Finset (HexCoord ⧸ squareHoneycombPeriod n))
    (ξ : {q : HexCoord ⧸ squareHoneycombPeriod n // q ∉ B} → Fin 3)
    (q : HexCoord ⧸ squareHoneycombPeriod n)
    (hq : q ∉ B) : Fin 3 :=
  ξ ⟨q, hq⟩

/-- The compatible-filling weight is the block Boltzmann factor when gluing yields a perfect
matching, and zero otherwise. Since the full matching weight is a product over black sites,
the exterior factor cancels from conditional ratios. -/
@[expose] noncomputable def squareTorusBlockFillingWeight {n : ℕ}
    (w : LiquidHoneycombWeights)
    (B : Finset (HexCoord ⧸ squareHoneycombPeriod n))
    (ξ : {q : HexCoord ⧸ squareHoneycombPeriod n // q ∉ B} → Fin 3)
    (η : B → Fin 3) : ℝ :=
  if Function.Injective (squareTorusBlackToWhite n (squareTorusGlueBlackAssignment B η ξ)) then
    ∏ q : B, planeOrientationWeight w (η q)
  else 0

/-- Two exterior assignments agreeing on the contact collar give the same compatible fillings,
provided both have no endpoint collisions wholly outside the block. -/
theorem squareTorusGlueBlackAssignment_injective_iff_of_same_collar {n : ℕ}
    (B : Finset (HexCoord ⧸ squareHoneycombPeriod n))
    (ξ ξ' : {q : HexCoord ⧸ squareHoneycombPeriod n // q ∉ B} → Fin 3)
    (hcollar : ∀ q (hq : q ∈ squareTorusBlackContactBoundary n B),
      squareTorusExteriorValue B ξ q (Finset.mem_filter.mp hq |>.2.1) =
        squareTorusExteriorValue B ξ' q (Finset.mem_filter.mp hq |>.2.1))
    (hout : ∀ η : B → Fin 3, ∀ q r, q ∉ B → r ∉ B →
      squareTorusBlackToWhite n (squareTorusGlueBlackAssignment B η ξ) q =
        squareTorusBlackToWhite n (squareTorusGlueBlackAssignment B η ξ) r → q = r)
    (hout' : ∀ η : B → Fin 3, ∀ q r, q ∉ B → r ∉ B →
      squareTorusBlackToWhite n (squareTorusGlueBlackAssignment B η ξ') q =
        squareTorusBlackToWhite n (squareTorusGlueBlackAssignment B η ξ') r → q = r)
    (η : B → Fin 3) :
    Function.Injective (squareTorusBlackToWhite n (squareTorusGlueBlackAssignment B η ξ)) ↔
      Function.Injective (squareTorusBlackToWhite n (squareTorusGlueBlackAssignment B η ξ')) := by
  let o := squareTorusGlueBlackAssignment B η ξ
  let o' := squareTorusGlueBlackAssignment B η ξ'
  have hB : ∀ q, q ∈ B → o q = o' q := by
    intro q hq
    simp [o, o', squareTorusGlueBlackAssignment, hq]
  have hC : ∀ q, q ∈ squareTorusBlackContactBoundary n B → o q = o' q := by
    intro q hq
    have hnot : q ∉ B := (Finset.mem_filter.mp hq).2.1
    have heq := hcollar q hq
    simpa [o, o', squareTorusGlueBlackAssignment, squareTorusExteriorValue, hnot] using heq
  exact squareTorusBlackToWhite_injective_iff_of_same_block_collar n B o o' hB hC
    (hout η) (hout' η)

/-- The block filling factor agrees for exterior data that agree on the contact collar. -/
theorem squareTorusBlockFillingWeight_eq_of_same_collar {n : ℕ}
    (w : LiquidHoneycombWeights)
    (B : Finset (HexCoord ⧸ squareHoneycombPeriod n))
    (ξ ξ' : {q : HexCoord ⧸ squareHoneycombPeriod n // q ∉ B} → Fin 3)
    (hcollar : ∀ q (hq : q ∈ squareTorusBlackContactBoundary n B),
      squareTorusExteriorValue B ξ q (Finset.mem_filter.mp hq |>.2.1) =
        squareTorusExteriorValue B ξ' q (Finset.mem_filter.mp hq |>.2.1))
    (hout : ∀ η : B → Fin 3, ∀ q r, q ∉ B → r ∉ B →
      squareTorusBlackToWhite n (squareTorusGlueBlackAssignment B η ξ) q =
        squareTorusBlackToWhite n (squareTorusGlueBlackAssignment B η ξ) r → q = r)
    (hout' : ∀ η : B → Fin 3, ∀ q r, q ∉ B → r ∉ B →
      squareTorusBlackToWhite n (squareTorusGlueBlackAssignment B η ξ') q =
        squareTorusBlackToWhite n (squareTorusGlueBlackAssignment B η ξ') r → q = r)
    (η : B → Fin 3) :
    squareTorusBlockFillingWeight w B ξ η = squareTorusBlockFillingWeight w B ξ' η := by
  have hvalid := squareTorusGlueBlackAssignment_injective_iff_of_same_collar
    B ξ ξ' hcollar hout hout' η
  unfold squareTorusBlockFillingWeight
  by_cases hv : Function.Injective
      (squareTorusBlackToWhite n (squareTorusGlueBlackAssignment B η ξ))
  · simp [hv, hvalid.mp hv]
  · have hv' : ¬ Function.Injective
        (squareTorusBlackToWhite n (squareTorusGlueBlackAssignment B η ξ')) := by
      intro hv'
      exact hv (hvalid.mpr hv')
    simp [hv, hv']

/-- The normalized finite compatible-filling ratio for a fixed exterior assignment. The positive
normalizer makes it a probability vector; the separate reindexing identity to the frozen PMF's
event-ratio definition is still to be proved. -/
@[expose] noncomputable def squareTorusBlockConditionalFillingProbability {n : ℕ}
    (w : LiquidHoneycombWeights)
    (B : Finset (HexCoord ⧸ squareHoneycombPeriod n))
    (ξ : {q : HexCoord ⧸ squareHoneycombPeriod n // q ∉ B} → Fin 3)
    (η : B → Fin 3) : ℝ :=
  squareTorusBlockFillingWeight w B ξ η /
    ∑ ζ : B → Fin 3, squareTorusBlockFillingWeight w B ξ ζ

/-- The explicit normalized filling ratios agree when exterior assignments agree on the
contact collar (the proof of Lemma 5.3 [`lem:entropy-patch`]). The hypotheses assert collision-freeness of exterior pairs;
for exteriors arising from perfect matchings these follow from `squareTorusBlackToWhite_injective`.-/
theorem squareTorusBlockConditionalFillingProbability_eq_of_same_collar {n : ℕ}
    (w : LiquidHoneycombWeights)
    (B : Finset (HexCoord ⧸ squareHoneycombPeriod n))
    (ξ ξ' : {q : HexCoord ⧸ squareHoneycombPeriod n // q ∉ B} → Fin 3)
    (hcollar : ∀ q (hq : q ∈ squareTorusBlackContactBoundary n B),
      squareTorusExteriorValue B ξ q (Finset.mem_filter.mp hq |>.2.1) =
        squareTorusExteriorValue B ξ' q (Finset.mem_filter.mp hq |>.2.1))
    (hout : ∀ η : B → Fin 3, ∀ q r, q ∉ B → r ∉ B →
      squareTorusBlackToWhite n (squareTorusGlueBlackAssignment B η ξ) q =
        squareTorusBlackToWhite n (squareTorusGlueBlackAssignment B η ξ) r → q = r)
    (hout' : ∀ η : B → Fin 3, ∀ q r, q ∉ B → r ∉ B →
      squareTorusBlackToWhite n (squareTorusGlueBlackAssignment B η ξ') q =
        squareTorusBlackToWhite n (squareTorusGlueBlackAssignment B η ξ') r → q = r)
    (η : B → Fin 3) :
    squareTorusBlockConditionalFillingProbability w B ξ η =
      squareTorusBlockConditionalFillingProbability w B ξ' η := by
  have hweight (ζ : B → Fin 3) :=
    squareTorusBlockFillingWeight_eq_of_same_collar w B ξ ξ' hcollar hout hout' ζ
  have hden : (∑ ζ : B → Fin 3, squareTorusBlockFillingWeight w B ξ ζ) =
      ∑ ζ : B → Fin 3, squareTorusBlockFillingWeight w B ξ' ζ := by
    apply Finset.sum_congr rfl
    intro ζ hζ
    exact hweight ζ
  unfold squareTorusBlockConditionalFillingProbability
  rw [hweight η, hden]

/-- The exterior black-orientation record of a torus matching. -/
@[expose] def squareTorusMatchingExteriorRecord {n : ℕ}
    (B : Finset (HexCoord ⧸ squareHoneycombPeriod n))
    (M : SquareTorusOrientationMatching n) :
    {q : HexCoord ⧸ squareHoneycombPeriod n // q ∉ B} → Fin 3 :=
  fun q => M.val (q.1, true)

/-- Gluing any block filling to the exterior record of a matching leaves all exterior values
unchanged. -/
theorem squareTorusGlue_matchingExterior_eq {n : ℕ}
    (B : Finset (HexCoord ⧸ squareHoneycombPeriod n))
    (M : SquareTorusOrientationMatching n) (η : B → Fin 3)
    (q : HexCoord ⧸ squareHoneycombPeriod n) (hq : q ∉ B) :
    squareTorusGlueBlackAssignment B η (squareTorusMatchingExteriorRecord B M) q =
      M.val (q, true) := by
  simp [squareTorusGlueBlackAssignment, squareTorusMatchingExteriorRecord, hq]

/-- Every glued assignment with the exterior record of a matching is collision-free among
exterior black sites. -/
theorem squareTorusGlue_matchingExterior_outside_collisionFree {n : ℕ}
    (B : Finset (HexCoord ⧸ squareHoneycombPeriod n))
    (M : SquareTorusOrientationMatching n) (η : B → Fin 3) :
    ∀ q r, q ∉ B → r ∉ B →
      squareTorusBlackToWhite n
          (squareTorusGlueBlackAssignment B η (squareTorusMatchingExteriorRecord B M)) q =
        squareTorusBlackToWhite n
          (squareTorusGlueBlackAssignment B η (squareTorusMatchingExteriorRecord B M)) r →
      q = r := by
  have hinj := squareTorusBlackToWhite_injective n M
  intro q r hq hr h
  apply hinj
  simpa [squareTorusBlackToWhite,
    squareTorusGlue_matchingExterior_eq B M η q hq,
    squareTorusGlue_matchingExterior_eq B M η r hr] using h

/-- A supported exterior record has a positive finite filling normalizer. -/
theorem squareTorusBlockFillingWeight_sum_pos_of_matching {n : ℕ}
    (w : LiquidHoneycombWeights)
    (B : Finset (HexCoord ⧸ squareHoneycombPeriod n))
    (M : SquareTorusOrientationMatching n) :
    0 < ∑ η : B → Fin 3,
      squareTorusBlockFillingWeight w B (squareTorusMatchingExteriorRecord B M) η := by
  classical
  let ηM : B → Fin 3 := fun q => M.val (q.1, true)
  have hglue : squareTorusGlueBlackAssignment B ηM
      (squareTorusMatchingExteriorRecord B M) = fun q => M.val (q, true) := by
    funext q
    by_cases hq : q ∈ B
    · simp [squareTorusGlueBlackAssignment, ηM, hq]
    · simp [squareTorusGlueBlackAssignment, squareTorusMatchingExteriorRecord, hq]
  have hvalid : Function.Injective (squareTorusBlackToWhite n
      (squareTorusGlueBlackAssignment B ηM (squareTorusMatchingExteriorRecord B M))) := by
    rw [hglue]
    exact squareTorusBlackToWhite_injective n M
  have hterm : 0 < squareTorusBlockFillingWeight w B
      (squareTorusMatchingExteriorRecord B M) ηM := by
    rw [squareTorusBlockFillingWeight, if_pos hvalid]
    apply Finset.prod_pos
    intro q hq
    exact planeOrientationWeight_pos w (M.val (q.1, true))
  have hnonneg (η : B → Fin 3) :
      0 ≤ squareTorusBlockFillingWeight w B (squareTorusMatchingExteriorRecord B M) η := by
    unfold squareTorusBlockFillingWeight
    split_ifs
    · exact le_of_lt (Finset.prod_pos fun q hq => planeOrientationWeight_pos w (η q))
    · exact le_rfl
  exact lt_of_lt_of_le hterm
    (Finset.single_le_sum (fun η _ => hnonneg η) (Finset.mem_univ ηM))

/-- For an exterior record supported by a torus matching, the normalized filling ratios form a
finite probability vector. -/
theorem squareTorusBlockConditionalFillingProbability_isProbability_of_matching {n : ℕ}
    (w : LiquidHoneycombWeights)
    (B : Finset (HexCoord ⧸ squareHoneycombPeriod n))
    (M : SquareTorusOrientationMatching n) :
    IsFiniteProbability (squareTorusBlockConditionalFillingProbability w B
      (squareTorusMatchingExteriorRecord B M)) := by
  classical
  let ξ := squareTorusMatchingExteriorRecord B M
  have hden : 0 < ∑ η : B → Fin 3, squareTorusBlockFillingWeight w B ξ η := by
    exact squareTorusBlockFillingWeight_sum_pos_of_matching w B M
  have hnonneg (η : B → Fin 3) : 0 ≤ squareTorusBlockFillingWeight w B ξ η := by
    unfold squareTorusBlockFillingWeight
    split_ifs
    · exact le_of_lt (Finset.prod_pos fun q hq => planeOrientationWeight_pos w (η q))
    · exact le_rfl
  refine ⟨fun η => div_nonneg (hnonneg η) (le_of_lt hden), ?_⟩
  unfold squareTorusBlockConditionalFillingProbability
  rw [← Finset.sum_div]
  exact div_self hden.ne'

/-- For exterior records of two torus matchings that agree on the contact collar, the normalized
block filling ratios are equal. Supported exteriors have positive normalizers, so these are
probability vectors of compatible fillings. -/
theorem squareTorusBlockConditionalFillingProbability_eq_of_matchings_agree_on_collar
    (n : ℕ) (w : LiquidHoneycombWeights)
    (B : Finset (HexCoord ⧸ squareHoneycombPeriod n))
    (M N : SquareTorusOrientationMatching n)
    (hcollar : ∀ q, q ∈ squareTorusBlackContactBoundary n B →
      M.val (q, true) = N.val (q, true)) (η : B → Fin 3) :
    squareTorusBlockConditionalFillingProbability w B
        (squareTorusMatchingExteriorRecord B M) η =
      squareTorusBlockConditionalFillingProbability w B
        (squareTorusMatchingExteriorRecord B N) η := by
  have hcollar' : ∀ q (hq : q ∈ squareTorusBlackContactBoundary n B),
      squareTorusExteriorValue B (squareTorusMatchingExteriorRecord B M) q
          (Finset.mem_filter.mp hq |>.2.1) =
        squareTorusExteriorValue B (squareTorusMatchingExteriorRecord B N) q
          (Finset.mem_filter.mp hq |>.2.1) := by
    intro q hq
    exact hcollar q hq
  have hout (ζ : B → Fin 3) :=
    squareTorusGlue_matchingExterior_outside_collisionFree B M ζ
  have hout' (ζ : B → Fin 3) :=
    squareTorusGlue_matchingExterior_outside_collisionFree B N ζ
  exact squareTorusBlockConditionalFillingProbability_eq_of_same_collar
    w B (squareTorusMatchingExteriorRecord B M) (squareTorusMatchingExteriorRecord B N)
    hcollar' hout hout' η

/-- Entropy of the finite torus law restricted to the black vertices in `S`. -/
@[expose] noncomputable def squareTorusRecordEntropy (n : ℕ) (w : LiquidHoneycombWeights)
    (S : Finset (HexCoord ⧸ squareHoneycombPeriod n)) : ℝ :=
  shannonEntropy (entropyPush (squareTorusMatchingRealMass n w) (squareTorusBlackRecord S))

/-- Pushforward of a finite law through two consecutive recording maps agrees with the
pushforward through their composition. -/
theorem entropyPush_comp {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]
    (p : α → ℝ) (f : α → β) (g : β → γ) :
    entropyPush (entropyPush p f) g = entropyPush p (g ∘ f) := by
  classical
  funext c
  unfold entropyPush
  calc
    (∑ b, if g b = c then ∑ a, if f a = b then p a else 0 else 0) =
        ∑ b, ∑ a, if g b = c then if f a = b then p a else 0 else 0 := by
          apply Finset.sum_congr rfl
          intro b hb
          by_cases hgb : g b = c <;> simp [hgb]
    _ = ∑ a, ∑ b, if g b = c then if f a = b then p a else 0 else 0 :=
          Finset.sum_comm
    _ = ∑ a, if g (f a) = c then p a else 0 := by
          apply Finset.sum_congr rfl
          intro a ha
          by_cases h : g (f a) = c
          · rw [Finset.sum_eq_single (f a)]
            · simp [h]
            · intro b hb hbf
              simp [hbf.symm]
            · simp
          · simp only [if_neg h]
            apply Finset.sum_eq_zero
            intro b hb
            by_cases hba : f a = b
            · subst b
              simp [h]
            · simp [hba]

/-- Shannon entropy is unchanged by relabeling the atoms through an equivalence. -/
theorem shannonEntropy_push_equiv {α β : Type*} [Fintype α] [Fintype β]
    (p : α → ℝ) (e : α ≃ β) :
    shannonEntropy (entropyPush p e) = shannonEntropy p := by
  have hlaw : entropyPush p e = p ∘ e.symm := by
    funext b
    unfold entropyPush
    rw [Finset.sum_eq_single (e.symm b)]
    · simp
    · intro a ha hne
      have hne' : e a ≠ b := fun h => hne (e.injective (by simpa using h))
      simp [hne']
    · simp
  rw [hlaw]
  exact shannonEntropy_equiv e.symm p

/-- The first marginal of a finite joint law is its pushforward by the first projection. -/
theorem entropyMarginalLeft_eq_push_fst {α β : Type*} [Fintype α] [Fintype β]
    (p : α × β → ℝ) :
    entropyMarginalLeft p = entropyPush p Prod.fst := by
  classical
  funext a
  unfold entropyMarginalLeft entropyPush
  rw [Fintype.sum_prod_type]
  rw [Finset.sum_eq_single a]
  · simp
  · intro x hx hxa
    simp [hxa]
  · simp

/-- The second marginal of a finite joint law is its pushforward by the second projection. -/
theorem entropyMarginalRight_eq_push_snd {α β : Type*} [Fintype α] [Fintype β]
    (p : α × β → ℝ) :
    entropyMarginalRight p = entropyPush p Prod.snd := by
  classical
  funext b
  unfold entropyMarginalRight entropyPush
  rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro x hx
  rw [Finset.sum_eq_single b]
  · simp
  · intro y hy hyb
    simp [hyb]
  · simp

/-- The record at a union is determined by the two records on its parts. This gives the finite
Shannon subadditivity inequality for torus records, including overlapping sets. -/
theorem squareTorusRecordEntropy_union_le (n : ℕ) (w : LiquidHoneycombWeights)
    (S T : Finset (HexCoord ⧸ squareHoneycombPeriod n)) :
    squareTorusRecordEntropy n w (S ∪ T) ≤
      squareTorusRecordEntropy n w S + squareTorusRecordEntropy n w T := by
  classical
  let f : ((S → Fin 3) × (T → Fin 3)) → (↥(S ∪ T) → Fin 3) := fun z q =>
    if hq : q.1 ∈ S then z.1 ⟨q.1, hq⟩
    else z.2 ⟨q.1, (Finset.mem_union.mp q.2).resolve_left hq⟩
  let joint : SquareTorusOrientationMatching n → (S → Fin 3) × (T → Fin 3) :=
    fun M => (squareTorusBlackRecord S M, squareTorusBlackRecord T M)
  have hrecord : squareTorusBlackRecord (S ∪ T) = f ∘ joint := by
    funext M q
    dsimp [f, joint, squareTorusBlackRecord]
    split_ifs <;> rfl
  change shannonEntropy (entropyPush (squareTorusMatchingRealMass n w)
      (squareTorusBlackRecord (S ∪ T))) ≤
    shannonEntropy (entropyPush (squareTorusMatchingRealMass n w)
      (squareTorusBlackRecord S)) +
    shannonEntropy (entropyPush (squareTorusMatchingRealMass n w)
      (squareTorusBlackRecord T))
  rw [hrecord]
  have hp := squareTorusMatchingRealMass_probability n w
  have hjoint := hp.push joint
  have hpair := shannonEntropy_pair_le hjoint
  have hleft : entropyMarginalLeft (entropyPush (squareTorusMatchingRealMass n w) joint) =
      entropyPush (squareTorusMatchingRealMass n w) (fun M => (joint M).1) := by
    calc
      entropyMarginalLeft (entropyPush (squareTorusMatchingRealMass n w) joint) =
          entropyPush (entropyPush (squareTorusMatchingRealMass n w) joint) Prod.fst :=
        entropyMarginalLeft_eq_push_fst _
      _ = entropyPush (squareTorusMatchingRealMass n w) (Prod.fst ∘ joint) :=
        entropyPush_comp (squareTorusMatchingRealMass n w) joint Prod.fst
      _ = _ := rfl
  have hright : entropyMarginalRight (entropyPush (squareTorusMatchingRealMass n w) joint) =
      entropyPush (squareTorusMatchingRealMass n w) (fun M => (joint M).2) := by
    calc
      entropyMarginalRight (entropyPush (squareTorusMatchingRealMass n w) joint) =
          entropyPush (entropyPush (squareTorusMatchingRealMass n w) joint) Prod.snd :=
        entropyMarginalRight_eq_push_snd _
      _ = entropyPush (squareTorusMatchingRealMass n w) (Prod.snd ∘ joint) :=
        entropyPush_comp (squareTorusMatchingRealMass n w) joint Prod.snd
      _ = _ := rfl
  rw [hleft, hright] at hpair
  have hpair' : shannonEntropy (entropyPush (squareTorusMatchingRealMass n w) joint) ≤
      shannonEntropy (entropyPush (squareTorusMatchingRealMass n w)
        (squareTorusBlackRecord S)) +
      shannonEntropy (entropyPush (squareTorusMatchingRealMass n w)
        (squareTorusBlackRecord T)) := by
    simpa [joint] using hpair
  calc
    shannonEntropy (entropyPush (squareTorusMatchingRealMass n w)
        (f ∘ joint)) =
      shannonEntropy (entropyPush (entropyPush (squareTorusMatchingRealMass n w) joint) f) := by
        rw [← entropyPush_comp]
    _ ≤ shannonEntropy (entropyPush (squareTorusMatchingRealMass n w) joint) :=
        shannonEntropy_push_le hjoint f
    _ ≤ shannonEntropy (entropyPush (squareTorusMatchingRealMass n w)
        (squareTorusBlackRecord S)) +
      shannonEntropy (entropyPush (squareTorusMatchingRealMass n w)
        (squareTorusBlackRecord T)) := hpair'

/-- A record on `S` has at most `3^|S|` values, hence entropy at most `|S| log 3`. -/
theorem squareTorusRecordEntropy_le_card (n : ℕ) (w : LiquidHoneycombWeights)
    (S : Finset (HexCoord ⧸ squareHoneycombPeriod n)) :
    squareTorusRecordEntropy n w S ≤ (S.card : ℝ) * Real.log 3 := by
  have hp := (squareTorusMatchingRealMass_probability n w).push
    (squareTorusBlackRecord S)
  have h := shannonEntropy_le_log_card hp
  simpa [squareTorusRecordEntropy, Fintype.card_fun, Real.log_pow] using h

/-- The complete torus matching is determined by its black-vertex orientation record. -/
theorem squareTorusMatchingEntropy_eq_record_univ (n : ℕ) (w : LiquidHoneycombWeights) :
    squareTorusMatchingEntropy n w =
      squareTorusRecordEntropy n w (Finset.univ : Finset
        (HexCoord ⧸ squareHoneycombPeriod n)) := by
  classical
  letI := squareTorusOrientationMatchingFintype n
  have hinj : Function.Injective
      (squareTorusBlackRecord (Finset.univ : Finset
        (HexCoord ⧸ squareHoneycombPeriod n))) := by
    intro M N h
    apply squareTorusOrientationMatching_ext_black n M N
    intro q
    exact congrFun h ⟨q, Finset.mem_univ q⟩
  unfold squareTorusMatchingEntropy squareTorusRecordEntropy
  exact (shannonEntropy_push_injective (squareTorusMatchingRealMass n w)
    (squareTorusBlackRecord (Finset.univ : Finset
      (HexCoord ⧸ squareHoneycombPeriod n))) hinj).symm

/-- Subadditivity over a finite family of torus blocks, with one leftover record. -/
theorem squareTorusRecordEntropy_biUnion_add_le {ι : Type*}
    (n : ℕ) (w : LiquidHoneycombWeights) (I : Finset ι)
    (B : ι → Finset (HexCoord ⧸ squareHoneycombPeriod n))
    (R : Finset (HexCoord ⧸ squareHoneycombPeriod n)) :
    squareTorusRecordEntropy n w (I.biUnion B ∪ R) ≤
      (∑ i ∈ I, squareTorusRecordEntropy n w (B i)) +
        squareTorusRecordEntropy n w R := by
  classical
  induction I using Finset.induction_on with
  | empty => simp
  | @insert a I ha ih =>
      have hset : (insert a I).biUnion B ∪ R = B a ∪ (I.biUnion B ∪ R) := by
        simp [Finset.biUnion_insert, ha, Finset.union_assoc]
      rw [hset]
      calc
        squareTorusRecordEntropy n w (B a ∪ (I.biUnion B ∪ R)) ≤
            squareTorusRecordEntropy n w (B a) +
              squareTorusRecordEntropy n w (I.biUnion B ∪ R) :=
          squareTorusRecordEntropy_union_le n w _ _
        _ ≤ squareTorusRecordEntropy n w (B a) +
            ((∑ i ∈ I, squareTorusRecordEntropy n w (B i)) +
              squareTorusRecordEntropy n w R) := by linarith
        _ = (∑ i ∈ insert a I, squareTorusRecordEntropy n w (B i)) +
              squareTorusRecordEntropy n w R := by simp [ha, Finset.sum_insert, add_assoc]

/-- If a finite family of blocks together with `R` covers all quotient black vertices, the
full torus entropy is at most the sum of the block entropies plus `|R| log 3`. This is the
finite Shannon inequality used by the upper tiling bound (the proof of Lemma 5.3 [`lem:entropy-patch`]). -/
theorem squareTorusMatchingEntropy_le_blockCover {ι : Type*}
    (n : ℕ) (w : LiquidHoneycombWeights) (I : Finset ι)
    (B : ι → Finset (HexCoord ⧸ squareHoneycombPeriod n))
    (R : Finset (HexCoord ⧸ squareHoneycombPeriod n))
    (hcover : I.biUnion B ∪ R = Finset.univ) :
    squareTorusMatchingEntropy n w ≤
      (∑ i ∈ I, squareTorusRecordEntropy n w (B i)) +
        (R.card : ℝ) * Real.log 3 := by
  rw [squareTorusMatchingEntropy_eq_record_univ, ← hcover]
  calc
    squareTorusRecordEntropy n w (I.biUnion B ∪ R) ≤
        (∑ i ∈ I, squareTorusRecordEntropy n w (B i)) +
          squareTorusRecordEntropy n w R :=
      squareTorusRecordEntropy_biUnion_add_le n w I B R
    _ ≤ (∑ i ∈ I, squareTorusRecordEntropy n w (B i)) +
          (R.card : ℝ) * Real.log 3 := by
      gcongr
      exact squareTorusRecordEntropy_le_card n w R

/-- If every tile in a finite cover is a translate of the same block, the upper bound reduces
to tile count times the block entropy, plus the entropy budget for uncovered vertices. -/
theorem squareTorusMatchingEntropy_le_repeatedBlockCover {ι : Type*}
    (n : ℕ) (w : LiquidHoneycombWeights) (I : Finset ι)
    (B : ι → Finset (HexCoord ⧸ squareHoneycombPeriod n))
    (R : Finset (HexCoord ⧸ squareHoneycombPeriod n))
    (hcover : I.biUnion B ∪ R = Finset.univ) (hblock : ℝ)
    (htranslate : ∀ i ∈ I, squareTorusRecordEntropy n w (B i) = hblock) :
    squareTorusMatchingEntropy n w ≤ (I.card : ℝ) * hblock +
      (R.card : ℝ) * Real.log 3 := by
  calc
    squareTorusMatchingEntropy n w ≤
        (∑ i ∈ I, squareTorusRecordEntropy n w (B i)) +
          (R.card : ℝ) * Real.log 3 :=
      squareTorusMatchingEntropy_le_blockCover n w I B R hcover
    _ = (I.card : ℝ) * hblock + (R.card : ℝ) * Real.log 3 := by
      congr 1
      rw [Finset.sum_congr rfl (fun i hi => htranslate i hi)]
      simp [Finset.sum_const, nsmul_eq_mul]

/-- Translation of black quotient coordinates by `-t`. -/
@[expose] def squareTorusCoordinateTranslateEquiv (n : ℕ)
    (t : HexCoord ⧸ squareHoneycombPeriod n) :
    (HexCoord ⧸ squareHoneycombPeriod n) ≃ (HexCoord ⧸ squareHoneycombPeriod n) where
  toFun q := q - t
  invFun q := q + t
  left_inv q := by simp
  right_inv q := by simp

/-- A change of variables by an equivalence preserves a finite pushforward law when the
underlying masses are invariant under that equivalence. -/
theorem entropyPush_equiv_invariant {α β : Type*} [Fintype α] [Fintype β]
    (p : α → ℝ) (e : α ≃ α) (f : α → β)
    (hp : ∀ a, p (e a) = p a) :
    entropyPush p (f ∘ e) = entropyPush p f := by
  classical
  funext b
  unfold entropyPush
  calc
    (∑ a, if f (e a) = b then p a else 0) =
        ∑ a, if f a = b then p (e.symm a) else 0 := by
          simpa using (Equiv.sum_comp e
            (fun a => if f a = b then p (e.symm a) else 0))
    _ = ∑ a, if f a = b then p a else 0 := by
          apply Finset.sum_congr rfl
          intro a ha
          have hpinv : p (e.symm a) = p a := by
            simpa using (hp (e.symm a)).symm
          simp [hpinv]

/-- Every translated finite set of black torus vertices has the same record entropy. The
translation action on matchings preserves the unconditioned Boltzmann law. -/
theorem squareTorusRecordEntropy_translate (n : ℕ) (w : LiquidHoneycombWeights)
    (S : Finset (HexCoord ⧸ squareHoneycombPeriod n))
    (t : HexCoord ⧸ squareHoneycombPeriod n) :
    squareTorusRecordEntropy n w
        (S.map (squareTorusCoordinateTranslateEquiv n t).toEmbedding) =
      squareTorusRecordEntropy n w S := by
  classical
  let em := squareTorusTranslateEquiv n t
  let ev := squareTorusCoordinateTranslateEquiv n t
  let eS := Finset.equivMap ev.toEmbedding S
  let outMap : (S.map ev.toEmbedding → Fin 3) → (S → Fin 3) :=
    fun η q => η (eS q)
  let eout : (S.map ev.toEmbedding → Fin 3) ≃ (S → Fin 3) :=
    { toFun := outMap
      invFun := fun η q => η (eS.symm q)
      left_inv := by intro η; funext q; simp [outMap]
      right_inv := by intro η; funext q; simp [outMap] }
  have hmass (M : SquareTorusOrientationMatching n) :
      squareTorusMatchingRealMass n w (em M) = squareTorusMatchingRealMass n w M :=
    freeSquareTorusPMF_toReal_translate n w t M
  have haction := entropyPush_equiv_invariant
    (squareTorusMatchingRealMass n w) em (squareTorusBlackRecord S) hmass
  have hrecord : squareTorusBlackRecord S ∘ em =
      outMap ∘ squareTorusBlackRecord (S.map ev.toEmbedding) := by
    funext M q
    rfl
  have hrel : entropyPush (squareTorusMatchingRealMass n w)
      (squareTorusBlackRecord S ∘ em) =
      entropyPush (entropyPush (squareTorusMatchingRealMass n w)
        (squareTorusBlackRecord (S.map ev.toEmbedding))) outMap := by
    rw [hrecord]
    rw [entropyPush_comp]
  unfold squareTorusRecordEntropy
  calc
    shannonEntropy (entropyPush (squareTorusMatchingRealMass n w)
        (squareTorusBlackRecord (S.map ev.toEmbedding))) =
      shannonEntropy (entropyPush (entropyPush (squareTorusMatchingRealMass n w)
        (squareTorusBlackRecord (S.map ev.toEmbedding))) outMap) := by
          have h := shannonEntropy_push_equiv
            (entropyPush (squareTorusMatchingRealMass n w)
              (squareTorusBlackRecord (S.map ev.toEmbedding))) eout
          simpa [outMap, eout] using h.symm
    _ = shannonEntropy (entropyPush (squareTorusMatchingRealMass n w)
        (squareTorusBlackRecord S ∘ em)) := by rw [hrel]
    _ = shannonEntropy (entropyPush (squareTorusMatchingRealMass n w)
        (squareTorusBlackRecord S)) := by rw [haction]

/-- Joint finite law of a block record and its black contact-collar record. -/
@[expose] noncomputable def squareTorusBlockContactCollarLaw (n : ℕ)
    (w : LiquidHoneycombWeights)
    (B : Finset (HexCoord ⧸ squareHoneycombPeriod n)) :
    (B → Fin 3) × (squareTorusBlackContactBoundary n B → Fin 3) → ℝ :=
  entropyPush (squareTorusMatchingRealMass n w)
    (fun M => (squareTorusBlackRecord B M,
      squareTorusBlackRecord (squareTorusBlackContactBoundary n B) M))

/-- Conditioning a torus block on its finite contact-collar record costs at most one `log 3`
per collar site (the proof of Lemma 5.3 [`lem:entropy-patch`]). This is the local entropy lower estimate used after the
finite-volume collar Markov property identifies the full-exterior conditional law. -/
theorem squareTorusConditionalEntropy_block_given_contactCollar_ge {n : ℕ}
    (w : LiquidHoneycombWeights)
    (B : Finset (HexCoord ⧸ squareHoneycombPeriod n)) :
    conditionalShannonEntropy (squareTorusBlockContactCollarLaw n w B) ≥
      squareTorusRecordEntropy n w B -
        (squareTorusBlackContactBoundary n B).card * Real.log 3 := by
  let C := squareTorusBlackContactBoundary n B
  let joint := squareTorusBlockContactCollarLaw n w B
  have hp : IsFiniteProbability joint := by
    exact (squareTorusMatchingRealMass_probability n w).push _
  have hleft : entropyMarginalLeft joint =
      entropyPush (squareTorusMatchingRealMass n w) (squareTorusBlackRecord B) := by
    calc
      entropyMarginalLeft joint = entropyPush joint Prod.fst :=
        entropyMarginalLeft_eq_push_fst _
      _ = entropyPush (squareTorusMatchingRealMass n w)
          (Prod.fst ∘ fun M =>
            (squareTorusBlackRecord B M, squareTorusBlackRecord C M)) :=
        entropyPush_comp _ _ _
      _ = entropyPush (squareTorusMatchingRealMass n w)
          (squareTorusBlackRecord B) := rfl
  have h := conditionalShannonEntropy_ge_left_sub_orientation_collar hp
  rw [hleft] at h
  simpa [joint, C, squareTorusRecordEntropy] using h

/-!
### Statements

`squareTorusRecordEntropy_union_le`:

```lean
theorem squareTorusRecordEntropy_union_le (n : ℕ) (w : LiquidHoneycombWeights)
    (S T : Finset (HexCoord ⧸ squareHoneycombPeriod n)) :
    squareTorusRecordEntropy n w (S ∪ T) ≤
      squareTorusRecordEntropy n w S + squareTorusRecordEntropy n w T
```

- Torus law: the real masses of `freeSquareTorusPMF n w`, proved to sum to one by
  `squareTorusMatchingRealMass_probability`.
- Records: the black orientations on `S`, `T`, and `S ∪ T`.
- Conclusion: Shannon subadditivity for the union record, with no disjointness premise.

`squareTorusRecordEntropy_translate`:

```lean
theorem squareTorusRecordEntropy_translate (n : ℕ) (w : LiquidHoneycombWeights)
    (S : Finset (HexCoord ⧸ squareHoneycombPeriod n))
    (t : HexCoord ⧸ squareHoneycombPeriod n) :
    squareTorusRecordEntropy n w
        (S.map (squareTorusCoordinateTranslateEquiv n t).toEmbedding) =
      squareTorusRecordEntropy n w S
```

- Translated block: the image of `S` by quotient-coordinate subtraction of `t`.
- Translation invariance of the torus law: `freeSquareTorusPMF_toReal_translate`.
- Conclusion: the entropy of every finite translated orientation record agrees with the
  original record entropy.

`squareTorusMatchingEntropy_le_blockCover`:

```lean
theorem squareTorusMatchingEntropy_le_blockCover {ι : Type*}
    (n : ℕ) (w : LiquidHoneycombWeights) (I : Finset ι)
    (B : ι → Finset (HexCoord ⧸ squareHoneycombPeriod n))
    (R : Finset (HexCoord ⧸ squareHoneycombPeriod n))
    (hcover : I.biUnion B ∪ R = Finset.univ) :
    squareTorusMatchingEntropy n w ≤
      (∑ i ∈ I, squareTorusRecordEntropy n w (B i)) +
        (R.card : ℝ) * Real.log 3
```

- Cover: `hcover` decomposes the black vertices into a finite family of block records and a
  leftover record.
- Leftover alphabet: each site has three orientations, so its entropy is at most
  `|R| log 3`.
- Conclusion: the full torus entropy is at most the sum of tile entropies plus the leftover
  entropy budget.

`squareTorusMatchingEntropy_le_repeatedBlockCover`:

```lean
theorem squareTorusMatchingEntropy_le_repeatedBlockCover {ι : Type*}
    (n : ℕ) (w : LiquidHoneycombWeights) (I : Finset ι)
    (B : ι → Finset (HexCoord ⧸ squareHoneycombPeriod n))
    (R : Finset (HexCoord ⧸ squareHoneycombPeriod n))
    (hcover : I.biUnion B ∪ R = Finset.univ) (hblock : ℝ)
    (htranslate : ∀ i ∈ I, squareTorusRecordEntropy n w (B i) = hblock) :
    squareTorusMatchingEntropy n w ≤ (I.card : ℝ) * hblock +
      (R.card : ℝ) * Real.log 3
```

- Repeated block entropy: `htranslate`, discharged for torus translations by
  `squareTorusRecordEntropy_translate`.
- Conclusion: the finite upper tiling estimate in terms of tile count, one block entropy, and
  the uncovered-site budget. The specific square-grid tile construction and its boundary-card
  estimate are separate geometric sublemmas.

`squareTorusMatchingBlackAssignmentEquiv`:

```lean
noncomputable def squareTorusMatchingBlackAssignmentEquiv (n : ℕ) :
    SquareTorusOrientationMatching n ≃
      {o : (HexCoord ⧸ squareHoneycombPeriod n) → Fin 3 //
        Function.Injective (squareTorusBlackToWhite n o)}
```

- Torus matching: a field on black and white quotient vertices satisfying the perfect-matching
  involution condition.
- Black assignment: the orientation chosen at each black quotient vertex.
- Admissibility: injectivity of the map sending each black site to its chosen white endpoint.
- Conclusion: the black record identifies torus matchings exactly with admissible orientation
  assignments.

`squareTorusBlackToWhite_injective_iff_of_same_block_collar`:

```lean
theorem squareTorusBlackToWhite_injective_iff_of_same_block_collar (n : ℕ)
    (B : Finset (HexCoord ⧸ squareHoneycombPeriod n))
    (o o' : (HexCoord ⧸ squareHoneycombPeriod n) → Fin 3)
    (hB : ∀ q, q ∈ B → o q = o' q)
    (hC : ∀ q, q ∈ squareTorusBlackContactBoundary n B → o q = o' q)
    (hout : ∀ q r, q ∉ B → r ∉ B →
      squareTorusBlackToWhite n o q = squareTorusBlackToWhite n o r → q = r)
    (hout' : ∀ q r, q ∉ B → r ∉ B →
      squareTorusBlackToWhite n o' q = squareTorusBlackToWhite n o' r → q = r) :
    Function.Injective (squareTorusBlackToWhite n o) ↔
      Function.Injective (squareTorusBlackToWhite n o')
```

- Block assignment agreement: `hB`.
- One-cell contact collar agreement: `hC`.
- Exterior-only matching constraints: `hout` and `hout'`.
- Conclusion: the compatible-filling constraint agrees for every candidate block assignment.

`squareTorusBlockConditionalFillingProbability_eq_of_matchings_agree_on_collar`:

```lean
theorem squareTorusBlockConditionalFillingProbability_eq_of_matchings_agree_on_collar
    (n : ℕ) (w : LiquidHoneycombWeights)
    (B : Finset (HexCoord ⧸ squareHoneycombPeriod n))
    (M N : SquareTorusOrientationMatching n)
    (hcollar : ∀ q, q ∈ squareTorusBlackContactBoundary n B →
      M.val (q, true) = N.val (q, true)) (η : B → Fin 3) :
    squareTorusBlockConditionalFillingProbability w B
        (squareTorusMatchingExteriorRecord B M) η =
      squareTorusBlockConditionalFillingProbability w B
        (squareTorusMatchingExteriorRecord B N) η
```

- Exterior configurations: the restrictions of the two supported torus matchings to `Bᶜ`.
- Collar agreement: `hcollar`.
- Candidate block record: `η`.
- Normalized filling ratios: ratios of the finite compatible-filling sums defined by
  `squareTorusBlockConditionalFillingProbability`; each denominator is positive by
  `squareTorusBlockFillingWeight_sum_pos_of_matching`.
- Conclusion: the normalized filling ratio is determined by the collar record. Its direct
  identification with the PMF's event-ratio conditional probability is not proved here.

`squareTorusConditionalEntropy_block_given_contactCollar_ge`:

```lean
theorem squareTorusConditionalEntropy_block_given_contactCollar_ge {n : ℕ}
    (w : LiquidHoneycombWeights)
    (B : Finset (HexCoord ⧸ squareHoneycombPeriod n)) :
    conditionalShannonEntropy (squareTorusBlockContactCollarLaw n w B) ≥
      squareTorusRecordEntropy n w B -
        (squareTorusBlackContactBoundary n B).card * Real.log 3
```

- Joint law: the pushforward of the finite torus matching PMF to the block and its contact
  collar orientation records.
- Block entropy: `squareTorusRecordEntropy n w B`.
- Collar alphabet: one `Fin 3` orientation per contact-collar site.
- Conclusion: the conditional block entropy is at least its marginal entropy minus the collar
  cardinality times `log 3`.

These declarations prove the local finite-state matching constraint and its normalized filling
ratio and the finite conditional entropy loss. They do not prove the square-grid collar-card
estimate `4L+4`, the lower chain-rule bound, or the entropy convergence theorem.
-/

end TiltedIsing.Impl.Dimers

end
