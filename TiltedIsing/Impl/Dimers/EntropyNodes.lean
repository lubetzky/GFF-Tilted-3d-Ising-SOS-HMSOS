-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Dimers.EntropyConditional
import Mathlib.Tactic

/-!
# Boundary-conditioned entropy node

This module assembles the actual finite matching records, geometric boundary budget,
and specific-entropy limit, for the proof of Lemma 5.3 [`lem:entropy-patch`]. The constant precedes every datum.
-/

@[expose] public section

namespace TiltedIsing.Impl.Dimers

open MeasureTheory
open TiltedIsing.Impl.Lozenge

/-- Node `lem:entropy-patch#boundary-conditioned-entropy` (the proof of Lemma 5.3 [`lem:entropy-patch`]).
All probability laws are allowed provided they are translation invariant. The finite
list contains every realizable boundary-crossing edge set, the remaining vertices are
balanced, and the two records determine the matching data of the square. -/
theorem entropyPatch_boundary_conditioned_entropy :
    ∃ C : ℝ, 0 < C ∧ ∀ L : ℕ,
      (∃ S : Finset (Finset (HexVertex × HexVertex)),
        (∀ T : PlaneHoneycombMatching, entropyCrossings L T ∈ S) ∧
        (S.card : ℝ) ≤ Real.exp (C*L)) ∧
      (∀ T : PlaneHoneycombMatching,
        Fintype.card {v : HexVertex // v ∈ entropyInterior L T ∧ v.2 = true} =
          Fintype.card {v : HexVertex // v ∈ entropyInterior L T ∧ v.2 = false} ∧
        (∀ v ∈ entropyInterior L T, T.mate v ∈ entropyInterior L T) ∧
        (∀ v ∈ entropySquare L \ entropyInterior L T, v ∈ entropyBoundary L) ∧
        ∀ c : Bool,
          ((((entropySquare L \ entropyInterior L T).filter fun v => v.2 = c).card) : ℝ) ≤ C*L) ∧
      (∀ T U : PlaneHoneycombMatching,
        entropyInteriorRecord L T = entropyInteriorRecord L U →
        entropyBoundaryRecord L T = entropyBoundaryRecord L U →
        ∀ v ∈ entropySquare L, T.val v = U.val v) ∧
      (∀ (μ : Measure PlaneHoneycombMatching) [IsProbabilityMeasure μ],
        IsTranslationInvariant μ →
        entropyInteriorGivenBoundary μ L = shannonEntropy (entropyJointLaw μ L) -
          recordEntropy μ (entropyBoundaryRecord L) ∧
        matchingSpecificEntropy μ * (L : ℝ)^2 - C*L ≤ entropyInteriorGivenBoundary μ L) := by
  classical
  obtain ⟨C₀,hC₀,hcount⟩ := entropyCrossings_exponential_count
  let C := C₀ + 8*Real.log 4 + 8
  have hlog : 0 ≤ Real.log 4 := by positivity
  have hC₀C : C₀ ≤ C := by dsimp [C]; linarith
  have h8C : 8 ≤ C := by dsimp [C]; linarith
  have hlogC : 8*Real.log 4 ≤ C := by dsimp [C]; linarith
  refine ⟨C, by dsimp [C]; positivity, fun L => ?_⟩
  obtain ⟨S,hS,hcard⟩ := hcount L
  refine ⟨⟨S,hS,hcard.trans ?_⟩, ?_, entropyInterior_boundary_determine L, ?_⟩
  · apply Real.exp_le_exp.mpr
    exact mul_le_mul_of_nonneg_right hC₀C (Nat.cast_nonneg L)
  · intro T
    refine ⟨entropyInterior_balanced L T, entropyInterior_closed L T, ?_, fun c => ?_⟩
    · intro v hv
      obtain ⟨hvQ,hvD⟩ := Finset.mem_sdiff.mp hv
      apply entropyCrossing_boundary L T v hvQ
      intro hin
      exact hvD ((mem_entropyInterior L T v).mpr ⟨hvQ,hin⟩)
    · calc
        _ ≤ ((8*L : ℕ) : ℝ) := by exact_mod_cast entropyInterior_removed_card_le L T c
        _ = 8*(L : ℝ) := by push_cast; rfl
        _ ≤ C*L := mul_le_mul_of_nonneg_right h8C (Nat.cast_nonneg L)
  · intro μ _ hμ
    refine ⟨rfl, ?_⟩
    have hblock := (entropyPatch_block_entropy_lower_bound μ hμ).2 L
    have hjoint := entropyJoint_dominates_block μ L
    have hboundary := (entropyBoundaryRecord_entropy_le μ L).trans
      (mul_le_mul_of_nonneg_right hlogC (Nat.cast_nonneg L))
    unfold entropyInteriorGivenBoundary
    linarith

/-
Statement — entropyPatch_block_entropy_lower_bound

Lean statement, verbatim:

theorem entropyPatch_block_entropy_lower_bound (μ : Measure PlaneHoneycombMatching)
    [IsProbabilityMeasure μ] (hμ : IsTranslationInvariant μ) :
    Tendsto (fun L : ℕ => matchingRectangleEntropy μ L L / (L : ℝ)^2)
      atTop (𝓝 (matchingSpecificEntropy μ)) ∧
    ∀ L : ℕ, matchingSpecificEntropy μ * (L : ℝ)^2 ≤ matchingRectangleEntropy μ L L

* Probability measure: `μ` and `[IsProbabilityMeasure μ]`.
* Translation invariance: `hμ : IsTranslationInvariant μ`, using the cylinder definition.
* Black matching-edge data X_L: `matchingRectangleEntropy μ L L`; its atoms are restrictions
  of `PlaneHoneycombMatching.val` to `entropyRectangle L L`.
* Specific entropy h per fundamental cell: `matchingSpecificEntropy μ`.
* Existence and identification as the limit: the `Tendsto` conjunct; the denominator is `L²`.
* Each block L: the final universal quantifier, including L = 0.
* H_e(X_L) ≥ h L²: the final inequality, with no additional premise or rate.
-/

/-
Statement — entropyPatch_boundary_conditioned_entropy

Lean statement, verbatim:

theorem entropyPatch_boundary_conditioned_entropy :
    ∃ C : ℝ, 0 < C ∧ ∀ L : ℕ,
      (∃ S : Finset (Finset (HexVertex × HexVertex)),
        (∀ T : PlaneHoneycombMatching, entropyCrossings L T ∈ S) ∧
        (S.card : ℝ) ≤ Real.exp (C*L)) ∧
      (∀ T : PlaneHoneycombMatching,
        Fintype.card {v : HexVertex // v ∈ entropyInterior L T ∧ v.2 = true} =
          Fintype.card {v : HexVertex // v ∈ entropyInterior L T ∧ v.2 = false} ∧
        (∀ v ∈ entropyInterior L T, T.mate v ∈ entropyInterior L T) ∧
        (∀ v ∈ entropySquare L \ entropyInterior L T, v ∈ entropyBoundary L) ∧
        ∀ c : Bool,
          ((((entropySquare L \ entropyInterior L T).filter fun v => v.2 = c).card) : ℝ) ≤ C*L) ∧
      (∀ T U : PlaneHoneycombMatching,
        entropyInteriorRecord L T = entropyInteriorRecord L U →
        entropyBoundaryRecord L T = entropyBoundaryRecord L U →
        ∀ v ∈ entropySquare L, T.val v = U.val v) ∧
      (∀ (μ : Measure PlaneHoneycombMatching) [IsProbabilityMeasure μ],
        IsTranslationInvariant μ →
        entropyInteriorGivenBoundary μ L = shannonEntropy (entropyJointLaw μ L) -
          recordEntropy μ (entropyBoundaryRecord L) ∧
        matchingSpecificEntropy μ * (L : ℝ)^2 - C*L ≤ entropyInteriorGivenBoundary μ L)

* Absolute constant: `∃ C : ℝ, 0 < C` occurs before L, samples, and measures.
* Every square size: `∀ L : ℕ`.
* Boundary datum η: `entropyCrossings L T`, containing every edge crossing the square boundary.
* At most exp(CL) possible values: the finite list S contains every η and has the stated card bound.
* Actual region D(η): `entropyInterior L T`; `entropyInterior_eq_of_crossings_eq` proves dependence
  only on η. Its balance is the equality of black/white Fintype cardinalities.
* M is a matching inside D(η): the sampled mate closes on the region (the next conjunct);
  involutivity and adjacency are inherited from the complete sampled matching.
* Only boundary vertices removed: the set-difference containment in `entropyBoundary L`.
* O(L) vertices of each color removed: `∀ c : Bool`, the card inequality with the same absolute C.
* (M, η) determines X_L: the universal implication between the two record equalities and equality
  of all orientations in the square (stronger than equality only at its black vertices).
* η encoding has no extra information: the two directions are proved in
  `entropyCrossings_eq_of_boundaryRecord_eq` and `entropyBoundaryRecord_eq_of_crossings_eq`.
* Translation-invariant probability law: the final quantifiers over μ, its probability instance,
  and `IsTranslationInvariant μ`; no Gibbs property is needed for this entropy inequality.
* H_e(M|η) = H_e(M,η) − H_e(η): the equality in the final conjunction; `entropyJointLaw` is the
  actual joint law and `entropyInteriorGivenBoundary` is conditional Shannon entropy in nats.
* H_e(M|η) ≥ h L² − CL: the last inequality, with the same h as in the block node.
-/

/-
Statement — entropyPatch_determinant_phase

Lean statement, verbatim:

theorem entropyPatch_determinant_phase (L: ℕ) (T: PlaneHoneycombMatching)
 (w: TiltedIsing.Impl.RG.LiquidHoneycombWeights):
 (∃ θ : ℂ, (θ = 1 ∨ θ = -1) ∧
 CommonBipartiteKasteleynPhase (entropyInteriorEnumeration L T).graph
 (fun e => (entropyInteriorKernel L T w e: ℂ)) θ) ∧
 ‖(bipartiteSourceKernel (entropyInteriorEnumeration L T).graph
 (fun e => (entropyInteriorKernel L T w e: ℂ)) 0).det‖ =
 entropyRegionPartition (entropyInteriorEnumeration L T) (entropyInteriorKernel L T w)

* Square and sampled boundary data: `L` and `T`; D(η) is `entropyInterior L T`.
* Source positive normalized liquid weights: `w: LiquidHoneycombWeights`.
* Restricted matrix K_D: the induced graph `(entropyInteriorEnumeration L T).graph` and
 source entries `entropyInteriorKernel L T w`; its enumeration is constructed from T.
* Restricted Kasteleyn signing remains valid: `CommonBipartiteKasteleynPhase`, with θ = ±1.
 This is the relative-sign route, not an assumption about the region.
* All perfect-matching terms have the same phase: the first existential conjunct.
* |det K_D| = Z(D): the second conjunct; the positive partition function is the sum of products
 of the source weights over `BipartitePerfectMatching` of the induced graph.
* No extra proof ingredient: the sampled mate closes on D by `entropyInterior_closed`; balance
 and the indexing are constructed internally, with no phase or no-holes hypothesis.
-/

/-
Selected partition function and the entropy-pressure identity.

The source at §5.1 [`sec:fat-determinant`] asserts
  P = h + ρ_a log a + ρ_b log b + ρ_c log c.
The exact matching-law statement needed by this construction is:

For w : LiquidHoneycombWeights and μ : Measure PlaneHoneycombMatching with
IsProbabilityMeasure μ, IsFreeTorusLocalLimit w μ and IsTranslationInvariant μ,

  freeDimerPressure w = matchingSpecificEntropy μ +
    ∑ i : Fin 3, μ.real {T | T.val (blackVertex (0,0)) = i} *
      Real.log (planeOrientationWeight w i).

Here orientations 0,1,2 have weights c,b,a. KOS06, Theorem 3.5 identifies the thermodynamic torus
pressure but does not by itself state this identity. The identity is not assumed or proved here: it is
`FreeLiquidEntropyPressureInput`, proved by
`freeLiquidEntropyPressure_discharge_of_paritySignInput` (`EntropyTorusEntropyLimit.lean`)
from `HoneycombTorusParitySignInput`, which is `honeycombTorusParitySignInput_holds`.

No selected-partition-function result is claimed in this module.
-/

end TiltedIsing.Impl.Dimers

end
