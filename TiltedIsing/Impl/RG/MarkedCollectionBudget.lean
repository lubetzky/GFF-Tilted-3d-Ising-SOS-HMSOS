-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.MarkedWitnessEntropy
public import TiltedIsing.Impl.RG.MarkedActivityBound
import Mathlib.Analysis.SpecialFunctions.Log.Monotone

/-!
# The enhanced marked collection sum

See the proof of Lemma 4.12 [`lem:marked-union-envelopes`]. The summation variables are actual witnesses and actual
finite collections of patterns. In particular a six-class presentation
does not constitute an additional label or witness.
-/

@[expose] public section
namespace TiltedIsing.Impl.RG
open TiltedIsing.Impl.Lozenge Filter Topology
open scoped NNReal
noncomputable section
attribute [local instance] Classical.propDecidable
local instance (n Θ₁ Θ₂ : ℕ+) : DecidableEq (QuotientHexVertex (diagonalLattice n Θ₁ Θ₂)) := Classical.decEq _
local instance (n Θ₁ Θ₂ : ℕ+) : Fintype (QuotientHexVertex (diagonalLattice n Θ₁ Θ₂)) := Fintype.ofFinite _
local instance (K β : ℝ) (n Θ₁ Θ₂ : ℕ+) (k : ℕ)
    (root : QuotientHexVertex (diagonalLattice n Θ₁ Θ₂)) :
    Finite (rootedMarkedWitnesses K β n Θ₁ Θ₂ k root) := by
  unfold rootedMarkedWitnesses
  infer_instance

/-- Witnesses eligible for the absolute insertion at root x and
threshold s, the proof of Lemma 4.12 [`lem:marked-union-envelopes`]; eq. (4.2) [`eq:rg-absolute-insertion`]. -/
def markedWitnessesIn (K β : ℝ) (n Θ₁ Θ₂ : ℕ+)
    (root : QuotientHexVertex (diagonalLattice n Θ₁ Θ₂)) (s : ℕ)
    (U : Finset (Sym2 (QuotientHexVertex (diagonalLattice n Θ₁ Θ₂)))) :=
  Finset.univ.filter fun W => W ∈ markedWitnessFamily K β n Θ₁ Θ₂ ∧
    root ∈ TorusPatterns.lozengePatternSupport W ∧ s ≤ W.card ∧ W ⊆ U

/-- The inner collections of the absolute marked insertion, with the
literal support-overlap and union requirements (eq. (4.2) [`eq:rg-absolute-insertion`]). -/
def markedOverlapCollections (n Θ₁ Θ₂ : ℕ+)
    (W U : Finset (Sym2 (QuotientHexVertex (diagonalLattice n Θ₁ Θ₂)))) :=
  (markedDisjointCollections n Θ₁ Θ₂ U).filter fun F =>
    (∀ P ∈ F, (TorusPatterns.lozengePatternSupport P ∩
      TorusPatterns.lozengePatternSupport W).Nonempty) ∧ W ∪ F.biUnion id = U

/-- The enhanced marked sum in eq. (4.11) [`eq:marked-collection-budget`]. Expanding each factor
retains the thin/fat labels, so this product form counts every label
allocation once while keeping witnesses duplicate-free. -/
def markedEnhancedInsertion (K β : ℝ) (n Θ₁ Θ₂ : ℕ+)
    (root : QuotientHexVertex (diagonalLattice n Θ₁ Θ₂)) (s : ℕ)
    (U : Finset (Sym2 (QuotientHexVertex (diagonalLattice n Θ₁ Θ₂))))
    (ct cf : Finset (Sym2 (QuotientHexVertex (diagonalLattice n Θ₁ Θ₂))) → ℝ≥0)
    (A : ℝ) : ℝ :=
  ∑ W ∈ markedWitnessesIn K β n Θ₁ Θ₂ root s U,
    ∑ F ∈ markedOverlapCollections n Θ₁ Θ₂ W U,
      ∏ P ∈ F, ((ct P : ℝ) * Real.exp (A * P.card / 2) + (cf P : ℝ))

/-- Expanding the enhanced product is exactly the source sum over
thin/fat label allocations (eq. (4.11) [`eq:marked-collection-budget`]).
The powerset chooses which members are labelled thin; no decomposition
or presentation labels are introduced. -/
theorem markedEnhancedProduct_labels {α : Type*} [DecidableEq α]
    (F : Finset α) (ct cf : α → ℝ) (size : α → ℕ) (A : ℝ) :
    (∏ P ∈ F, (ct P * Real.exp (A * size P / 2) + cf P)) =
      ∑ T ∈ F.powerset, Real.exp ((A / 2) * ∑ P ∈ T, (size P : ℝ)) *
        (∏ P ∈ T, ct P) * ∏ P ∈ F \ T, cf P := by
  rw [Finset.prod_add]
  apply Finset.sum_congr rfl
  intro T _
  rw [Finset.prod_mul_distrib, ← Real.exp_sum]
  have hexp : (∑ P ∈ T, A * (size P : ℝ) / 2) =
      (A / 2) * ∑ P ∈ T, (size P : ℝ) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro P _
    ring
  rw [hexp]
  ring

/-- Dropping the overlap and union requirements pays exactly one
disjoint-collection budget for each actual witness, the proof of Lemma 4.12 [`lem:marked-union-envelopes`]. -/
theorem markedEnhancedInsertion_le_witnessFactor (K β : ℝ) (n Θ₁ Θ₂ : ℕ+)
    (root : QuotientHexVertex (diagonalLattice n Θ₁ Θ₂)) (s : ℕ)
    (U : Finset (Sym2 (QuotientHexVertex (diagonalLattice n Θ₁ Θ₂))))
    (hU : TorusPatterns.IsLozengeMatching U)
    (ct cf : Finset (Sym2 (QuotientHexVertex (diagonalLattice n Θ₁ Θ₂))) → ℝ≥0)
    (A ζ : ℝ) (hζ : 0 ≤ ζ) :
    markedEnhancedInsertion K β n Θ₁ Θ₂ root s U ct cf A ≤
      (markedWitnessesIn K β n Θ₁ Θ₂ root s U).card *
        Real.exp ((ζ + 2 * (markedActivitySup n Θ₁ Θ₂
          (markedEnhancedActivity ct cf A) ζ : ℝ)) * U.card) := by
  have hinner (W : Finset (Sym2 (QuotientHexVertex (diagonalLattice n Θ₁ Θ₂)))) :
      (∑ F ∈ markedOverlapCollections n Θ₁ Θ₂ W U,
        ∏ P ∈ F, ((ct P : ℝ) * Real.exp (A * P.card / 2) + (cf P : ℝ))) ≤
      Real.exp ((ζ + 2 * (markedActivitySup n Θ₁ Θ₂
        (markedEnhancedActivity ct cf A) ζ : ℝ)) * U.card) := by
    apply le_trans _ (markedUnionEnvelopes_disjointCollectionBudget n Θ₁ Θ₂ U hU ct cf A ζ hζ)
    apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
    intro F _ _
    positivity
  unfold markedEnhancedInsertion
  exact (Finset.sum_le_sum (fun W _ => hinner W)).trans_eq (by simp)

/-- Rooted counts by size give the source witness factor m exp(εm).
This helper only performs the finite size grouping; its count premise
is discharged by the geometric enumeration below. -/
theorem markedWitnessesIn_card_le_of_rootedCount (K β : ℝ) (n Θ₁ Θ₂ : ℕ+)
    (root : QuotientHexVertex (diagonalLattice n Θ₁ Θ₂)) (s : ℕ)
    (U : Finset (Sym2 (QuotientHexVertex (diagonalLattice n Θ₁ Θ₂))))
    (hB : 1 ≤ Sos.historyBudget β) (ε : ℝ) (hε : 0 ≤ ε)
    (hc : ∀ k : ℕ, Sos.historyBudget β ≤ k →
      (Nat.card (rootedMarkedWitnesses K β n Θ₁ Θ₂ k root) : ℝ) ≤ Real.exp (ε * k)) :
    ((markedWitnessesIn K β n Θ₁ Θ₂ root s U).card : ℝ) ≤
      U.card * Real.exp (ε * U.card) := by
  let S := markedWitnessesIn K β n Θ₁ Θ₂ root s U
  have hsize (W) (hW : W ∈ S) : 1 ≤ W.card ∧ W.card ≤ U.card := by
    have hm := (Finset.mem_filter.mp hW).2
    have hmin := (markedWitnessFamily_properties hm.1).1
    refine ⟨?_, Finset.card_le_card hm.2.2.2⟩
    have hh : (1 : ℝ) ≤ W.card := hB.trans hmin
    exact_mod_cast hh
  have hfiber (k : ℕ) :
      ((S.filter (fun W => W.card = k)).card : ℝ) ≤ Real.exp (ε * U.card) := by
    by_cases hne : (S.filter (fun W => W.card = k)).Nonempty
    · obtain ⟨W, hW⟩ := hne
      obtain ⟨hWS, hWk⟩ := Finset.mem_filter.mp hW
      have hkB : Sos.historyBudget β ≤ k := by
        rw [← hWk]
        exact (markedWitnessFamily_properties (Finset.mem_filter.mp hWS).2.1).1
      have hkU : k ≤ U.card := hWk ▸ (hsize W hWS).2
      let f : ↥(S.filter (fun W => W.card = k)) →
          rootedMarkedWitnesses K β n Θ₁ Θ₂ k root := fun Q =>
        ⟨Q.val, (Finset.mem_filter.mp (Finset.mem_filter.mp Q.property).1).2.1,
          (Finset.mem_filter.mp Q.property).2,
          (Finset.mem_filter.mp (Finset.mem_filter.mp Q.property).1).2.2.1⟩
      have hinj : Function.Injective f := by
        intro V W he
        have hv : V.val = W.val := congrArg
          (fun Q : rootedMarkedWitnesses K β n Θ₁ Θ₂ k root => Q.val) he
        exact Subtype.ext hv
      have hcard := Nat.card_le_card_of_injective f hinj
      have hcard' : (S.filter (fun W => W.card = k)).card ≤
          Nat.card (rootedMarkedWitnesses K β n Θ₁ Θ₂ k root) := by
        simpa only [Nat.card_eq_fintype_card, Fintype.card_coe] using hcard
      exact (Nat.cast_le.mpr hcard').trans ((hc k hkB).trans
        (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hkU) hε)))
    · simp only [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty, Nat.cast_zero]
      exact Real.exp_nonneg _
  have hgroup : (∑ W ∈ S, (1 : ℝ)) =
      ∑ k ∈ Finset.Icc 1 U.card, ∑ W ∈ S with W.card = k, (1 : ℝ) := by
    exact (Finset.sum_fiberwise_of_maps_to
      (fun W hW => Finset.mem_Icc.mpr (hsize W hW)) (fun _ => (1 : ℝ))).symm
  calc
    (S.card : ℝ) = ∑ W ∈ S, (1 : ℝ) := by simp
    _ = _ := hgroup
    _ ≤ ∑ k ∈ Finset.Icc 1 U.card, Real.exp (ε * U.card) := by
      apply Finset.sum_le_sum
      intro k _
      simpa using hfiber k
    _ = _ := by simp

/-- The elementary logarithmic payment in the proof of Lemma 4.12 [`lem:marked-union-envelopes`]. -/
theorem markedWitnessFactor_le (B m ε : ℝ) (hB : Real.exp 1 ≤ B) (hm : B ≤ m) :
    m * Real.exp (ε * m) ≤ Real.exp ((ε + Real.log B / B) * m) := by
  have hBp : 0 < B := (Real.exp_pos 1).trans_le hB
  have hmp : 0 < m := hBp.trans_le hm
  have hlog := Real.log_div_self_antitoneOn hB (hB.trans hm) hm
  have hpaid : Real.log m ≤ Real.log B / B * m := (div_le_iff₀ hmp).mp hlog
  calc
    _ = Real.exp (Real.log m + ε * m) := by rw [Real.exp_add, Real.exp_log hmp]
    _ ≤ _ := by apply Real.exp_le_exp.mpr; nlinarith

/-- The inequality in eq. (4.11) [`eq:marked-collection-budget`] for the actual witness family.
The coefficient activities are arbitrary nonnegative functions: no
activity bound or witness-count premise is added to this inequality.
Smallness of its exponent for the physical coefficients is the separate
activity-sum dependency, not asserted by this stronger finite estimate. -/
theorem markedCollectionBudget_inequality :
    ∃ C c : ℝ, 1 ≤ C ∧ 0 < c ∧ ∀ K : ℝ, 0 ≤ K →
      Tendsto (markedWitnessUniformRate C c K) atTop (𝓝 0) ∧
      ∀ᶠ β : ℝ in atTop, ∀ (n Θ₁ Θ₂ : ℕ+)
        (root : QuotientHexVertex (diagonalLattice n Θ₁ Θ₂)) (s : ℕ)
        (U : Finset (Sym2 (QuotientHexVertex (diagonalLattice n Θ₁ Θ₂)))),
        TorusPatterns.IsLozengeMatching U →
        Sos.historyRadius β ≤ c * flatTorusSystole n Θ₁ Θ₂ →
        ∀ (ct cf : Finset (Sym2 (QuotientHexVertex (diagonalLattice n Θ₁ Θ₂))) → ℝ≥0)
          (A ζ : ℝ), 0 ≤ ζ →
        markedEnhancedInsertion K β n Θ₁ Θ₂ root s U ct cf A ≤
          Real.exp ((ζ + 2 * (markedActivitySup n Θ₁ Θ₂
            (markedEnhancedActivity ct cf A) ζ : ℝ) + markedWitnessUniformRate C c K β +
              Real.log (Sos.historyBudget β) / Sos.historyBudget β) * U.card) := by
  obtain ⟨C, c, hC, hc, hb⟩ := rootedMarkedWitnesses_uniformEntropy
  refine ⟨C, c, hC, hc, ?_⟩
  intro K hK
  refine ⟨(hb K hK).1, ?_⟩
  have hBtop : Tendsto Sos.historyBudget atTop atTop := by
    rw [funext markedHistoryBudget_eq]
    unfold witnessBudget
    exact witnessPowerScale_atTop (by norm_num : (0 : ℝ) < 1 / 2)
  filter_upwards [(hb K hK).2, hBtop.eventually (eventually_ge_atTop (Real.exp 1))]
    with β hb hB
  intro n Θ₁ Θ₂ root s U hU hsys ct cf A ζ hζ
  by_cases hsize : Sos.historyBudget β ≤ U.card
  swap
  · have hEmpty : markedWitnessesIn K β n Θ₁ Θ₂ root s U = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro W hW
      obtain ⟨_, hmem⟩ := Finset.mem_filter.mp hW
      have hmin := (markedWitnessFamily_properties hmem.1).1
      exact hsize (hmin.trans (Nat.cast_le.mpr (Finset.card_le_card hmem.2.2.2)))
    unfold markedEnhancedInsertion
    rw [hEmpty, Finset.sum_empty]
    exact Real.exp_nonneg _
  have hBpos : 0 < Sos.historyBudget β := (Real.exp_pos 1).trans_le hB
  have hBone : 1 ≤ Sos.historyBudget β := (Real.one_le_exp (by norm_num)).trans hB
  have hroot (k : ℕ) (hk : Sos.historyBudget β ≤ k) :
      (Nat.card (rootedMarkedWitnesses K β n Θ₁ Θ₂ k root) : ℝ) ≤
        Real.exp (markedWitnessUniformRate C c K β * k) := by
    have hkpos : 0 < k := by exact_mod_cast hBpos.trans_le hk
    exact (hb n Θ₁ Θ₂ ⟨k, hkpos⟩ root hsys hk).2
  have hfac := markedWitnessesIn_card_le_of_rootedCount K β n Θ₁ Θ₂ root s U
    hBone (markedWitnessUniformRate C c K β) (abs_nonneg _) hroot
  have hpaid := markedWitnessFactor_le (Sos.historyBudget β) U.card
    (markedWitnessUniformRate C c K β) hB hsize
  have hbudget := markedEnhancedInsertion_le_witnessFactor K β n Θ₁ Θ₂ root s U
    hU ct cf A ζ hζ
  apply hbudget.trans
  apply le_trans (mul_le_mul_of_nonneg_right (hfac.trans hpaid) (Real.exp_nonneg _))
  apply le_of_eq
  rw [← Real.exp_add]
  congr 1
  ring

end
end TiltedIsing.Impl.RG

/-!
## `markedCollectionBudget_inequality`

```lean
theorem markedCollectionBudget_inequality:
 ∃ C c: ℝ, 1 ≤ C ∧ 0 < c ∧ ∀ K: ℝ, 0 ≤ K →
 Tendsto (markedWitnessUniformRate C c K) atTop (𝓝 0) ∧
 ∀ᶠ β : ℝ in atTop, ∀ (n Θ₁ Θ₂ : ℕ+)
 (root: QuotientHexVertex (diagonalLattice n Θ₁ Θ₂)) (s: ℕ)
 (U: Finset (Sym2 (QuotientHexVertex (diagonalLattice n Θ₁ Θ₂)))),
 TorusPatterns.IsLozengeMatching U →
 Sos.historyRadius β ≤ c * flatTorusSystole n Θ₁ Θ₂ →
 ∀ (ct cf: Finset (Sym2 (QuotientHexVertex (diagonalLattice n Θ₁ Θ₂))) → ℝ≥0)
 (A ζ : ℝ), 0 ≤ ζ →
 markedEnhancedInsertion K β n Θ₁ Θ₂ root s U ct cf A ≤
 Real.exp ((ζ + 2 * (markedActivitySup n Θ₁ Θ₂
 (markedEnhancedActivity ct cf A) ζ : ℝ) + markedWitnessUniformRate C c K β +
 Real.log (Sos.historyBudget β) / Sos.historyBudget β) * U.card)
```

* eq. (4.11) [`eq:marked-collection-budget`], inequality clause: markedEnhancedInsertion is the exact witness/overlap/union/disjoint collection sum with the thin exponential enhancement.
* Labels: markedEnhancedProduct_labels proves the product form equals the sum over every thin/fat allocation, with enhancement exp((A/2) times total thin size).
* Witnesses: markedWitnessesIn selects actual members of the family through root, of size at least s, contained in U. Presentations are existential and do not add multiplicity.
* Absolute constants: ∃ C c before K, β and all pattern data.
* Witness rate: Tendsto (markedWitnessUniformRate C c K) atTop (𝓝 0); the function is nonnegative.
* Large β and large torus: ∀ᶠ β; Rβ ≤ cλ.
* Support: U is any partial matching, including empty supports. If |U| < Bβ, the actual witness family in U is empty and the sum is zero. The stronger inequality does not require U to be connected.
* Arbitrary nonnegative labelled activities: ct cf take values in ℝ≥0. Thus this finite inequality also holds for the physical activities, once identified.
* Damping: ζ ≥ 0; enhancement: A. Both include the source choices.
* aβ: the DEFINED markedActivitySup of markedEnhancedActivity, not an assumed upper bound.
* Exponent: ζ + 2aβ + εβ + log(Bβ)/Bβ, exactly as in the source, with εβ = markedWitnessUniformRate C c K β.
* The full source eq. (4.11) [`eq:marked-collection-budget`] also requires this total exponent to tend to zero for the physical coefficients. That clause remains dependent on #activity-sum and is NOT claimed proved here. This declaration delivers only its unconditional finite inequality.
-/

/-!

Approach: group nonzero activities by actual lozenge count, bound their
fibers and sum geometric tails. Apply this to the defined rooted sums and
supremum. Separately use the actual marked-family-to-periodic-family
injection, discharge all enumeration scale restrictions eventually, and
absorb its polynomial prefactor at size Bβ. The source torus restriction
Rβ ≤ cλ absorbs C/λ into a β-only vanishing rate. Count witnesses inside U
by size, use log(m)/m ≤ log(B)/B, and multiply the disjoint-collection
budget. Expanding the enhanced product gives the exact sum over labels.
Small supports have no eligible witness and contribute zero.

Source-node status, without treating proof ingredients as hypotheses:

* `#activity-sum`: the finite size-sum, actual rooted-sum and supremum
  estimates are compiled. The numerical physical mixed thin/fat
  coefficient estimates at Proposition 3.12 [`prop:mixed-envelopes`] are not discharged. The
  `_of_coefficientBounds` theorem is a conditional helper, not this node.
* `#numerical-bounds`: still incomplete. The full physical labelled
  insertion split and the physical activity limit remain to be derived.
* `#fat-support-count`: still incomplete. The marked witnesses now have
  a uniform vanishing rooted rate, but the merged-fat-support six-class
  presentation, fatness transfer, and its count have not been assembled.
* `eq:marked-collection-budget`: its exact finite inequality is compiled
  as `markedCollectionBudget_inequality`, with a proved vanishing witness
  rate and no assumed witness count or activity bound. The source also
  asserts that its TOTAL exponent tends to zero for the physical
  coefficients; that clause belongs to `#activity-sum` and is not part of this statement. Full node
  completion is therefore NOT claimed.
* `lem:marked-union-envelopes`: still incomplete, requiring the preceding
  physical numerical bounds and merged-support geometry.

The remaining
uncertainty is the missing numerical physical-coefficient derivation and
its identification with the existing finite insertion carrier, rather
than an assumption about a count or a geometric representation.

```text
'TiltedIsing.Impl.RG.markedSize_geometricTail' depends on axioms: [propext, Classical.choice, Quot.sound]
'TiltedIsing.Impl.RG.markedSize_sum_le_of_fiberBounds' depends on axioms: [propext, Classical.choice, Quot.sound]
'TiltedIsing.Impl.RG.markedSize_expDenominator' depends on axioms: [propext, Classical.choice, Quot.sound]
'TiltedIsing.Impl.RG.markedSize_thinRatio' depends on axioms: [propext, Classical.choice, Quot.sound]
'TiltedIsing.Impl.RG.markedSize_fatTail' depends on axioms: [propext, Classical.choice, Quot.sound]
'TiltedIsing.Impl.RG.markedSize_fatRatio' depends on axioms: [propext, Classical.choice, Quot.sound]
'TiltedIsing.Impl.RG.markedSize_activitySum_le_of_bounds' depends on axioms: [propext, Classical.choice, Quot.sound]
'TiltedIsing.Impl.RG.markedRootActivity_le_of_coefficientBounds' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'TiltedIsing.Impl.RG.markedActivitySup_le_of_coefficientBounds' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'TiltedIsing.Impl.RG.markedThinRatios_eventually' depends on axioms: [propext, Classical.choice, Quot.sound]
'TiltedIsing.Impl.RG.markedWitnessEntropyRate_tendsto' depends on axioms: [propext, Classical.choice, Quot.sound]
'TiltedIsing.Impl.RG.rootedMarkedWitnesses_entropy' depends on axioms: [propext, Classical.choice, Quot.sound]
'TiltedIsing.Impl.RG.rootedMarkedWitnesses_uniformEntropy' depends on axioms: [propext, Classical.choice, Quot.sound]
'TiltedIsing.Impl.RG.markedEnhancedProduct_labels' depends on axioms: [propext, Classical.choice, Quot.sound]
'TiltedIsing.Impl.RG.markedEnhancedInsertion_le_witnessFactor' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'TiltedIsing.Impl.RG.markedWitnessesIn_card_le_of_rootedCount' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'TiltedIsing.Impl.RG.markedWitnessFactor_le' depends on axioms: [propext, Classical.choice, Quot.sound]
'TiltedIsing.Impl.RG.markedCollectionBudget_inequality' depends on axioms: [propext, Classical.choice, Quot.sound]
```
-/
