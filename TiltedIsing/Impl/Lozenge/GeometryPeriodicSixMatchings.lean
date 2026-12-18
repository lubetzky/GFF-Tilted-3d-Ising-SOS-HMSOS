-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Lozenge.GeometryPeriodicCandidates

/-!
# The single exceptional-edge budget on six periodic classes

Source: the proof of Lemma 3.9 [`lem:periodic-unions`]. A class tag distinguishes candidate edges even
where classes overlap. The budget is imposed once on their tagged union.
-/

@[expose] public section

namespace TiltedIsing.Impl.Lozenge

open SimpleGraph

/-- Candidates tagged by class, preserving arbitrary class overlaps. -/
abbrev PeriodicExceptionalCandidate (n Θ₁ Θ₂ : ℕ+) (o : Fin 6 → Fin 3)
    (S : Fin 6 → Finset (QuotientHexVertex (diagonalLattice n Θ₁ Θ₂))) :=
  Σ i : Fin 6, periodicExceptionalCandidates n Θ₁ Θ₂ (o i) (S i)

/-- A tuple of actual perfect matchings of the six quotient class supports. -/
abbrev PeriodicSixSupportMatchings (n Θ₁ Θ₂ : ℕ+)
    (S : Fin 6 → Finset (QuotientHexVertex (diagonalLattice n Θ₁ Θ₂))) :=
  ∀ i : Fin 6, {M : (periodicSupportGraph n Θ₁ Θ₂ (S i)).Subgraph // M.IsPerfectMatching}

/-- Extract the one global tagged exceptional-edge set from the matchings. -/
noncomputable def periodicExceptionalSelection (n Θ₁ Θ₂ : ℕ+) (o : Fin 6 → Fin 3)
    (S : Fin 6 → Finset (QuotientHexVertex (diagonalLattice n Θ₁ Θ₂)))
    (M : PeriodicSixSupportMatchings n Θ₁ Θ₂ S) :
    Finset (PeriodicExceptionalCandidate n Θ₁ Θ₂ o S) := by
  classical
  exact Finset.univ.filter fun e => e.2.val ∈ (M e.1).val.edgeSet

/-- The actual matching tuples with their single total exception budget. -/
abbrev PeriodicBudgetedSixMatchings (n Θ₁ Θ₂ : ℕ+) (o : Fin 6 → Fin 3)
    (S : Fin 6 → Finset (QuotientHexVertex (diagonalLattice n Θ₁ Θ₂))) (m : ℕ) :=
  {M : PeriodicSixSupportMatchings n Θ₁ Θ₂ S //
    (periodicExceptionalSelection n Θ₁ Θ₂ o S M).card ≤ m}

/-- Combined code: one small tagged subset and the binary feedback-edge
choices on each of the six actual remaining graphs. -/
noncomputable def periodicSixMatchingCode (n Θ₁ Θ₂ : ℕ+) (o : Fin 6 → Fin 3)
    (S : Fin 6 → Finset (QuotientHexVertex (diagonalLattice n Θ₁ Θ₂))) (m : ℕ)
    (M : PeriodicBudgetedSixMatchings n Θ₁ Θ₂ o S m) :
    SixUnionSmallSubsets (PeriodicExceptionalCandidate n Θ₁ Θ₂ o S) m ×
      (∀ i : Fin 6, CyclicComponents ((periodicSupportGraph n Θ₁ Θ₂ (S i)).deleteEdges
        (periodicExceptionalCandidates n Θ₁ Θ₂ (o i) (S i) : Set _)) → Bool) :=
  (⟨periodicExceptionalSelection n Θ₁ Θ₂ o S M.val, M.property⟩,
    fun i c => by classical exact decide (cycleFeedbackEdge c ∈ (M.val i).val.edgeSet))

/-- Equality of the global code determines all six matchings, with no
per-class cutoff introduced (the proof of Lemma 3.9 [`lem:periodic-unions`]). -/
theorem periodicSixMatchingCode_injective (n Θ₁ Θ₂ : ℕ+) (o : Fin 6 → Fin 3)
    (S : Fin 6 → Finset (QuotientHexVertex (diagonalLattice n Θ₁ Θ₂))) (m : ℕ) :
    Function.Injective (periodicSixMatchingCode n Θ₁ Θ₂ o S m) := by
  classical
  intro M N h
  apply Subtype.ext
  funext i
  apply perfectMatching_eq_of_exceptional_and_feedback
    (periodicExceptionalCandidates n Θ₁ Θ₂ (o i) (S i))
    (by rw [periodicSupportGraph_delete_candidates]
        exact periodicRemainingGraph_ncard_neighborSet_le_two n Θ₁ Θ₂ (o i) (S i))
  · have hs := congrArg (fun z => z.1.val) h
    ext e
    by_cases he : e ∈ periodicExceptionalCandidates n Θ₁ Θ₂ (o i) (S i)
    · have hh := Finset.ext_iff.mp hs
        (⟨i, ⟨e, he⟩⟩ : PeriodicExceptionalCandidate n Θ₁ Θ₂ o S)
      simpa [periodicSixMatchingCode, periodicExceptionalSelection,
        matchingExceptionalSelection, he] using hh
    · simp [matchingExceptionalSelection, he]
  · intro c
    have hh := congrFun (congrFun (congrArg Prod.snd h) i) c
    simpa only [periodicSixMatchingCode, decide_eq_decide] using hh

/-- The exact six-class matching count before the geometric size and
entropy substitutions. In particular the exceptional binomial sum is
not multiplied six times (the proof of Lemma 3.9 [`lem:periodic-unions`]). -/
theorem periodicBudgetedSixMatchings_card_le (n Θ₁ Θ₂ : ℕ+) (o : Fin 6 → Fin 3)
    (S : Fin 6 → Finset (QuotientHexVertex (diagonalLattice n Θ₁ Θ₂))) (m : ℕ) :
    Nat.card (PeriodicBudgetedSixMatchings n Θ₁ Θ₂ o S m) ≤
      (∑ j ∈ Finset.range (m + 1),
        (∑ i, (periodicExceptionalCandidates n Θ₁ Θ₂ (o i) (S i)).card).choose j) *
      2 ^ (∑ i, Nat.card (CyclicComponents
        (periodicRemainingGraph n Θ₁ Θ₂ (o i) (S i)))) := by
  classical
  have h := Nat.card_le_card_of_injective _ (periodicSixMatchingCode_injective n Θ₁ Θ₂ o S m)
  rw [Nat.card_prod] at h
  have hsmall := sixUnionSmallSubsets_card (PeriodicExceptionalCandidate n Θ₁ Θ₂ o S) m
  have hcand : Fintype.card (PeriodicExceptionalCandidate n Θ₁ Θ₂ o S) =
      ∑ i, (periodicExceptionalCandidates n Θ₁ Θ₂ (o i) (S i)).card := by
    simp [PeriodicExceptionalCandidate, Fintype.card_sigma]
  rw [hcand] at hsmall
  rw [hsmall] at h
  have hbits : Nat.card (∀ i : Fin 6, CyclicComponents
      ((periodicSupportGraph n Θ₁ Θ₂ (S i)).deleteEdges
        (periodicExceptionalCandidates n Θ₁ Θ₂ (o i) (S i) : Set _)) → Bool) =
      2 ^ (∑ i, Nat.card (CyclicComponents
        (periodicRemainingGraph n Θ₁ Θ₂ (o i) (S i)))) := by
    rw [Nat.card_pi]
    simp only [Nat.card_fun, show Nat.card Bool = 2 by simp]
    rw [Finset.prod_pow_eq_pow_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    have he := periodicSupportGraph_delete_candidates n Θ₁ Θ₂ (o i) (S i)
    exact congrArg (fun G => Nat.card (CyclicComponents G)) he
  rwa [hbits] at h

/-- The tagged candidate budget is linear in the total class support,
including all overlaps (the proof of Lemma 3.9 [`lem:periodic-unions`]). -/
theorem periodicExceptionalCandidate_card_le (n Θ₁ Θ₂ : ℕ+) (o : Fin 6 → Fin 3)
    (S : Fin 6 → Finset (QuotientHexVertex (diagonalLattice n Θ₁ Θ₂)))
    (s : ℕ) (hsize : (∑ i, ((S i).card : ℝ)) ≤ 12 * s) :
    (∑ i, (periodicExceptionalCandidates n Θ₁ Θ₂ (o i) (S i)).card) ≤ 36 * s := by
  have h : (∑ i, (periodicExceptionalCandidates n Θ₁ Θ₂ (o i) (S i)).card) ≤
      3 * ∑ i, (S i).card := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ => periodicExceptionalCandidates_card_le n Θ₁ Θ₂ (o i) (S i)
  have hsize' : (∑ i, (S i).card) ≤ 12 * s := by exact_mod_cast hsize
  omega

/-- The global exceptional-set entropy, including the zero endpoint. The
loose candidate budget changes only an absolute constant (the proof of Lemma 3.9 [`lem:periodic-unions`]). -/
theorem periodicExceptional_binomial_bound (s : ℕ) {κ : ℝ} (hκ : 0 ≤ κ) (hκone : κ ≤ 1) :
    TiltedIsing.Impl.binomialSum (κ / 36) (36 * s) ≤
      Real.exp (72 * sixUnionEntropy κ * (s : ℝ)) := by
  by_cases hzero : κ = 0
  · subst κ
    simp [TiltedIsing.Impl.binomialSum]
  · have hκpos : 0 < κ := lt_of_le_of_ne hκ (Ne.symm hzero)
    have hb := TiltedIsing.Impl.binomialEntropyBound (κ / 36) (36 * s)
      (by positivity) (by linarith)
    have hlogκ : Real.log κ ≤ 0 := Real.log_nonpos hκ hκone
    have hlog36 : Real.log (36 : ℝ) ≤ 35 := by
      linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 36)]
    have hlog : Real.log ((κ / 36)⁻¹) = Real.log 36 - Real.log κ := by
      rw [inv_div, Real.log_div (by norm_num) hzero]
    have hlogE : Real.log (Real.exp 1 / κ) = 1 - Real.log κ := by
      rw [Real.log_div (Real.exp_ne_zero _) hzero, Real.log_exp]
    apply hb.trans
    apply Real.exp_le_exp.mpr
    have hinner : 2 * (Real.log 36 - Real.log κ) ≤ 72 * (1 - Real.log κ) := by linarith
    have hcoeff := mul_le_mul_of_nonneg_left hinner hκ
    rw [hlog]
    simp only [Nat.cast_mul, Nat.cast_ofNat]
    dsimp only [sixUnionEntropy]
    rw [hlogE]
    nlinarith [mul_le_mul_of_nonneg_right hcoeff (Nat.cast_nonneg s)]

/-- The actual six-class matching tuples have the source's entropy plus
systole cost. Both the cycle and candidate budgets are proved from the
triangle counts (the proof of Lemma 3.9 [`lem:periodic-unions`]). This is a matching-fiber helper, not
the full periodic pattern enumeration node. -/
theorem periodicSixMatchingBudget_bound (n Θ₁ Θ₂ : ℕ+) (o : Fin 6 → Fin 3)
    (S : Fin 6 → Finset (QuotientHexVertex (diagonalLattice n Θ₁ Θ₂)))
    (s : ℕ) {κ : ℝ} (hκ : 0 ≤ κ) (hκone : κ ≤ 1)
    (hsize : (∑ i, ((S i).card : ℝ)) ≤ 12 * s) :
    (Nat.card (PeriodicBudgetedSixMatchings n Θ₁ Θ₂ o S ⌊κ * s⌋₊) : ℝ) ≤
      Real.exp (72 * sixUnionEntropy κ * s + 24 * (s : ℝ) / flatTorusSystole n Θ₁ Θ₂) := by
  classical
  let k := ∑ i, Nat.card (CyclicComponents
    (periodicRemainingGraph n Θ₁ Θ₂ (o i) (S i)))
  have hc := periodicBudgetedSixMatchings_card_le n Θ₁ Θ₂ o S ⌊κ * s⌋₊
  have hcand := periodicExceptionalCandidate_card_le n Θ₁ Θ₂ o S s hsize
  have hbin : (∑ j ∈ Finset.range (⌊κ * s⌋₊ + 1),
      (∑ i, (periodicExceptionalCandidates n Θ₁ Θ₂ (o i) (S i)).card).choose j) ≤
      ∑ j ∈ Finset.range (⌊κ * s⌋₊ + 1), (36 * s).choose j :=
    Finset.sum_le_sum fun j _ => Nat.choose_le_choose j hcand
  have hreal : (Nat.card (PeriodicBudgetedSixMatchings n Θ₁ Θ₂ o S ⌊κ * s⌋₊) : ℝ) ≤
      TiltedIsing.Impl.binomialSum (κ / 36) (36 * s) * (2 : ℝ) ^ k := by
    have hnat := hc.trans (Nat.mul_le_mul_right (2 ^ k) hbin)
    have hcut : κ / 36 * ((36 * s : ℕ) : ℝ) = κ * s := by push_cast; ring
    unfold TiltedIsing.Impl.binomialSum
    rw [hcut]
    exact_mod_cast hnat
  have hk := (periodicSixClasses_cycle_cost n Θ₁ Θ₂ s o S hsize).1
  have h2 : (2 : ℝ) ≤ Real.exp 2 := by linarith [Real.add_one_le_exp (2 : ℝ)]
  have hpow : (2 : ℝ) ^ k ≤ Real.exp (24 * (s : ℝ) / flatTorusSystole n Θ₁ Θ₂) := by
    calc
      _ ≤ (Real.exp 2) ^ k := pow_le_pow_left₀ (by norm_num) h2 _
      _ = Real.exp ((k : ℝ) * 2) := (Real.exp_nat_mul 2 k).symm
      _ ≤ _ := Real.exp_le_exp.mpr (by
        have hh := mul_le_mul_of_nonneg_right hk (by norm_num : (0 : ℝ) ≤ 2)
        convert hh using 1 <;> ring)
  calc
    _ ≤ TiltedIsing.Impl.binomialSum (κ / 36) (36 * s) * (2 : ℝ) ^ k := hreal
    _ ≤ Real.exp (72 * sixUnionEntropy κ * (s : ℝ)) *
        Real.exp (24 * (s : ℝ) / flatTorusSystole n Θ₁ Θ₂) :=
      mul_le_mul (periodicExceptional_binomial_bound s hκ hκone) hpow
        (by positivity) (Real.exp_nonneg _)
    _ = _ := (Real.exp_add _ _).symm

end TiltedIsing.Impl.Lozenge
