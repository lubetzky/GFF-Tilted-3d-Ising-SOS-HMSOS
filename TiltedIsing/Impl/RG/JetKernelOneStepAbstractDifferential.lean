-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.JetKernelOneStepAbstractNorm
public import TiltedIsing.Impl.RG.JetKernelOneStepDifferential
import Mathlib.Tactic

/-!
# Continuous multilinear assembly and the actual marked differential

The carrier interface consists of degree masses and an
exact norm identity for each normalized selected operator. All estimates
are derived from primitive Gram and weighted spatial data; operator bounds
and continuity are conclusions, not fields of the interface.
-/

public section
open Classical
open scoped BigOperators
namespace TiltedIsing.Impl.RG

variable (E F L X H : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F]
  [AddCommGroup X] [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- Exact carrier interface for an abstract signed contraction family.
`term_norm` identifies the carrier norm with the literal weighted norm of
its actual normalized kernel. It is an identity, not the desired bound.
`input_bound` says that the degree masses are dominated by the input norm.
`data` contains only the primitive assumptions listed in `NormData`.
The finite operators need not initially be continuous. -/
structure JetKernelOneStepAbstractFamily (s : ℕ) [Nonempty (Fin s)] (a τ lam : ℝ) where
  degrees : (Fin s → ℕ) → Finset (Fin s → ℕ)
  degrees_subset : ∀ f, degrees f ⊆ Fintype.piFinset (fun i => Finset.range (f i + 1))
  term : (f : Fin s → ℕ) → (e : {e // e ∈ degrees f}) →
    JetKernelOneStepSelections f e.val → MultilinearMap ℂ (fun _ : Fin s => E) F
  mass : (Fin s → E) → Fin s → ℕ → ℝ
  mass_nonneg : ∀ v i f, 0 ≤ mass v i f
  mass_summable : ∀ v i, Summable (mass v i)
  input_bound : ∀ v i, (∑' f, mass v i f) ≤ ‖v i‖
  data : (v : Fin s → E) → (f : Fin s → ℕ) →
    (e : {e // e ∈ degrees f}) → JetKernelOneStepSelections f e.val →
    JetKernelOneStepNormData L X H f e.val (fun i => mass v i (f i)) lam
  term_norm : ∀ v f e S, ‖term f e S v‖ = (data v f e S).norm a τ

variable {E F L X H}
  {s : ℕ} [Nonempty (Fin s)] {a τ lam : ℝ}

/-- Finite selected-operator sum at one complete input-degree vector. -/
@[expose] noncomputable def JetKernelOneStepAbstractFamily.degreeOperator
    (D : JetKernelOneStepAbstractFamily E F L X H s a τ lam) (f : Fin s → ℕ) :
    MultilinearMap ℂ (fun _ : Fin s => E) F :=
  ∑ e, ∑ S, D.term f e S

/-- Triangle inequality at one actual input-degree vector. -/
theorem JetKernelOneStepAbstractFamily.degreeOperator_norm_le
    (D : JetKernelOneStepAbstractFamily E F L X H s a τ lam) (v : Fin s → E) (f : Fin s → ℕ) :
    ‖D.degreeOperator f v‖ ≤ ∑ e, ∑ S, (D.data v f e S).norm a τ := by
  simp only [JetKernelOneStepAbstractFamily.degreeOperator, MultilinearMap.sum_apply]
  exact (norm_sum_le _ _).trans (Finset.sum_le_sum (fun e _ =>
    (norm_sum_le _ _).trans_eq (Finset.sum_congr rfl (fun S _ => D.term_norm v f e S))))

/-- The actual homogeneous operator converges pointwise, and its norm has
the branching coefficient. The source smallness reserve is
used only in proving the bound, never to define the finite operators. -/
theorem JetKernelOneStepAbstractFamily.summable_and_bound [CompleteSpace F]
    (D : JetKernelOneStepAbstractFamily E F L X H s a τ lam)
    (hs : 2 ≤ s) (ha : 0 ≤ a) (hτ : 0 ≤ τ) (hlam : 0 ≤ lam)
    (hreserve : a + 4 * τ ≤ 1) (v : Fin s → E) :
    Summable (fun f => D.degreeOperator f v) ∧
    ‖∑' f, D.degreeOperator f v‖ ≤
      (4 / ((s : ℝ) * (s - 1 : ℕ)) * lam ^ (s - 1) * (1 / 2 : ℝ) ^ s) *
        ∏ i, ‖v i‖ := by
  have hnorm := jetKernelOneStep_abstract_branching_norm hs a τ lam ha hτ hlam hreserve
    (D.mass v) (D.mass_nonneg v) (D.mass_summable v) D.degrees D.degrees_subset (D.data v)
  have habs := hnorm.1.of_nonneg_of_le (fun _ => norm_nonneg _) (D.degreeOperator_norm_le v)
  refine ⟨habs.of_norm, ?_⟩
  calc
    _ ≤ ∑' f, ‖D.degreeOperator f v‖ := norm_tsum_le_tsum_norm habs
    _ ≤ ∑' f, ∑ e, ∑ S, (D.data v f e S).norm a τ :=
      habs.tsum_le_tsum (D.degreeOperator_norm_le v) hnorm.1
    _ ≤ _ := hnorm.2.trans (mul_le_mul_of_nonneg_left
      (Finset.prod_le_prod₀ (fun i _ => tsum_nonneg (D.mass_nonneg v i))
        (fun i _ => D.input_bound v i)) (by positivity))

/-- Infinite degree summation is genuinely multilinear: additivity uses
absolute convergence supplied by the datum bound, not a formal identity
for a divergent series. -/
@[expose] noncomputable def JetKernelOneStepAbstractFamily.multilinear [CompleteSpace F]
    (D : JetKernelOneStepAbstractFamily E F L X H s a τ lam)
    (hs : 2 ≤ s) (ha : 0 ≤ a) (hτ : 0 ≤ τ) (hlam : 0 ≤ lam)
    (hreserve : a + 4 * τ ≤ 1) : MultilinearMap ℂ (fun _ : Fin s => E) F where
  toFun v := ∑' f, D.degreeOperator f v
  map_update_add' v i x y := by
    simp_rw [MultilinearMap.map_update_add]
    exact ((D.summable_and_bound hs ha hτ hlam hreserve _).1.tsum_add
      (D.summable_and_bound hs ha hτ hlam hreserve _).1)
  map_update_smul' v i c x := by
    simp_rw [MultilinearMap.map_update_smul]
    exact tsum_const_smul'' c

/-- Continuity is obtained from the proved datum estimate. -/
@[expose] noncomputable def JetKernelOneStepAbstractFamily.continuous [CompleteSpace F]
    (D : JetKernelOneStepAbstractFamily E F L X H s a τ lam)
    (hs : 2 ≤ s) (ha : 0 ≤ a) (hτ : 0 ≤ τ) (hlam : 0 ≤ lam)
    (hreserve : a + 4 * τ ≤ 1) : ContinuousMultilinearMap ℂ (fun _ : Fin s => E) F :=
  (D.multilinear hs ha hτ hlam hreserve).mkContinuous
    (4 / ((s : ℝ) * (s - 1 : ℕ)) * lam ^ (s - 1) * (1 / 2 : ℝ) ^ s)
    (fun v => (D.summable_and_bound hs ha hτ hlam hreserve v).2)

/-- Operator norm bound derived from the actual signed datum estimates. -/
theorem JetKernelOneStepAbstractFamily.continuous_norm_le [CompleteSpace F]
    (D : JetKernelOneStepAbstractFamily E F L X H s a τ lam)
    (hs : 2 ≤ s) (ha : 0 ≤ a) (hτ : 0 ≤ τ) (hlam : 0 ≤ lam)
    (hreserve : a + 4 * τ ≤ 1) :
    ‖D.continuous hs ha hτ hlam hreserve‖ ≤
      4 / ((s : ℝ) * (s - 1 : ℕ)) * lam ^ (s - 1) * (1 / 2 : ℝ) ^ s :=
  MultilinearMap.mkContinuous_norm_le _ (by positivity) _

/-- For every arity the abstract family consists of the
actual signed selected multilinear operators with primitive Gram/spatial
data. Continuity and the operator estimate have just been derived from
those data. The conclusion identifies the Fréchet derivative of their
actual infinite homogeneous sum with its marked-input series and gives
the exact `4 λ_* N_h(V)` bound. -/
theorem jetKernelOneStep_abstract_hasFDerivAt [CompleteSpace F]
    (D : (k : ℕ) → JetKernelOneStepAbstractFamily E F L X H (k + 2) a τ lam)
    (ha : 0 ≤ a) (hτ : 0 ≤ τ) (hlam : 0 < lam) (hreserve : a + 4 * τ ≤ 1)
    (V : E) (hsmall : lam * ‖V‖ ≤ 1) :
    let B := fun k => (D k).continuous (by omega) ha hτ hlam.le hreserve
    HasFDerivAt (fun W => ∑' k, B k (fun _ => W))
      (∑' k, jetKernelOneStepDiagonalDerivative (B k) V) V ∧
      ‖∑' k, jetKernelOneStepDiagonalDerivative (B k) V‖ ≤ 4 * lam * ‖V‖ := by
  dsimp only
  apply jetKernelOneStep_hasFDerivAt_series_of_operatorBounds _ lam hlam _ V hsmall
  intro k
  apply ((D k).continuous_norm_le (by omega) ha hτ hlam.le hreserve).trans_eq
  rw [jetKernelOneStepMajorant_eq]
  have hk : k + 2 - 1 = k + 1 := by omega
  simp only [hk, Nat.cast_add, Nat.cast_ofNat, Nat.cast_one, one_pow, mul_one]

/-- The nonlinear branching series has the `2 λ_* N_h(V)²` bound, with convergence derived from the primitive datum family. -/
theorem jetKernelOneStep_abstract_nonlinear_norm [CompleteSpace F]
    (D : (k : ℕ) → JetKernelOneStepAbstractFamily E F L X H (k + 2) a τ lam)
    (ha : 0 ≤ a) (hτ : 0 ≤ τ) (hlam : 0 ≤ lam) (hreserve : a + 4 * τ ≤ 1)
    (V : E) (hsmall : lam * ‖V‖ ≤ 1) :
    let B := fun k => (D k).continuous (by omega) ha hτ hlam hreserve
    Summable (fun k => ‖B k (fun _ => V)‖) ∧
      Summable (fun k => B k (fun _ => V)) ∧
      ‖∑' k, B k (fun _ => V)‖ ≤ 2 * lam * ‖V‖ ^ 2 := by
  dsimp only
  apply jetKernelOneStep_sum_bound_of_homogeneous_bounds _ lam ‖V‖ hlam (norm_nonneg V) hsmall
  intro k
  have hh := (D k).continuous_norm_le (by omega) ha hτ hlam hreserve
  have hb := ((D k).continuous (by omega) ha hτ hlam hreserve).le_opNorm (fun _ => V)
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin] at hb
  apply hb.trans
  apply (mul_le_mul_of_nonneg_right hh (pow_nonneg (norm_nonneg V) _)).trans_eq
  rw [jetKernelOneStepMajorant_eq]
  have hk : k + 2 - 1 = k + 1 := by omega
  simp only [hk, Nat.cast_add, Nat.cast_ofNat, Nat.cast_one]

end TiltedIsing.Impl.RG
