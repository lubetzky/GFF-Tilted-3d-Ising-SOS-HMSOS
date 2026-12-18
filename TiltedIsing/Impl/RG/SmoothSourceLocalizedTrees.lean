-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.SmoothSourceScalarComparison
public import TiltedIsing.Impl.RG.Elementary
public import Mathlib.Analysis.InnerProductSpace.ProdL2
import TiltedIsing.Impl.RG.ShortMemoryDeterminantDerivative
import Mathlib.Tactic

/-! # Finite localized tree readouts of the source derivative

The finite truncations include the ultraviolet term. Tree amplitudes
are differentiated before testing the separate source slots. The
positive anchored budgets sum the marks at each scale before the
remaining profile norms are taken.
-/

public section

open Filter Metric
open scoped Topology InnerProductSpace

namespace TiltedIsing.Impl.RG

/-- Finite analytic localized tree data for a scalar source functional.
The summation identity must hold on the source disc. The index can
include the truncation cutoff, and the ultraviolet contribution is
included in the finite sum. -/
structure CoefficientRgSourceAnalyticTreeTruncations
    {F : Finset CoefficientRgEdge} (S : CoefficientRgFiniteSourceFunctional F) where
  Tree : Type
  trees : ℕ → Finset Tree
  term : ℕ → Tree → CoefficientRgFiniteSource F → ℂ
  analytic : ∀ J t, t ∈ trees J → AnalyticOnNhd ℂ (term J t) (ball 0 S.smallerRadius)
  readout : ∀ J x, x ∈ ball 0 S.smallerRadius →
    coefficientRgSourceTruncation F S.ultraviolet S.scaleTerm J x =
      ∑ t ∈ trees J, term J t x

/-- Analyticity of the finite truncation follows locally from the
finite sum of analytic localized tree terms. -/
theorem coefficientRgSourceTruncation_analytic_of_treeTerms
    {F : Finset CoefficientRgEdge} {S : CoefficientRgFiniteSourceFunctional F}
    (T : CoefficientRgSourceAnalyticTreeTruncations S) (J : ℕ) :
    AnalyticOnNhd ℂ (coefficientRgSourceTruncation F S.ultraviolet S.scaleTerm J)
      (ball 0 S.smallerRadius) := by
  have h := (T.trees J).analyticOnNhd_fun_sum (T.analytic J)
  intro x hx
  exact (h x hx).congr ((show Set.EqOn _ _ _ from fun y hy => (T.readout J y hy).symm).eventuallyEq_of_mem
    (isOpen_ball.mem_nhds hx))

/-- The derivative of the finite readout is the finite sum of
the analytic tree derivatives, in the original order of the marks. -/
theorem coefficientRgSourceTruncation_derivative_eq_sum_of_treeTerms
    {F : Finset CoefficientRgEdge} {S : CoefficientRgFiniteSourceFunctional F}
    (T : CoefficientRgSourceAnalyticTreeTruncations S) (J m : ℕ)
    (v : Fin m → CoefficientRgFiniteSource F) :
    iteratedFDeriv ℂ m (coefficientRgSourceTruncation F S.ultraviolet S.scaleTerm J) 0 v =
      ∑ t ∈ T.trees J, iteratedFDeriv ℂ m (T.term J t) 0 v := by
  have h0 := mem_ball_self (x := (0 : CoefficientRgFiniteSource F)) S.smallerRadius_pos
  have hEq : coefficientRgSourceTruncation F S.ultraviolet S.scaleTerm J =ᶠ[𝓝 0]
      fun x => ∑ t ∈ T.trees J, T.term J t x :=
    Set.EqOn.eventuallyEq_of_mem (T.readout J) (isOpen_ball.mem_nhds h0)
  rw [(hEq.iteratedFDeriv ℂ m).eq_of_nhds]
  rw [iteratedFDeriv_fun_sum_apply (n := m) (fun t ht => (T.analytic J t ht 0 h0).contDiffAt)]
  simp only [ContinuousMultilinearMap.sum_apply]

/-- Extract and test a finite sum of localized marked kernels.
Each term retains its anchor. The positive norm sums over all other
labeled occurrences, so contact terms need no disjointness condition.
The scale budgets can carry the short-memory factors of Lemma 5.32 [`lem:marked-source-comparison`] and the integrated-block reserves of §5.7.3 [`sec:height-gaussianity`]. -/
theorem smoothSourceMarkedTreeReadout_norm_le_of_scaleBudgets
    {F : Finset CoefficientRgEdge} {m : ℕ} {I : Type*}
    (scales : Finset ℕ) (trees : ℕ → Finset I)
    (D : ℕ → I → (CoefficientRgFiniteSource F) [×(m+1)]→L[ℂ] ℂ)
    (A : Fin (m+1) → CoefficientRgFiniteSource F)
    {M : ℝ} (hM : 0 ≤ M)
    (hA : ∀ (i : Fin m) x, ‖A i.succ x‖ ≤ M)
    (budget : ℕ → ℝ)
    (hBudget : ∀ k ∈ scales, ∀ x,
      (∑ t ∈ trees k, ∑ y : Fin m → {e // e ∈ F},
        ‖D k t (fun i => Pi.single (Fin.cons (α := fun _ => {e // e ∈ F}) x y i) (1 : ℂ))‖) ≤ budget k) :
    ‖∑ k ∈ scales, ∑ t ∈ trees k, D k t A‖ ≤
      (∑ x : {e // e ∈ F}, ‖A 0 x‖) * (∑ k ∈ scales, budget k) * M ^ m := by
  classical
  let E := {e : CoefficientRgEdge // e ∈ F}
  let K := ∑ k ∈ scales, ∑ t ∈ trees k, D k t
  have hK (x : E) : (∑ y : Fin m → E,
      ‖K (fun i => Pi.single (Fin.cons (α := fun _ => {e // e ∈ F}) x y i) (1 : ℂ))‖) ≤ ∑ k ∈ scales, budget k := by
    let a (y : Fin m → E) (i : Fin (m+1)) : CoefficientRgFiniteSource F := Pi.single (Fin.cons (α := fun _ => {e // e ∈ F}) x y i) (1 : ℂ)
    have h (y : Fin m → E) : ‖K (a y)‖ ≤
        ∑ k ∈ scales, ∑ t ∈ trees k, ‖D k t (a y)‖ := by
      simp only [K, ContinuousMultilinearMap.sum_apply]
      exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun _ _ => norm_sum_le _ _)
    exact (Finset.sum_le_sum fun y _ => h y).trans (by
      rw [Finset.sum_comm]
      exact Finset.sum_le_sum fun k hk => by
        rw [Finset.sum_comm]
        exact hBudget k hk x)
  simpa only [K, ContinuousMultilinearMap.sum_apply] using
    smoothSourceScalarReadout_norm_le_of_anchoredMarkBound K A hM hA hK

/-- A localized marked tree identity on the source disc gives a
bound for the difference of the actual tested scalar shell
derivatives. All source slots are polarized, so repeated marks
remain in both the derivative and the budget. -/
theorem smoothSourceScalarShell_sub_le_of_localizedMarks
    {F : Finset CoefficientRgEdge} {m : ℕ} {I : Type*}
    (S R : CoefficientRgFiniteSourceFunctional F)
    (TS : CoefficientRgSourceAnalyticTreeTruncations S)
    (TR : CoefficientRgSourceAnalyticTreeTruncations R) (j : ℕ)
    (scales : Finset ℕ) (trees : ℕ → Finset I)
    (term : ℕ → I → CoefficientRgFiniteSource F → ℂ)
    {r : ℝ} (hr : 0 < r)
    (hAnalytic : ∀ k ∈ scales, ∀ t ∈ trees k,
      AnalyticOnNhd ℂ (term k t) (ball 0 r))
    (hReadout : ∀ x ∈ ball 0 r, S.scaleTerm j x - R.scaleTerm j x =
      ∑ k ∈ scales, ∑ t ∈ trees k, term k t x)
    (A : Fin (m+1) → CoefficientRgFiniteSource F)
    {M : ℝ} (hM : 0 ≤ M) (hA : ∀ (i : Fin m) x, ‖A i.succ x‖ ≤ M)
    (budget : ℕ → ℝ)
    (hBudget : ∀ k ∈ scales, ∀ x,
      (∑ t ∈ trees k, ∑ y : Fin m → {e // e ∈ F},
        ‖iteratedFDeriv ℂ (m+1) (term k t) 0
          (fun i => Pi.single (Fin.cons (α := fun _ => {e // e ∈ F}) x y i) (1 : ℂ))‖) ≤ budget k) :
    ‖iteratedFDeriv ℂ (m+1) (S.scaleTerm j) 0 A -
      iteratedFDeriv ℂ (m+1) (R.scaleTerm j) 0 A‖ ≤
      (∑ x : {e // e ∈ F}, ‖A 0 x‖) * (∑ k ∈ scales, budget k) * M ^ m := by
  have hSmooth (W : CoefficientRgFiniteSourceFunctional F)
      (TW : CoefficientRgSourceAnalyticTreeTruncations W) :
      ContDiffAt ℂ (m+1 : ℕ) (W.scaleTerm j) 0 := by
    let T := coefficientRgSourceTruncation F W.ultraviolet W.scaleTerm
    have h0 := mem_ball_self (x := (0 : CoefficientRgFiniteSource F)) W.smallerRadius_pos
    have hEq : W.scaleTerm j = T (j+1) - T j := by
      funext x
      simp [T, coefficientRgSourceTruncation, Finset.sum_range_succ]
    rw [hEq]
    exact ((coefficientRgSourceTruncation_analytic_of_treeTerms TW (j+1) 0 h0).sub
      (coefficientRgSourceTruncation_analytic_of_treeTerms TW j 0 h0)).contDiffAt
  have h0 := mem_ball_self (x := (0 : CoefficientRgFiniteSource F)) hr
  have hEq : (S.scaleTerm j - R.scaleTerm j) =ᶠ[𝓝 0]
      (fun x => ∑ k ∈ scales, ∑ t ∈ trees k, term k t x) :=
    Set.EqOn.eventuallyEq_of_mem hReadout (isOpen_ball.mem_nhds h0)
  have hs := iteratedFDeriv_sub_apply (i := m+1) (hSmooth S TS) (hSmooth R TR)
  have hsA := congrArg (fun D => D A) hs
  simp only [ContinuousMultilinearMap.sub_apply] at hsA
  rw [← hsA, (hEq.iteratedFDeriv ℂ (m+1)).eq_of_nhds]
  rw [iteratedFDeriv_fun_sum_apply (n := m+1) (fun k hk =>
    ((trees k).analyticOnNhd_fun_sum (hAnalytic k hk) 0 h0).contDiffAt)]
  simp only [ContinuousMultilinearMap.sum_apply]
  have he (k : ℕ) (hk : k ∈ scales) :
      iteratedFDeriv ℂ (m+1) (fun x => ∑ t ∈ trees k, term k t x) 0 A =
        ∑ t ∈ trees k, iteratedFDeriv ℂ (m+1) (term k t) 0 A := by
    rw [iteratedFDeriv_fun_sum_apply (n := m+1)
      (fun t ht => (hAnalytic k hk t ht 0 h0).contDiffAt)]
    simp only [ContinuousMultilinearMap.sum_apply]
  rw [Finset.sum_congr rfl he]
  exact smoothSourceMarkedTreeReadout_norm_le_of_scaleBudgets scales trees
    (fun k t => iteratedFDeriv ℂ (m+1) (term k t) 0) A hM hA budget hBudget

/-- A positive initial source block integrated against separate profiles
(§5.7.3 [`sec:height-gaussianity`]). Every occurrence is summed with the cell volume.
The relative budget includes its own cell volumes, also for a
diagonal kernel with an inverse cell volume. -/
theorem smoothSourceIntegratedBlock_le_of_anchoredBudget
    {X : Type*} [Fintype X] {m : ℕ} (cell : ℝ) (hc : 0 ≤ cell)
    (K : X → (Fin m → X) → ℝ) (hK : ∀ x y, 0 ≤ K x y)
    (a : Fin (m+1) → X → ℝ) {B M : ℝ} (hM : 0 ≤ M)
    (ha : ∀ i x, 0 ≤ a i x) (haSup : ∀ (i : Fin m) x, a i.succ x ≤ M)
    (hBudget : ∀ x, (∑ y : Fin m → X, cell ^ m * K x y) ≤ B) :
    (∑ x : X, ∑ y : Fin m → X,
      (cell * a 0 x) * (cell ^ m * K x y) * ∏ i : Fin m, a i.succ (y i)) ≤
      (∑ x : X, cell * a 0 x) * B * M ^ m := by
  calc
    _ ≤ ∑ x : X, (cell * a 0 x) * (B * M ^ m) := by
      apply Finset.sum_le_sum
      intro x _
      simp only [mul_assoc (cell * a 0 x), ← Finset.mul_sum]
      apply mul_le_mul_of_nonneg_left _ (mul_nonneg hc (ha _ _))
      calc
        _ ≤ ∑ y : Fin m → X, (cell ^ m * K x y) * M ^ m := by
          apply Finset.sum_le_sum
          intro y _
          apply mul_le_mul_of_nonneg_left _ (mul_nonneg (pow_nonneg hc _) (hK x y))
          calc
            _ ≤ ∏ _i : Fin m, M :=
              Finset.prod_le_prod₀ (fun i _ => ha _ _) (fun i _ => haSup i (y i))
            _ = _ := by simp
        _ ≤ B * M ^ m := by
          rw [← Finset.sum_mul]
          exact mul_le_mul_of_nonneg_right (hBudget x) (pow_nonneg hM _)
    _ = _ := by rw [← Finset.sum_mul, mul_assoc]

/-- Counting a block as one source weakens the local gain
(§5.7.3 [`sec:height-gaussianity`]). The exceptional two-fermion one-source
subtraction already pays one full power. -/
theorem smoothSourceGain_one_le_block (fermions order : ℕ) (h : 1 ≤ order) :
    sourceGain fermions 1 ≤ sourceGain fermions order := by
  rcases h.eq_or_lt with h | h
  · rw [← h]
  · have h₂ : (2 : ℝ) ≤ order := by exact_mod_cast (show 2 ≤ order by omega)
    unfold sourceGain
    split_ifs <;> linarith

/-- Independent branch-height sums remain bounded after pruning to
the initial source blocks (§5.7.3 [`sec:height-gaussianity`]). Every branching
vertex has degree at least two. The bound works for arbitrary
separate height cutoffs, including an empty family of branches. -/
theorem smoothSourcePrunedBranchingSum_le
    {V : Type*} [Fintype V] [DecidableEq V] (degrees caps : V → ℕ) (hdegree : ∀ v, 2 ≤ degrees v)
    (q : ℝ) (hq₀ : 0 ≤ q) (hq₁ : q < 1) :
    (∑ k ∈ Fintype.piFinset (fun v => Finset.range (caps v)),
      ∏ v, q ^ ((degrees v - 1) * k v)) ≤ (1 - q)⁻¹ ^ Fintype.card V := by
  rw [← Finset.prod_univ_sum (fun v => Finset.range (caps v))
    (fun v k => q ^ ((degrees v - 1) * k))]
  calc
    _ ≤ ∏ _v : V, (1-q)⁻¹ := by
      apply Finset.prod_le_prod₀ (fun v _ => Finset.sum_nonneg fun _ _ => pow_nonneg hq₀ _)
      intro v _
      calc
        _ ≤ ∑ k ∈ Finset.range (caps v), q^k := by
          apply Finset.sum_le_sum
          intro k _
          apply pow_right_anti₀ hq₀ hq₁.le
          calc
            k = 1 * k := (one_mul k).symm
            _ ≤ (degrees v - 1) * k := Nat.mul_le_mul_right k (by have := hdegree v; omega)
        _ ≤ (1-q)⁻¹ := by
          rw [← tsum_geometric_of_lt_one hq₀ hq₁]
          exact (summable_geometric_of_lt_one hq₀ hq₁).sum_le_tsum _ (fun _ _ => pow_nonneg hq₀ _)
    _ = _ := by simp

/-- A continuous scalar readout of an analytic cutoff tree map yields an
analytic physical truncation, and its tested source derivatives are
analytic on the same disc. The cutoff analyticity and the readout
identification are the inputs from the analytic truncation construction. -/
theorem coefficientRgSourceTruncation_derivative_analytic_of_cutoffReadout
    {F : Finset CoefficientRgEdge} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (S : CoefficientRgFiniteSourceFunctional F) (cut : ℕ → CoefficientRgFiniteSource F → E)
    (read : ℕ → E →L[ℂ] ℂ)
    (hAnalyticTruncation : ∀ J, AnalyticOnNhd ℂ (cut J) (ball 0 S.smallerRadius))
    (hReadout : ∀ J x, x ∈ ball 0 S.smallerRadius →
      coefficientRgSourceTruncation F S.ultraviolet S.scaleTerm J x = read J (cut J x))
    (J m : ℕ) (v : Fin m → CoefficientRgFiniteSource F) :
    AnalyticOnNhd ℂ (coefficientRgSourceTruncation F S.ultraviolet S.scaleTerm J)
        (ball 0 S.smallerRadius) ∧
      AnalyticOnNhd ℂ (fun x => iteratedFDeriv ℂ m
        (coefficientRgSourceTruncation F S.ultraviolet S.scaleTerm J) x v)
        (ball 0 S.smallerRadius) := by
  have hCut := (read J).comp_analyticOnNhd (hAnalyticTruncation J)
  have hEq : Set.EqOn (read J ∘ cut J)
      (coefficientRgSourceTruncation F S.ultraviolet S.scaleTerm J)
      (ball 0 S.smallerRadius) := fun x hx => (hReadout J x hx).symm
  have h : AnalyticOnNhd ℂ (coefficientRgSourceTruncation F S.ultraviolet S.scaleTerm J)
      (ball 0 S.smallerRadius) := fun x hx =>
    (hCut x hx).congr (hEq.eventuallyEq_of_mem (isOpen_ball.mem_nhds hx))
  exact ⟨h, (ContinuousMultilinearMap.apply ℂ _ ℂ v).comp_analyticOnNhd (h.iteratedFDeriv m)⟩

/-- Keep one integration per initial source block, regardless of the
block orders. The product is the result of summing over all block
anchors and relative coordinates, including coincident occurrences. -/
theorem smoothSourceIntegratedBlocks_prod_le_of_anchoredBudgets
    {X B : Type*} [Fintype X] [Fintype B] (order : B → ℕ)
    (cell : ℝ) (hc : 0 ≤ cell)
    (K : (b : B) → X → (Fin (order b) → X) → ℝ) (hK : ∀ b x y, 0 ≤ K b x y)
    (a : (b : B) → Fin (order b + 1) → X → ℝ)
    (budget M : B → ℝ) (hM : ∀ b, 0 ≤ M b)
    (ha : ∀ b i x, 0 ≤ a b i x)
    (hSup : ∀ b (i : Fin (order b)) x, a b i.succ x ≤ M b)
    (hBudget : ∀ b x, (∑ y : Fin (order b) → X, cell ^ order b * K b x y) ≤ budget b) :
    (∏ b, ∑ x : X, ∑ y : Fin (order b) → X,
      (cell * a b 0 x) * (cell ^ order b * K b x y) *
        ∏ i : Fin (order b), a b i.succ (y i)) ≤
      ∏ b, (∑ x : X, cell * a b 0 x) * budget b * M b ^ order b := by
  apply Finset.prod_le_prod₀
  · exact fun b _ => Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun y _ =>
      mul_nonneg (mul_nonneg (mul_nonneg hc (ha b 0 x))
        (mul_nonneg (pow_nonneg hc _) (hK b x y)))
        (Finset.prod_nonneg fun i _ => ha b i.succ (y i))
  · exact fun b _ => smoothSourceIntegratedBlock_le_of_anchoredBudget cell hc (K b)
      (hK b) (a b) (hM b) (ha b) (hSup b) (hBudget b)

/-- Test the scalar shell difference once the localized marked expansion
has been pruned to its initial source blocks. The positive domination
hypothesis is at the pruned-tree stage, before the source coordinates
are bounded or the number of marks is absorbed by the stem decay. -/
theorem smoothSourceIntegratedDerivative_of_prunedBlocks
    {F G : Finset CoefficientRgEdge} (S : CoefficientRgFiniteSourceFunctional F)
    (R : CoefficientRgFiniteSourceFunctional G)
    {m : ℕ} (v : Fin m → CoefficientRgFiniteSource F)
    (w : Fin m → CoefficientRgFiniteSource G) (J : ℕ)
    {X B : Type*} [Fintype X] [Fintype B] (order : B → ℕ)
    (cell : ℝ) (hc : 0 ≤ cell)
    (K : (b : B) → X → (Fin (order b) → X) → ℝ) (hK : ∀ b x y, 0 ≤ K b x y)
    (a : (b : B) → Fin (order b + 1) → X → ℝ)
    (budget M : B → ℝ) (hBudget₀ : ∀ b, 0 ≤ budget b) (hM : ∀ b, 0 ≤ M b)
    (ha : ∀ b i x, 0 ≤ a b i x) (hSup : ∀ b (i : Fin (order b)) x, a b i.succ x ≤ M b)
    (hBudget : ∀ b x, (∑ y : Fin (order b) → X, cell ^ order b * K b x y) ≤ budget b)
    {μ C q r : ℝ} (hμ : 0 ≤ μ) (hC : 0 ≤ C) (hq : 0 ≤ q) (hr₀ : 0 ≤ r) (hr₁ : r < 1)
    (hPruned : ∀ ℓ : ℕ, ‖iteratedFDeriv ℂ m (S.scaleTerm (J+ℓ)) 0 v -
      iteratedFDeriv ℂ m (R.scaleTerm (J+ℓ)) 0 w‖ ≤
      (C * μ * q^ℓ * ((1 + (ℓ : ℝ))^2 * r^ℓ)) *
        (∏ b, ∑ x : X, ∑ y : Fin (order b) → X,
          (cell * a b 0 x) * (cell ^ order b * K b x y) *
            ∏ i : Fin (order b), a b i.succ (y i))) :
    ∃ C' : ℝ, 0 ≤ C' ∧ ∀ ℓ : ℕ, ‖iteratedFDeriv ℂ m (S.scaleTerm (J+ℓ)) 0 v -
        iteratedFDeriv ℂ m (R.scaleTerm (J+ℓ)) 0 w‖ ≤
      C' * C * μ * (∏ b, (∑ x : X, cell * a b 0 x) * budget b * M b ^ order b) * q^ℓ := by
  let mass := ∏ b, (∑ x : X, cell * a b 0 x) * budget b * M b ^ order b
  have hMass : 0 ≤ mass := Finset.prod_nonneg fun b _ =>
    mul_nonneg (mul_nonneg (Finset.sum_nonneg fun x _ => mul_nonneg hc (ha b 0 x))
      (hBudget₀ b)) (pow_nonneg (hM b) _)
  have hProd := smoothSourceIntegratedBlocks_prod_le_of_anchoredBudgets order cell hc K hK
    a budget M hM ha hSup hBudget
  obtain ⟨C', hC', h⟩ := smoothSourceDerivative_integratedShell_of_markedBound hq hr₀ hr₁
  refine ⟨C', hC', fun ℓ => ?_⟩
  have hFinal := h S R v w J (C * μ * mass) (by positivity) (fun n => by
    calc
      _ ≤ _ := hPruned n
      _ ≤ _ := (mul_le_mul_of_nonneg_left hProd (by positivity)).trans_eq (by dsimp [mass]; ring)) ℓ
  exact hFinal.trans_eq (by dsimp [mass]; ring)

/-- A covariance mark in a Gram determinant costs one entry difference.
The affine covariance interpolation is represented in the Hilbert direct sum,
so every cofactor has the same Gram bound as at the two endpoints
(the proof of Lemma 5.32 [`lem:marked-source-comparison`]). -/
theorem smoothSourceGramDet_sub_le_of_entryMarks
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] {n : ℕ}
    (l₀ l₁ r₀ r₁ : Fin (n+1) → H) {A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hl₀ : ∀ i, ‖l₀ i‖ ≤ A) (hl₁ : ∀ i, ‖l₁ i‖ ≤ A)
    (hr₀ : ∀ i, ‖r₀ i‖ ≤ B) (hr₁ : ∀ i, ‖r₁ i‖ ≤ B) :
    let G₀ := Matrix.of fun i k => inner ℂ (l₀ i) (r₀ k)
    let G₁ := Matrix.of fun i k => inner ℂ (l₁ i) (r₁ k)
    ‖G₁.det - G₀.det‖ ≤
      ∑ k : Fin (n+1), ∑ i : Fin (n+1), ‖G₁ i k - G₀ i k‖ * (A^n * B^n) := by
  intro G₀ G₁
  let G (t : ℝ) := Matrix.of fun i k => G₀ i k + (t : ℂ) * (G₁ i k - G₀ i k)
  have hG (t : ℝ) (i k : Fin (n+1)) :
      HasDerivAt (fun s => G s i k) (G₁ i k - G₀ i k) t := by
    simpa [G] using ((Complex.ofRealCLM.hasFDerivAt.hasDerivAt (x := t)).mul_const
      (G₁ i k - G₀ i k)).const_add (G₀ i k)
  have h0 : G 0 = G₀ := by ext i k; simp [G]
  have h1 : G 1 = G₁ := by ext i k; simp [G]
  calc
    _ = ‖(G 1).det - (G 0).det‖ := by rw [h0, h1]
    _ ≤ _ := ?_
  apply norm_image_sub_le_of_norm_deriv_le_segment_01' (f := fun s => (G s).det)
    (f' := fun t => deriv (fun s => (G s).det) t)
  · intro t _
    have hd := shortMemoryDeterminant_hasDerivAt G (G₁ - G₀) t (hG t)
    rw [hd.deriv]
    exact hd.hasDerivWithinAt
  · intro t ht
    have ht₀ := ht.1
    have ht₁ := ht.2.le
    let pair (x y : H) : WithLp 2 (H × H) :=
      WithLp.toLp 2 (((Real.sqrt (1-t) : ℝ) : ℂ) • x, ((Real.sqrt t : ℝ) : ℂ) • y)
    have hn {M : ℝ} (hM : 0 ≤ M) {x y : H} (hx : ‖x‖ ≤ M) (hy : ‖y‖ ≤ M) :
        ‖pair x y‖ ≤ M := by
      have hsq : ‖pair x y‖^2 ≤ M^2 := by
        rw [WithLp.prod_norm_sq_eq_of_L2]
        change ‖((Real.sqrt (1-t) : ℝ) : ℂ) • x‖^2 +
          ‖((Real.sqrt t : ℝ) : ℂ) • y‖^2 ≤ M^2
        simp only [norm_smul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
          mul_pow, Real.sq_sqrt (sub_nonneg.mpr ht₁), Real.sq_sqrt ht₀]
        calc
          _ ≤ (1-t) * M^2 + t * M^2 :=
            add_le_add (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hx _) (by linarith))
              (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hy _) ht₀)
          _ = _ := by ring
      exact le_of_pow_le_pow_left₀ two_ne_zero hM hsq
    let l i := pair (l₀ i) (l₁ i)
    let r i := pair (r₀ i) (r₁ i)
    have hGram : G t = Matrix.of fun i k => inner ℂ (l i) (r k) := by
      ext i k
      change G₀ i k + (t : ℂ) * (G₁ i k - G₀ i k) = inner ℂ (l i) (r k)
      rw [WithLp.prod_inner_apply]
      change _ =
        inner ℂ (((Real.sqrt (1-t) : ℝ) : ℂ) • l₀ i) (((Real.sqrt (1-t) : ℝ) : ℂ) • r₀ k) +
        inner ℂ (((Real.sqrt t : ℝ) : ℂ) • l₁ i) (((Real.sqrt t : ℝ) : ℂ) • r₁ k)
      simp only [inner_smul_left, inner_smul_right, Complex.conj_ofReal, ← mul_assoc, ← pow_two,
        ← Complex.ofReal_pow, Real.sq_sqrt (sub_nonneg.mpr ht₁), Real.sq_sqrt ht₀]
      simp only [G₀, G₁, Matrix.of_apply, Complex.ofReal_sub, Complex.ofReal_one]
      ring
    apply (shortMemory_gram_determinant_derivative_bound l r G (G₁-G₀) t (hG t) hGram).trans
    apply Finset.sum_le_sum
    intro k _
    apply Finset.sum_le_sum
    intro i _
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
    calc
      _ ≤ (∏ _a : Fin n, A) * ∏ _a : Fin n, B :=
        mul_le_mul
          (Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) (fun a _ =>
            hn hA (hl₀ (i.succAbove a)) (hl₁ (i.succAbove a))))
          (Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) (fun a _ =>
            hn hB (hr₀ (k.succAbove a)) (hr₁ (k.succAbove a))))
          (Finset.prod_nonneg fun _ _ => norm_nonneg _) (Finset.prod_nonneg fun _ _ => hA)
      _ = _ := by simp

/-- Telescope the actual inverse normalization ratios along a chain
(the proof of Lemma 5.32 [`lem:marked-source-comparison`]). Each difference uses two inverse factors at its
marked scale. Every unmarked scale contributes just one inverse
factor, so no absolute normalization bound enters. -/
theorem smoothSourceNormalizationProduct_sub_le_of_incrementMarks
    (z z' : ℕ → ℂ) {R : ℝ} (hR : 0 ≤ R)
    (hne : ∀ k, 1 + z k ≠ 0) (hne' : ∀ k, 1 + z' k ≠ 0)
    (hz : ∀ k, ‖(1 + z k)⁻¹‖ ≤ R) (hz' : ∀ k, ‖(1 + z' k)⁻¹‖ ≤ R) (n : ℕ) :
    ‖(∏ k ∈ Finset.range n, (1 + z k)⁻¹) -
      (∏ k ∈ Finset.range n, (1 + z' k)⁻¹)‖ ≤
    R^(n+1) * ∑ k ∈ Finset.range n, ‖z k - z' k‖ := by
  have hd (k : ℕ) : ‖(1 + z k)⁻¹ - (1 + z' k)⁻¹‖ ≤ R^2 * ‖z k - z' k‖ := by
    have e : (1 + z k)⁻¹ - (1 + z' k)⁻¹ =
        (1 + z k)⁻¹ * (1 + z' k)⁻¹ * (z' k - z k) := by
      field_simp [hne k, hne' k]
      ring
    rw [e, norm_mul, norm_mul, norm_sub_rev, pow_two]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul (hz k) (hz' k) (norm_nonneg _) hR) (norm_nonneg _)
  have hp (k : ℕ) : ‖∏ j ∈ Finset.range k, (1 + z' j)⁻¹‖ ≤ R^k := by
    rw [norm_prod, ← show (∏ _j ∈ Finset.range k, R) = R^k by simp]
    exact Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) (fun j _ => hz' j)
  induction n with
  | zero => simp
  | succ n ih =>
    let P := ∏ k ∈ Finset.range n, (1 + z k)⁻¹
    let Q := ∏ k ∈ Finset.range n, (1 + z' k)⁻¹
    rw [Finset.prod_range_succ, Finset.prod_range_succ, Finset.sum_range_succ]
    change ‖P * (1 + z n)⁻¹ - Q * (1 + z' n)⁻¹‖ ≤
      R^(n+1+1) * ((∑ k ∈ Finset.range n, ‖z k - z' k‖) + ‖z n - z' n‖)
    rw [show P * (1 + z n)⁻¹ - Q * (1 + z' n)⁻¹ =
      (P - Q) * (1 + z n)⁻¹ + Q * ((1 + z n)⁻¹ - (1 + z' n)⁻¹) by ring]
    apply (norm_add_le _ _).trans
    rw [norm_mul, norm_mul]
    calc
      _ ≤ (R^(n+1) * ∑ k ∈ Finset.range n, ‖z k-z' k‖) * R +
          R^n * (R^2 * ‖z n-z' n‖) :=
        add_le_add (mul_le_mul ih (hz n) (norm_nonneg _) (by positivity))
          (mul_le_mul (hp n) (hd n) (norm_nonneg _) (pow_nonneg hR _))
      _ = _ := by rw [pow_succ R (n+1), pow_succ R n, pow_two R]; ring

/-- The canonical finite tree data of a source functional: the ultraviolet
term and one term for each completed shell. Its readout identity is the
definition of the truncation, so it holds on the whole source space. The
only inputs are analyticity of the ultraviolet term and of each shell on
the smaller disc (Theorem 5.34 [`thm:bulk-source-functional`]; Theorem 5.17 [`thm:conditional-renormalized-trees`]). -/
noncomputable def CoefficientRgSourceAnalyticTreeTruncations.ofShells
    {F : Finset CoefficientRgEdge} (S : CoefficientRgFiniteSourceFunctional F)
    (hUV : AnalyticOnNhd ℂ S.ultraviolet (ball 0 S.smallerRadius))
    (hShell : ∀ j, AnalyticOnNhd ℂ (S.scaleTerm j) (ball 0 S.smallerRadius)) :
    CoefficientRgSourceAnalyticTreeTruncations S where
  Tree := Option ℕ
  trees J := Finset.insertNone (Finset.range J)
  term _ t x := Option.elim t (S.ultraviolet x) (fun j => S.scaleTerm j x)
  analytic J t _ := by
    cases t with
    | none => exact hUV
    | some j => exact hShell j
  readout J x _ := by
    rw [Finset.sum_insertNone]
    rfl

/-- Analyticity of all finite truncations reduces to analyticity of the
ultraviolet term and of each shell. -/
theorem coefficientRgSourceTruncation_analytic_of_shells
    {F : Finset CoefficientRgEdge} (S : CoefficientRgFiniteSourceFunctional F)
    (hUV : AnalyticOnNhd ℂ S.ultraviolet (ball 0 S.smallerRadius))
    (hShell : ∀ j, AnalyticOnNhd ℂ (S.scaleTerm j) (ball 0 S.smallerRadius)) (J : ℕ) :
    AnalyticOnNhd ℂ (coefficientRgSourceTruncation F S.ultraviolet S.scaleTerm J)
      (ball 0 S.smallerRadius) :=
  coefficientRgSourceTruncation_analytic_of_treeTerms
    (CoefficientRgSourceAnalyticTreeTruncations.ofShells S hUV hShell) J

end TiltedIsing.Impl.RG

/-!
## Statements for the internal localized estimates

These are helper statements.

### `coefficientRgSourceTruncation_derivative_analytic_of_cutoffReadout`

```lean
theorem coefficientRgSourceTruncation_derivative_analytic_of_cutoffReadout
    {F : Finset CoefficientRgEdge} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (S : CoefficientRgFiniteSourceFunctional F) (cut : ℕ → CoefficientRgFiniteSource F → E)
    (read : ℕ → E →L[ℂ] ℂ)
    (hAnalyticTruncation : ∀ J, AnalyticOnNhd ℂ (cut J) (ball 0 S.smallerRadius))
    (hReadout : ∀ J x, x ∈ ball 0 S.smallerRadius →
      coefficientRgSourceTruncation F S.ultraviolet S.scaleTerm J x = read J (cut J x))
    (J m : ℕ) (v : Fin m → CoefficientRgFiniteSource F) :
    AnalyticOnNhd ℂ (coefficientRgSourceTruncation F S.ultraviolet S.scaleTerm J)
        (ball 0 S.smallerRadius) ∧
      AnalyticOnNhd ℂ (fun x => iteratedFDeriv ℂ m
        (coefficientRgSourceTruncation F S.ultraviolet S.scaleTerm J) x v)
        (ball 0 S.smallerRadius)
```

- Theorem 5.17 [`thm:conditional-renormalized-trees`]; the proof of Theorem 5.17 [`thm:conditional-renormalized-trees`]. `hAnalyticTruncation` is the named analytic truncation input on the smaller disc. `hReadout` identifies the scalar source projection of each finite cutoff map.
- `J` ranges over finite truncations and `m, v` over separately tested derivative slots. The two conclusions give analyticity of the projected truncation and its tested derivative on that disc.

### `CoefficientRgSourceAnalyticTreeTruncations.ofShells`

```lean
noncomputable def CoefficientRgSourceAnalyticTreeTruncations.ofShells
    {F : Finset CoefficientRgEdge} (S : CoefficientRgFiniteSourceFunctional F)
    (hUV : AnalyticOnNhd ℂ S.ultraviolet (ball 0 S.smallerRadius))
    (hShell : ∀ j, AnalyticOnNhd ℂ (S.scaleTerm j) (ball 0 S.smallerRadius)) :
    CoefficientRgSourceAnalyticTreeTruncations S
```

- Theorem 5.34 [`thm:bulk-source-functional`]. The readout field of the tree data holds by the definition
  of the truncation, so the tree input reduces to analyticity of the
  ultraviolet term and of each shell. These analyticity facts are not fields
  of `CoefficientRgFiniteSourceFunctional`; they belong to the producer of `thm:bulk-source-functional`.

### `smoothSourceGramDet_sub_le_of_entryMarks`

```lean
theorem smoothSourceGramDet_sub_le_of_entryMarks
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] {n : ℕ}
    (l₀ l₁ r₀ r₁ : Fin (n+1) → H) {A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hl₀ : ∀ i, ‖l₀ i‖ ≤ A) (hl₁ : ∀ i, ‖l₁ i‖ ≤ A)
    (hr₀ : ∀ i, ‖r₀ i‖ ≤ B) (hr₁ : ∀ i, ‖r₁ i‖ ≤ B) :
    let G₀ := Matrix.of fun i k => inner ℂ (l₀ i) (r₀ k)
    let G₁ := Matrix.of fun i k => inner ℂ (l₁ i) (r₁ k)
    ‖G₁.det - G₀.det‖ ≤
      ∑ k : Fin (n+1), ∑ i : Fin (n+1), ‖G₁ i k - G₀ i k‖ * (A^n * B^n)
```

- the proof of Lemma 5.32 [`lem:marked-source-comparison`]. `G₀` and `G₁` are the two Gram covariances, and `hl₀, hl₁, hr₀, hr₁` are the ordinary Gram bounds.
- The right side marks one matrix entry and pays for the unmarked cofactor with `A^n * B^n`. This estimate is for each determinant, before summing physical trees.

### `smoothSourceNormalizationProduct_sub_le_of_incrementMarks`

```lean
theorem smoothSourceNormalizationProduct_sub_le_of_incrementMarks
    (z z' : ℕ → ℂ) {R : ℝ} (hR : 0 ≤ R)
    (hne : ∀ k, 1 + z k ≠ 0) (hne' : ∀ k, 1 + z' k ≠ 0)
    (hz : ∀ k, ‖(1 + z k)⁻¹‖ ≤ R) (hz' : ∀ k, ‖(1 + z' k)⁻¹‖ ≤ R) (n : ℕ) :
    ‖(∏ k ∈ Finset.range n, (1 + z k)⁻¹) -
      (∏ k ∈ Finset.range n, (1 + z' k)⁻¹)‖ ≤
    R^(n+1) * ∑ k ∈ Finset.range n, ‖z k - z' k‖
```

- the proof of Lemma 5.32 [`lem:marked-source-comparison`]. `z, z'` are the two increment histories on the chain, reindexed to start at zero. `hne, hne'` guard the inverses and `hz, hz'` bound ordinary factors.
- For every chain length `n`, the marked increment costs one extra inverse factor and is summed over its possible location.

### `smoothSourceIntegratedBlocks_prod_le_of_anchoredBudgets`

```lean
theorem smoothSourceIntegratedBlocks_prod_le_of_anchoredBudgets
    {X B : Type*} [Fintype X] [Fintype B] (order : B → ℕ)
    (cell : ℝ) (hc : 0 ≤ cell)
    (K : (b : B) → X → (Fin (order b) → X) → ℝ) (hK : ∀ b x y, 0 ≤ K b x y)
    (a : (b : B) → Fin (order b + 1) → X → ℝ)
    (budget M : B → ℝ) (hM : ∀ b, 0 ≤ M b)
    (ha : ∀ b i x, 0 ≤ a b i x)
    (hSup : ∀ b (i : Fin (order b)) x, a b i.succ x ≤ M b)
    (hBudget : ∀ b x, (∑ y : Fin (order b) → X, cell ^ order b * K b x y) ≤ budget b) :
    (∏ b, ∑ x : X, ∑ y : Fin (order b) → X,
      (cell * a b 0 x) * (cell ^ order b * K b x y) *
        ∏ i : Fin (order b), a b i.succ (y i)) ≤
      ∏ b, (∑ x : X, cell * a b 0 x) * budget b * M b ^ order b
```

- §5.7.3 [`sec:height-gaussianity`]. `order b + 1` counts occurrences in block `b`. `cell` weights every occurrence, and `hBudget` bounds the relative-coordinate norm.
- The conclusion integrates slot zero once per block and pays for each other slot in supremum norm. Coincident slots are included.

### `smoothSourceIntegratedDerivative_of_prunedBlocks`

```lean
theorem smoothSourceIntegratedDerivative_of_prunedBlocks
    {F G : Finset CoefficientRgEdge} (S : CoefficientRgFiniteSourceFunctional F)
    (R : CoefficientRgFiniteSourceFunctional G)
    {m : ℕ} (v : Fin m → CoefficientRgFiniteSource F)
    (w : Fin m → CoefficientRgFiniteSource G) (J : ℕ)
    {X B : Type*} [Fintype X] [Fintype B] (order : B → ℕ)
    (cell : ℝ) (hc : 0 ≤ cell)
    (K : (b : B) → X → (Fin (order b) → X) → ℝ) (hK : ∀ b x y, 0 ≤ K b x y)
    (a : (b : B) → Fin (order b + 1) → X → ℝ)
    (budget M : B → ℝ) (hBudget₀ : ∀ b, 0 ≤ budget b) (hM : ∀ b, 0 ≤ M b)
    (ha : ∀ b i x, 0 ≤ a b i x) (hSup : ∀ b (i : Fin (order b)) x, a b i.succ x ≤ M b)
    (hBudget : ∀ b x, (∑ y : Fin (order b) → X, cell ^ order b * K b x y) ≤ budget b)
    {μ C q r : ℝ} (hμ : 0 ≤ μ) (hC : 0 ≤ C) (hq : 0 ≤ q) (hr₀ : 0 ≤ r) (hr₁ : r < 1)
    (hPruned : ∀ ℓ : ℕ, ‖iteratedFDeriv ℂ m (S.scaleTerm (J+ℓ)) 0 v -
      iteratedFDeriv ℂ m (R.scaleTerm (J+ℓ)) 0 w‖ ≤
      (C * μ * q^ℓ * ((1 + (ℓ : ℝ))^2 * r^ℓ)) *
        (∏ b, ∑ x : X, ∑ y : Fin (order b) → X,
          (cell * a b 0 x) * (cell ^ order b * K b x y) *
            ∏ i : Fin (order b), a b i.succ (y i))) :
    ∃ C' : ℝ, 0 ≤ C' ∧ ∀ ℓ : ℕ, ‖iteratedFDeriv ℂ m (S.scaleTerm (J+ℓ)) 0 v -
        iteratedFDeriv ℂ m (R.scaleTerm (J+ℓ)) 0 w‖ ≤
      C' * C * μ * (∏ b, (∑ x : X, cell * a b 0 x) * budget b * M b ^ order b) * q^ℓ
```

- §5.7.3 [`sec:height-gaussianity`]. `hPruned` is the named domination of the physical marked shell difference by the pruned expansion. It includes the mark cost `μ` and the stem decay before the marking reserve is spent.
- `hBudget` is the relative norm of each initial block. For every relative scale `ℓ`, the conclusion keeps one integration per block and the surviving decay `q^ℓ`. `C'` is independent of `ℓ`.
-/
