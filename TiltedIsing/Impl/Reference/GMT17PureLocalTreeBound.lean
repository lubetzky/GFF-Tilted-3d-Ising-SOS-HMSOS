-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PureLocalTreeVertex
public import TiltedIsing.Impl.RG.FirstTreesSupportSeries
public import TiltedIsing.Impl.RG.FirstTreesActualActivity
import Mathlib.Tactic

/-!
# The cluster bound of the first pure-local step, given the tree-line decay

Sub-step (3) of the construction lemma, at the first step `J = 0`: the coordinate
cumulant bound `PureLocalCumulantBound c0 t 0 L` (GMT17 (6.52) with the tree bound of GMT17 §6.1,
arXiv:1406.7710, and BM04 §2, arXiv:cond-mat/0303319), for `|t|` small uniformly in the volume,
PROVIDED the first-shell position propagator is summable on the sample grid uniformly in `L`
(ingredient (e)). The tree count and the spatial sum over each tree (leaf elimination with the
child-factorial count `Σ_trees Π_v (#children v)! ≤ r! 4^r`) are the project's
`RG.firstTreeLabelledSupportOrder_bound`.

## Statement

* `probeTupleTreeSum_le` (PROVEN, premise = the decay hypothesis `hD`):
 `(L/N)^{2(r+1)} Σ_τ Σ_trees Π_lines Σ 2k ≤ L² · r! · e² (8 D e²)^r` in `ℝ≥0∞`.
* `pureLocalCumulantBound_zero_of_decay` (conditional helper, premise `hD`): for `c₀ > 0`, `L ≥ 1`,
 a sample grid resolving the infrared modes, and
 `hD: ∀ ω j, (L/N)² Σ_{j'} (|G_ω(x_{j'} - x_j)| + |G_ω(x_j - x_{j'})|) ≤ D`
 (`G_ω = positionPropagator c0 L 0 0 ω`), every `t` with
 `|t| · A⁴ · max 1 (8 D e²) < 1` (`A = probeLegConst P c0`, independent of `L`) satisfies
 `PureLocalCumulantBound c0 t 0 L`, with `K = L² e²` and rate `|t| A⁴ max 1 (8De²)`.
 Quantifier order: the constants `A` and `D` are chosen before `L`; `ε` depends only on `A`, `D`.
-/

@[expose] public section

open scoped BigOperators ENNReal

namespace TiltedIsing.Impl.Reference

open TiltedIsing.Impl.RG TiltedIsing.Impl.Grassmann

namespace GMT20Parameters

variable (P : GMT20Parameters) (c0 : ℝ)

theorem mem_vertexSupport {N : ℕ} (a : ProbeSite N) (y : Fin N × Fin N) :
    a ∈ vertexSupport N y ↔ a.1 = y := by
  obtain ⟨a1, a2⟩ := a
  rcases Int.units_eq_one_or a2 with rfl | rfl <;> simp [vertexSupport]

theorem vertexSupport_injective (N : ℕ) : Function.Injective (vertexSupport N) := by
  intro y y' h
  have : ((y, 1) : ProbeSite N) ∈ vertexSupport N y' := by
    rw [← h, mem_vertexSupport]
  exact (mem_vertexSupport _ _).mp this

theorem card_vertexSupport (N : ℕ) (y : Fin N × Fin N) : (vertexSupport N y).card = 2 := by
  unfold vertexSupport
  rw [Finset.card_pair]
  simp only [ne_eq, Prod.mk.injEq, true_and]
  decide

theorem firstTreeSupportEdge_const_mul {X : Type*} (c : ℝ≥0∞) (k : X → X → ℝ≥0∞)
    (S T : Finset X) :
    firstTreeSupportEdge (fun a a' => c * k a a') S T = c * firstTreeSupportEdge k S T := by
  unfold firstTreeSupportEdge
  rw [Finset.mul_sum]
  simp_rw [Finset.mul_sum]

/-- The vertex-support indicator activity. -/
noncomputable def vertexActivity (N : ℕ) (S : Finset (ProbeSite N)) : ℝ≥0∞ := by
  classical
  exact if ∃ y, S = vertexSupport N y then 1 else 0

theorem vertexActivity_vertexSupport (N : ℕ) (y : Fin N × Fin N) :
    vertexActivity N (vertexSupport N y) = 1 := by
  unfold vertexActivity; rw [if_pos ⟨y, rfl⟩]

theorem vertexActivity_bound (N : ℕ) (x : ProbeSite N) :
    (∑' S : {S : Finset (ProbeSite N) // x ∈ S},
      vertexActivity N S.val * TiltedIsing.Impl.rootedTreeExpWeight (ENNReal.ofReal 1) S.val) ≤
      ENNReal.ofReal (Real.exp 2) := by
  have hx : x ∈ vertexSupport N x.1 := (mem_vertexSupport _ _).mpr rfl
  rw [tsum_eq_single ⟨vertexSupport N x.1, hx⟩]
  · rw [vertexActivity_vertexSupport, one_mul, firstTreeExpWeight_ofReal 1 zero_le_one,
      card_vertexSupport]
    norm_num
  · rintro ⟨S, hS⟩ hne
    have h0 : vertexActivity N S = 0 := by
      unfold vertexActivity
      rw [if_neg]
      rintro ⟨y, rfl⟩
      apply hne
      have : x.1 = y := (mem_vertexSupport _ _).mp hS
      subst this
      rfl
    simp [h0]

/-- The row sum of the rescaled tree-line kernel. -/
theorem probeTupleKernel_row_le {L : ℝ} {N : ℕ} {D : ℝ}
    (hD : ∀ (w : ℤˣ) (j : Fin N × Fin N), (L / N) ^ 2 * ∑ j' : Fin N × Fin N,
      (‖P.positionPropagator c0 L 0 0 w (samplePoint L N j' - samplePoint L N j)‖ +
        ‖P.positionPropagator c0 L 0 0 w (samplePoint L N j - samplePoint L N j')‖) ≤ D)
    (a : ProbeSite N) :
    (∑' a' : ProbeSite N, ENNReal.ofReal ((L / N) ^ 2) * (2 * P.probeTupleKernel c0 L N a a')) ≤
      ENNReal.ofReal (2 * D) := by
  have hrow : ∑ a' : ProbeSite N,
      (‖P.probeCovariance c0 L N (probeEquiv N a) (probeEquiv N a')‖ +
        ‖P.probeCovariance c0 L N (probeEquiv N a') (probeEquiv N a)‖) =
      ∑ j' : Fin N × Fin N,
        (‖P.positionPropagator c0 L 0 0 a.2 (samplePoint L N j' - samplePoint L N a.1)‖ +
          ‖P.positionPropagator c0 L 0 0 a.2 (samplePoint L N a.1 - samplePoint L N j')‖) := by
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun j' _ => ?_
    rw [Finset.sum_eq_single a.2]
    · simp [probeCovariance]
    · intro b _ hb
      simp [probeCovariance, hb, Ne.symm hb]
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [tsum_fintype, ← Finset.mul_sum, ← Finset.mul_sum]
  unfold probeTupleKernel
  rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ => by positivity), hrow,
    show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num, ← ENNReal.ofReal_mul (by norm_num),
    ← ENNReal.ofReal_mul (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  have := hD a.2 a.1
  nlinarith [sq_nonneg (L / N)]

/-- **Spatial and tree summation over all tuples** (PROVEN, premise `hD`). -/
theorem probeTupleTreeSum_le {L : ℝ} (hL : 1 ≤ L) {N : ℕ} (hN : 0 < N) {D : ℝ}
    (hD : ∀ (w : ℤˣ) (j : Fin N × Fin N), (L / N) ^ 2 * ∑ j' : Fin N × Fin N,
      (‖P.positionPropagator c0 L 0 0 w (samplePoint L N j' - samplePoint L N j)‖ +
        ‖P.positionPropagator c0 L 0 0 w (samplePoint L N j - samplePoint L N j')‖) ≤ D)
    (r : ℕ) :
    ENNReal.ofReal ((L / N) ^ (2 * (r + 1))) *
      ∑ τ : Fin (r + 1) → Fin N × Fin N,
        ∑ S : {S : Finset (ForestPair (Fin (r + 1))) // S ∈ wickSpanningTrees},
          ∏ j : Fin r, firstTreeSupportEdge (fun a a' => 2 * P.probeTupleKernel c0 L N a a')
            (vertexSupport N (τ (firstTreeLabelledParent S j))) (vertexSupport N (τ j.succ)) ≤
      ENNReal.ofReal (L ^ 2) * ((r.factorial : ℝ≥0∞) * (ENNReal.ofReal (Real.exp 2) *
        (4 * (ENNReal.ofReal (2 * D) * ENNReal.ofReal (Real.exp 2) / ENNReal.ofReal 1)) ^ r)) := by
  set h2 : ℝ≥0∞ := ENNReal.ofReal ((L / N) ^ 2)
  set kt : ProbeSite N → ProbeSite N → ℝ≥0∞ := fun a a' => h2 * (2 * P.probeTupleKernel c0 L N a a')
  set bound : ℝ≥0∞ := (r.factorial : ℝ≥0∞) * (ENNReal.ofReal (Real.exp 2) *
    (4 * (ENNReal.ofReal (2 * D) * ENNReal.ofReal (Real.exp 2) / ENNReal.ofReal 1)) ^ r)
  have hpow : ENNReal.ofReal ((L / N) ^ (2 * (r + 1))) = h2 * h2 ^ r := by
    rw [← ENNReal.ofReal_pow (by positivity), ← ENNReal.ofReal_mul (by positivity), ← pow_mul]
    congr 1; ring
  -- one tree, all tuples
  have htree (S : {S : Finset (ForestPair (Fin (r + 1))) // S ∈ wickSpanningTrees}) :
      h2 ^ r * ∑ τ : Fin (r + 1) → Fin N × Fin N, ∏ j : Fin r,
        firstTreeSupportEdge (fun a a' => 2 * P.probeTupleKernel c0 L N a a')
          (vertexSupport N (τ (firstTreeLabelledParent S j))) (vertexSupport N (τ j.succ)) ≤
      ∑ y : Fin N × Fin N, ∑' T, firstTreeParentSupportTerm (firstTreeLabelledParent S)
        (vertexActivity N) kt ((y, 1) : ProbeSite N) T := by
    rw [Finset.mul_sum]
    have hterm (τ : Fin (r + 1) → Fin N × Fin N) :
        h2 ^ r * ∏ j : Fin r, firstTreeSupportEdge (fun a a' => 2 * P.probeTupleKernel c0 L N a a')
          (vertexSupport N (τ (firstTreeLabelledParent S j))) (vertexSupport N (τ j.succ)) =
        ∑ y : Fin N × Fin N, firstTreeParentSupportTerm (firstTreeLabelledParent S)
          (vertexActivity N) kt ((y, 1) : ProbeSite N) (fun i => vertexSupport N (τ i)) := by
      simp only [firstTreeParentSupportTerm, kt, firstTreeSupportEdge_const_mul,
        Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
        vertexActivity_vertexSupport, mem_vertexSupport, one_pow]
      rw [← Finset.sum_mul]
      simp
    simp_rw [hterm]
    rw [Finset.sum_comm]
    refine Finset.sum_le_sum fun y _ => ?_
    set f : (Fin (r + 1) → Finset (ProbeSite N)) → ℝ≥0∞ := fun T =>
      firstTreeParentSupportTerm (firstTreeLabelledParent S) (vertexActivity N) kt
        ((y, 1) : ProbeSite N) T
    calc ∑ τ : Fin (r + 1) → Fin N × Fin N, f (fun i => vertexSupport N (τ i))
        = ∑' τ : Fin (r + 1) → Fin N × Fin N, f (fun i => vertexSupport N (τ i)) :=
          (tsum_fintype _).symm
      _ ≤ ∑' T, f T := ENNReal.tsum_comp_le_tsum_of_injective
          (fun τ τ' h => funext fun i => vertexSupport_injective N (congrFun h i)) f
  have hbound (y : Fin N × Fin N) :
      ∑ S : {S : Finset (ForestPair (Fin (r + 1))) // S ∈ wickSpanningTrees},
        ∑' T, firstTreeParentSupportTerm (firstTreeLabelledParent S) (vertexActivity N) kt
          ((y, 1) : ProbeSite N) T ≤ bound := by
    have h := firstTreeLabelledSupportOrder_bound r (vertexActivity N) kt 1 one_pos
      (ENNReal.ofReal (2 * D)) (ENNReal.ofReal (Real.exp 2))
      (fun a => P.probeTupleKernel_row_le c0 hD a) (fun a => vertexActivity_bound N a) ((y, 1))
    rw [tsum_fintype, ENNReal.div_le_iff (by simp [Nat.factorial_ne_zero]) (by simp)] at h
    rw [mul_comm] at h
    exact h
  calc ENNReal.ofReal ((L / N) ^ (2 * (r + 1))) *
      ∑ τ : Fin (r + 1) → Fin N × Fin N,
        ∑ S : {S : Finset (ForestPair (Fin (r + 1))) // S ∈ wickSpanningTrees},
          ∏ j : Fin r, firstTreeSupportEdge (fun a a' => 2 * P.probeTupleKernel c0 L N a a')
            (vertexSupport N (τ (firstTreeLabelledParent S j))) (vertexSupport N (τ j.succ))
      = h2 * ∑ S : {S : Finset (ForestPair (Fin (r + 1))) // S ∈ wickSpanningTrees},
          h2 ^ r * ∑ τ : Fin (r + 1) → Fin N × Fin N, ∏ j : Fin r,
            firstTreeSupportEdge (fun a a' => 2 * P.probeTupleKernel c0 L N a a')
              (vertexSupport N (τ (firstTreeLabelledParent S j))) (vertexSupport N (τ j.succ)) := by
        rw [hpow, Finset.sum_comm, mul_assoc, Finset.mul_sum]
    _ ≤ h2 * ∑ S : {S : Finset (ForestPair (Fin (r + 1))) // S ∈ wickSpanningTrees},
          ∑ y : Fin N × Fin N, ∑' T, firstTreeParentSupportTerm (firstTreeLabelledParent S)
            (vertexActivity N) kt ((y, 1) : ProbeSite N) T :=
        by gcongr with S; exact htree S
    _ = h2 * ∑ y : Fin N × Fin N,
          ∑ S : {S : Finset (ForestPair (Fin (r + 1))) // S ∈ wickSpanningTrees},
            ∑' T, firstTreeParentSupportTerm (firstTreeLabelledParent S)
              (vertexActivity N) kt ((y, 1) : ProbeSite N) T := by rw [Finset.sum_comm]
    _ ≤ h2 * ∑ _y : Fin N × Fin N, bound :=
        by gcongr with y; exact hbound y
    _ = ENNReal.ofReal (L ^ 2) * bound := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, nsmul_eq_mul,
          ← mul_assoc]
        congr 1
        have hN' : (0 : ℝ) < N := Nat.cast_pos.mpr hN
        rw [show ((N * N : ℕ) : ℝ≥0∞) = ENNReal.ofReal ((N : ℝ) * N) by
          rw [ENNReal.ofReal_mul hN'.le]; simp, ← ENNReal.ofReal_mul (by positivity)]
        congr 1
        field_simp

/-- **The first-step cluster bound, given the tree-line decay** (conditional helper; premise
`hD`, the uniform `ℓ¹` bound of the first-shell position propagator on the sample grid, which is
ingredient (e)). The constants `K = L² e²` and rate `|t| A⁴ max 1 (8 D e²)` are explicit. -/
theorem pureLocalCumulantBound_zero_of_decay (hc : 0 < c0) {L : ℝ} (hL : 1 ≤ L) {N : ℕ}
    (hN0 : 0 < N) (hN : ∀ n ∈ irModes c0 L, 4 * |n.1| < N ∧ 4 * |n.2| < N) {D : ℝ}
    (hD : ∀ (w : ℤˣ) (j : Fin N × Fin N), (L / N) ^ 2 * ∑ j' : Fin N × Fin N,
      (‖P.positionPropagator c0 L 0 0 w (samplePoint L N j' - samplePoint L N j)‖ +
        ‖P.positionPropagator c0 L 0 0 w (samplePoint L N j - samplePoint L N j')‖) ≤ D)
    {t : ℝ} (ht : |t| * P.probeLegConst c0 ^ 4 * max 1 (8 * D * Real.exp 2) < 1) :
    P.PureLocalCumulantBound c0 t 0 L := by
  have hL0 : L ≠ 0 := by positivity
  have hLpos : 0 < L := by linarith
  have hD0 : 0 ≤ D := by
    refine le_trans ?_ (hD 1 (⟨0, hN0⟩, ⟨0, hN0⟩))
    exact mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => by positivity)
  have h8 : 0 ≤ 8 * D * Real.exp 2 := mul_nonneg (by linarith) (Real.exp_pos 2).le
  set A := P.probeLegConst c0 with hAdef
  set M := max 1 (8 * D * Real.exp 2)
  have hA : 0 ≤ A := by rw [hAdef]; unfold probeLegConst; positivity
  have hM : 1 ≤ M := le_max_left _ _
  refine ⟨L ^ 2 * Real.exp 2, |t| * A ^ 4 * M, by positivity, ht, fun n T => ?_⟩
  rw [P.pureLocalCumulant_zero_eq_probe c0 t hL0 hN0 hN n]
  cases n with
  | zero =>
    have h0 : gaussianCovarianceJointCumulant (P.probeCovariance c0 L N)
        (fun _ : Fin 0 => probeExponent c0 L N t) = 0 := by
      simp [gaussianCovarianceJointCumulant, gaussianJointCumulant]
    rw [h0, map_zero, norm_zero]
    positivity
  | succ r =>
    set a : (Fin (r + 1) → Fin N × Fin N) → ℝ := fun τ =>
      ‖(monomialBasis (irDim c0 L)).coord T (gaussianCovarianceJointCumulant
        (P.probeCovariance c0 L N) (fun i => probeVertex c0 L N (τ i)))‖ with ha
    have hsum : (L / N) ^ (2 * (r + 1)) * ∑ τ, a τ ≤
        A ^ (4 * (r + 1)) * (L ^ 2 * (r.factorial * (Real.exp 2 * (8 * D * Real.exp 2) ^ r))) := by
      have hconv : ENNReal.ofReal (L ^ 2) * ((r.factorial : ℝ≥0∞) * (ENNReal.ofReal (Real.exp 2) *
          (4 * (ENNReal.ofReal (2 * D) * ENNReal.ofReal (Real.exp 2) / ENNReal.ofReal 1)) ^ r)) =
          ENNReal.ofReal (L ^ 2 * (r.factorial * (Real.exp 2 * (8 * D * Real.exp 2) ^ r))) := by
        rw [ENNReal.ofReal_one, div_one, ← ENNReal.ofReal_mul (by linarith),
          show (4 : ℝ≥0∞) = ENNReal.ofReal 4 by norm_num, ← ENNReal.ofReal_mul (by norm_num),
          ← ENNReal.ofReal_pow (by positivity), ← ENNReal.ofReal_mul (by positivity),
          ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity),
          ← ENNReal.ofReal_mul (by positivity)]
        congr 1; ring
      have hE : ENNReal.ofReal ((L / N) ^ (2 * (r + 1)) * ∑ τ, a τ) ≤
          ENNReal.ofReal (A ^ (4 * (r + 1)) *
            (L ^ 2 * (r.factorial * (Real.exp 2 * (8 * D * Real.exp 2) ^ r)))) := by
        rw [ENNReal.ofReal_mul (by positivity),
          ENNReal.ofReal_sum_of_nonneg (fun _ _ => norm_nonneg _),
          ENNReal.ofReal_mul (by positivity), ← hconv]
        calc ENNReal.ofReal ((L / N) ^ (2 * (r + 1))) * ∑ τ, ENNReal.ofReal (a τ)
            ≤ ENNReal.ofReal ((L / N) ^ (2 * (r + 1))) * ∑ τ : Fin (r + 1) → Fin N × Fin N,
                (ENNReal.ofReal (A ^ (4 * (r + 1))) *
                  ∑ S : {S : Finset (ForestPair (Fin (r + 1))) // S ∈ wickSpanningTrees},
                    ∏ j : Fin r, firstTreeSupportEdge
                      (fun a a' => 2 * P.probeTupleKernel c0 L N a a')
                      (vertexSupport N (τ (firstTreeLabelledParent S j)))
                      (vertexSupport N (τ j.succ))) := by
              gcongr with τ
              exact P.coord_probeTupleCumulant_le c0 hc hL hN0 r τ T
          _ = ENNReal.ofReal (A ^ (4 * (r + 1))) * (ENNReal.ofReal ((L / N) ^ (2 * (r + 1))) *
                ∑ τ : Fin (r + 1) → Fin N × Fin N,
                  ∑ S : {S : Finset (ForestPair (Fin (r + 1))) // S ∈ wickSpanningTrees},
                    ∏ j : Fin r, firstTreeSupportEdge
                      (fun a a' => 2 * P.probeTupleKernel c0 L N a a')
                      (vertexSupport N (τ (firstTreeLabelledParent S j)))
                      (vertexSupport N (τ j.succ))) := by
              rw [← Finset.mul_sum]; ring
          _ ≤ _ := mul_le_mul_of_nonneg_left (P.probeTupleTreeSum_le c0 hL hN0 hD r) bot_le
      exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hE
    rw [probeExponent, cumulant_const_smul_sum, map_smul, map_sum, smul_eq_mul, norm_mul,
      norm_pow]
    have hc' : ‖(t : ℂ) * ((L : ℂ) / N) ^ 2‖ = |t| * (L / N) ^ 2 := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_pow, norm_div, Complex.norm_real,
        Complex.norm_natCast, Real.norm_eq_abs, abs_of_pos hLpos]
    rw [hc']
    have hf : (r.factorial : ℝ) ≤ (r + 1).factorial := by
      exact_mod_cast Nat.factorial_le (Nat.le_succ r)
    have hp : (8 * D * Real.exp 2) ^ r ≤ M ^ (r + 1) :=
      (pow_le_pow_left₀ h8 (le_max_right _ _) r).trans (pow_le_pow_right₀ hM (Nat.le_succ r))
    calc (|t| * (L / N) ^ 2) ^ (r + 1) * ‖∑ τ : Fin (r + 1) → Fin N × Fin N,
          (monomialBasis (irDim c0 L)).coord T (gaussianCovarianceJointCumulant
            (P.probeCovariance c0 L N) (fun i => probeVertex c0 L N (τ i)))‖
        ≤ (|t| * (L / N) ^ 2) ^ (r + 1) * ∑ τ, a τ := by
          gcongr; exact norm_sum_le _ _
      _ = |t| ^ (r + 1) * ((L / N) ^ (2 * (r + 1)) * ∑ τ, a τ) := by ring
      _ ≤ |t| ^ (r + 1) * (A ^ (4 * (r + 1)) *
            (L ^ 2 * (r.factorial * (Real.exp 2 * (8 * D * Real.exp 2) ^ r)))) := by
          gcongr
      _ = (L ^ 2 * Real.exp 2) * (|t| ^ (r + 1) * A ^ (4 * (r + 1))) *
            ((r.factorial : ℝ) * (8 * D * Real.exp 2) ^ r) := by ring
      _ ≤ (L ^ 2 * Real.exp 2) * (|t| ^ (r + 1) * A ^ (4 * (r + 1))) *
            (((r + 1).factorial : ℝ) * M ^ (r + 1)) := by gcongr
      _ = L ^ 2 * Real.exp 2 * ((r + 1).factorial : ℝ) * (|t| * A ^ 4 * M) ^ (r + 1) := by ring

/-- A resolving sample size whose grid spacing `L/N` is at most `π/c₀`. -/
theorem exists_sampleSize_spacing (hc : 0 < c0) {L : ℝ} (hL : 0 < L) :
    ∃ N : ℕ, 0 < N ∧ (∀ n ∈ irModes c0 L, 4 * |n.1| < N ∧ 4 * |n.2| < N) ∧
      L ≤ N * (Real.pi / c0) := by
  set R := irBoxRadius c0 L
  have hR : 0 ≤ |R| := abs_nonneg R
  have hN : (((4 * |R| + 1).toNat : ℕ) : ℤ) = 4 * |R| + 1 := Int.toNat_of_nonneg (by linarith)
  refine ⟨(4 * |R| + 1).toNat, ?_, fun n hn => ?_, ?_⟩
  · have : (0 : ℤ) < ((4 * |R| + 1).toNat : ℕ) := by rw [hN]; linarith
    exact_mod_cast this
  · unfold irModes at hn
    rw [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc, Finset.mem_Icc] at hn
    obtain ⟨⟨⟨h1, h2⟩, h3, h4⟩, -⟩ := hn
    rw [hN]
    have hR1 : R ≤ |R| := le_abs_self R
    have ha : |n.1| ≤ |R| := abs_le.mpr ⟨by linarith, by linarith⟩
    have hb : |n.2| ≤ |R| := abs_le.mpr ⟨by linarith, by linarith⟩
    constructor <;> linarith
  · have hRge : c0 * L / (2 * Real.pi) ≤ (R : ℝ) := by
      have := Int.le_ceil (c0 * L / (2 * Real.pi))
      have hRdef : (R : ℝ) = (⌈c0 * L / (2 * Real.pi)⌉ : ℝ) + 1 := by
        simp only [R, irBoxRadius]; push_cast; ring
      linarith
    have hNR : ((4 * |R| + 1 : ℤ) : ℝ) = (((4 * |R| + 1).toNat : ℕ) : ℝ) := by
      rw [← hN]; norm_cast
    have hRabs : (R : ℝ) ≤ ((|R| : ℤ) : ℝ) := by exact_mod_cast le_abs_self R
    rw [← hNR]
    push_cast
    have hpi := Real.pi_pos
    rw [mul_div_assoc', le_div_iff₀ hc]
    have h1 : c0 * L / (2 * Real.pi) * (2 * Real.pi) = c0 * L := by field_simp
    have h2 : c0 * L ≤ (R : ℝ) * (2 * Real.pi) := by
      rw [← h1]; exact mul_le_mul_of_nonneg_right hRge (by positivity)
    have h3 : (R : ℝ) * Real.pi ≤ |(R : ℝ)| * Real.pi :=
      mul_le_mul_of_nonneg_right (le_abs_self _) hpi.le
    have h4 : 0 ≤ |(R : ℝ)| * Real.pi := mul_nonneg (abs_nonneg _) hpi.le
    nlinarith

/-- Ingredient (e) at `J = 0`, as a closed statement: the first-shell position propagator is
summable on every sample grid of spacing at most `π/c₀`, uniformly in the volume
(`(L/N)² Σ_{j'} (|G_ω(x_{j'} - x_j)| + |G_ω(x_j - x_{j'})|) ≤ D`). This is the tree-line decay of
GMT17 §6.1; it is NOT proved here. -/
def FirstShellGridDecay : Prop :=
  ∃ D : ℝ, ∀ L : ℝ, 1 ≤ L → ∀ N : ℕ, 0 < N → L ≤ N * (Real.pi / c0) →
    ∀ (w : ℤˣ) (j : Fin N × Fin N), (L / N) ^ 2 * ∑ j' : Fin N × Fin N,
      (‖P.positionPropagator c0 L 0 0 w (samplePoint L N j' - samplePoint L N j)‖ +
        ‖P.positionPropagator c0 L 0 0 w (samplePoint L N j - samplePoint L N j')‖) ≤ D

/-- **The first-step cluster bound from the grid decay** (conditional helper; premise
`FirstShellGridDecay P c0`): one `ε > 0`, independent of the volume, such that
`PureLocalCumulantBound c0 t 0 L` holds for all `|t| < ε` and all `L ≥ 1`. -/
theorem pureLocalCumulantBound_zero_of_gridDecay (hc : 0 < c0) (h : P.FirstShellGridDecay c0) :
    ∃ ε > 0, ∀ t : ℝ, |t| < ε → ∀ L : ℝ, 1 ≤ L → P.PureLocalCumulantBound c0 t 0 L := by
  obtain ⟨D, hD⟩ := h
  set A := P.probeLegConst c0 with hAdef
  set M := max 1 (8 * D * Real.exp 2)
  have hA : 0 < A := by
    rw [hAdef]; unfold probeLegConst
    exact add_pos_of_nonneg_of_pos (sq_nonneg _) (lt_of_lt_of_le one_pos (le_max_left _ _))
  have hM : 0 < M := lt_of_lt_of_le one_pos (le_max_left _ _)
  refine ⟨1 / (A ^ 4 * M), by positivity, fun t ht L hL => ?_⟩
  obtain ⟨N, hN0, hN, hsp⟩ := exists_sampleSize_spacing c0 hc (by linarith : 0 < L)
  refine P.pureLocalCumulantBound_zero_of_decay c0 hc hL hN0 hN (hD L hL N hN0 hsp) ?_
  have hpos : 0 < A ^ 4 * M := by positivity
  rw [lt_div_iff₀ hpos] at ht
  calc |t| * A ^ 4 * M = |t| * (A ^ 4 * M) := by ring
    _ < 1 := ht

end GMT20Parameters

end TiltedIsing.Impl.Reference
