-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PureLocalGradLimit
import Mathlib.Tactic

/-!
# The summed gradient bound; clauses (i) and (ii) of the construction lemma after the first step

Construction lemma, first integration. The gradient readouts of
`V^{(1)} = pureLocalPotential c0 t 1` are the connected series of the gradient orders
`gradReadoutTerm`; their order-by-order limits are in `GMT17PureLocalGradLimit`. This file proves the
volume-uniform geometric bound of the orders and concludes:

* the summed gradient bound (`sum_norm_gradIntegrand_le`, `norm_gradReadoutTerm_le`): the rooted
 integrand carries the extra factor `‖y‖ ≤ r Π_lines (1 + cd₁ + cd₂)` (root paths), absorbed by the
 weighted tree-line kernel `(1 + cd₁ + cd₂) k` whose row sums are bounded uniformly in the volume
 (`weightedKernel_row_le`: decay of order 3 of the first-shell propagator in the circle distance and
 the image rows); the rooted tree sum (`rootedTreeSum_le`) is the BBF tree count of GMT17 §6.1
 (A. Giuliani, V. Mastropietro, F. L. Toninelli, arXiv:1406.7710) with the root pinned;
* Tannery (`tendsto_gradReadout_pureLocalPotential_one`): both gradient readouts converge, with the
 limit bounded by `B|t|`;
* clause (i) at the first step, `LocalValuesConverge c0 (P.pureLocalPotential c0 t 1)` for small
 `|t|` (`localValuesConverge_pureLocalPotential_one`);
* clause (ii) at the first step, `‖z₁(t)‖ < 1/2` for small `|t|`
 (`norm_pureLocalScalarRatio_one_lt`).

## Statement

* `rootedTreeSum_le` (PROVEN): for any kernel on probe sites with row sums `≤ G`, the rooted tree sum
 over `r`-tuples is at most `r! e² (4 G e²)^r`.
* `weightedKernel_row_le` (PROVEN, premise the order-3 decay `hK`): row sums of the weighted kernel
 `≤ 64 K₃` for `L ≥ 1`, `L/N ≤ 1`.
* `norm_gradReadoutTerm_le` (PROVEN, premise `0 < c₀`): one `D ≥ 0` with
 `‖gradReadoutTerm (r+1) L‖ ≤ 4e² (|t| A₁⁴)^{r+1} (4De²)^r` for all `L ≥ 1` at which the four minimal
 modes are infrared modes.
* `tendsto_gradReadout_pureLocalPotential_one` (PROVEN, premise `0 < c₀`): one `ε > 0` and `B ≥ 0`
 such that for `|t| < ε`, both directions and both chiralities, the gradient readout converges to
 some `x` with `‖x‖ ≤ B|t|`.
* `localValuesConverge_pureLocalPotential_one` (PROVEN, premise `0 < c₀`): clause (i) at
 `J = 1` (the output of the first integration).
* `norm_pureLocalScalarRatio_one_lt` (PROVEN, premise `0 < c₀`): clause (ii) at `J = 1`.
-/

@[expose] public section

open Filter Topology
open scoped BigOperators ENNReal

namespace TiltedIsing.Impl.Reference

open TiltedIsing.Impl.RG TiltedIsing.Impl.Grassmann

namespace GMT20Parameters

open TwoBlock

variable (P : GMT20Parameters) (c0 : ℝ)

/-- **Rooted tree sums with a general kernel** (PROVEN). -/
theorem rootedTreeSum_le {N : ℕ} (k : ProbeSite N → ProbeSite N → ℝ≥0∞) {G : ℝ≥0∞}
    (hrow : ∀ a, (∑' a', k a a') ≤ G) (r : ℕ) (c : Fin N × Fin N) :
    ∑ τ' : Fin r → Fin N × Fin N,
      ∑ S : {S : Finset (ForestPair (Fin (r + 1))) // S ∈ wickSpanningTrees},
        ∏ j : Fin r, firstTreeSupportEdge k
          (vertexSupport N ((Fin.cons c τ' : Fin (r + 1) → Fin N × Fin N)
            (firstTreeLabelledParent S j)))
          (vertexSupport N ((Fin.cons c τ' : Fin (r + 1) → Fin N × Fin N) j.succ)) ≤
      (r.factorial : ℝ≥0∞) * (ENNReal.ofReal (Real.exp 2) *
        (4 * (G * ENNReal.ofReal (Real.exp 2) / ENNReal.ofReal 1)) ^ r) := by
  have hterm : ∀ (S : {S : Finset (ForestPair (Fin (r + 1))) // S ∈ wickSpanningTrees})
      (τ' : Fin r → Fin N × Fin N),
      ∏ j : Fin r, firstTreeSupportEdge k
          (vertexSupport N ((Fin.cons c τ' : Fin (r + 1) → Fin N × Fin N)
            (firstTreeLabelledParent S j)))
          (vertexSupport N ((Fin.cons c τ' : Fin (r + 1) → Fin N × Fin N) j.succ)) =
        firstTreeParentSupportTerm (firstTreeLabelledParent S) (vertexActivity N) k
          ((c, 1) : ProbeSite N)
          (fun i => vertexSupport N ((Fin.cons c τ' : Fin (r + 1) → Fin N × Fin N) i)) := by
    intro S τ'
    have hmem : ((c, 1) : ProbeSite N) ∈
        vertexSupport N ((Fin.cons c τ' : Fin (r + 1) → Fin N × Fin N) 0) := by
      rw [mem_vertexSupport]; rfl
    simp only [firstTreeParentSupportTerm, ite_eq_left hmem, vertexActivity_vertexSupport,
      Finset.prod_const_one, one_mul]
  have htree : ∀ S : {S : Finset (ForestPair (Fin (r + 1))) // S ∈ wickSpanningTrees},
      ∑ τ' : Fin r → Fin N × Fin N, ∏ j : Fin r, firstTreeSupportEdge k
          (vertexSupport N ((Fin.cons c τ' : Fin (r + 1) → Fin N × Fin N)
            (firstTreeLabelledParent S j)))
          (vertexSupport N ((Fin.cons c τ' : Fin (r + 1) → Fin N × Fin N) j.succ)) ≤
        ∑' T, firstTreeParentSupportTerm (firstTreeLabelledParent S) (vertexActivity N) k
          ((c, 1) : ProbeSite N) T := by
    intro S
    simp_rw [hterm S]
    set f : (Fin (r + 1) → Finset (ProbeSite N)) → ℝ≥0∞ := fun T =>
      firstTreeParentSupportTerm (firstTreeLabelledParent S) (vertexActivity N) k
        ((c, 1) : ProbeSite N) T
    have hinj : Function.Injective fun τ' : Fin r → Fin N × Fin N =>
        fun i => vertexSupport N ((Fin.cons c τ' : Fin (r + 1) → Fin N × Fin N) i) := by
      intro τ' τ'' h
      funext i
      have := vertexSupport_injective N (congrFun h i.succ)
      simpa using this
    calc ∑ τ' : Fin r → Fin N × Fin N,
          f (fun i => vertexSupport N ((Fin.cons c τ' : Fin (r + 1) → Fin N × Fin N) i))
        = ∑' τ' : Fin r → Fin N × Fin N,
          f (fun i => vertexSupport N ((Fin.cons c τ' : Fin (r + 1) → Fin N × Fin N) i)) :=
          (tsum_fintype _).symm
      _ ≤ ∑' T, f T := ENNReal.tsum_comp_le_tsum_of_injective hinj f
  have h := firstTreeLabelledSupportOrder_bound r (vertexActivity N) k 1 one_pos G
    (ENNReal.ofReal (Real.exp 2)) hrow (fun a => vertexActivity_bound N a) ((c, 1))
  rw [tsum_fintype, ENNReal.div_le_iff (by simp [Nat.factorial_ne_zero]) (by simp)] at h
  rw [Finset.sum_comm]
  calc _ ≤ ∑ S : {S : Finset (ForestPair (Fin (r + 1))) // S ∈ wickSpanningTrees},
        ∑' T, firstTreeParentSupportTerm (firstTreeLabelledParent S) (vertexActivity N) k
          ((c, 1) : ProbeSite N) T := Finset.sum_le_sum fun S _ => htree S
    _ ≤ _ := by rw [mul_comm] at h; exact h

theorem latticeWeight_circDist_le_imageRow {L : ℝ} (hL : 0 < L) (s : ℝ) :
    ((1 + circDist L s) ^ 2)⁻¹ ≤ imageRow L s := by
  set m₀ := round (s / L)
  have hm : |s - L * m₀| ≤ L / 2 := by
    have h := abs_sub_round (s / L)
    have : s - L * m₀ = L * (s / L - m₀) := by field_simp
    rw [this, abs_mul, abs_of_pos hL]
    nlinarith
  have hcd : circDist L s = |s - L * m₀| := by
    rw [← circDist_sub_int_mul L s m₀, circDist_eq_abs hL.le hm]
  rw [hcd]
  exact (summable_imageRow_terms hL s).le_tsum m₀ (fun j _ => latticeWeight_nonneg _)

/-- The tree-line weight `1 + cd_L(d₁) + cd_L(d₂)` of a pair of sample points. -/
noncomputable def lineWeight (L : ℝ) {N : ℕ} (j j' : Fin N × Fin N) : ℝ :=
  1 + circDist L (samplePoint L N j' - samplePoint L N j).1 +
    circDist L (samplePoint L N j' - samplePoint L N j).2

theorem lineWeight_symm (L : ℝ) {N : ℕ} (j j' : Fin N × Fin N) :
    lineWeight L j j' = lineWeight L j' j := by
  unfold lineWeight
  rw [show samplePoint L N j - samplePoint L N j' = -(samplePoint L N j' - samplePoint L N j) by
    abel, Prod.fst_neg, Prod.snd_neg, circDist_neg, circDist_neg]

theorem lineWeight_nonneg (L : ℝ) {N : ℕ} (j j' : Fin N × Fin N) : 0 ≤ lineWeight L j j' := by
  unfold lineWeight
  linarith [circDist_nonneg L (samplePoint L N j' - samplePoint L N j).1,
    circDist_nonneg L (samplePoint L N j' - samplePoint L N j).2]

/-- One weighted propagator is dominated by the product of image rows (PROVEN). -/
theorem norm_positionPropagator_mul_lineWeight_le {L : ℝ} (hL : 1 ≤ L) {N : ℕ} {K₃ : ℝ}
    (hK : ∀ (w : ℤˣ) (x : ℝ × ℝ), ‖P.positionPropagator c0 L 0 0 w x‖ *
      ((1 + circDist L x.1) ^ 3 * (1 + circDist L x.2) ^ 3) ≤ K₃) (w : ℤˣ)
    (j j' : Fin N × Fin N) :
    ‖P.positionPropagator c0 L 0 0 w (samplePoint L N j' - samplePoint L N j)‖ *
        lineWeight L j j' ≤
      K₃ * (imageRow L (samplePoint L N j' - samplePoint L N j).1 *
        imageRow L (samplePoint L N j' - samplePoint L N j).2) := by
  have hL0 : 0 < L := by linarith
  set d := samplePoint L N j' - samplePoint L N j
  set a := 1 + circDist L d.1
  set b := 1 + circDist L d.2
  have ha : 1 ≤ a := by linarith [circDist_nonneg L d.1]
  have hb : 1 ≤ b := by linarith [circDist_nonneg L d.2]
  have hw : lineWeight L j j' ≤ a * b := by
    show 1 + circDist L d.1 + circDist L d.2 ≤ a * b
    nlinarith
  have hG := hK w d
  have hr1 := latticeWeight_circDist_le_imageRow hL0 d.1
  have hr2 := latticeWeight_circDist_le_imageRow hL0 d.2
  have hab3 : 0 ≤ a ^ 3 * b ^ 3 := mul_nonneg (pow_nonneg (by linarith) 3) (pow_nonneg (by linarith) 3)
  have hK0 : 0 ≤ K₃ := le_trans (mul_nonneg (norm_nonneg _) hab3) hG
  set g := ‖P.positionPropagator c0 L 0 0 w d‖
  have hg : 0 ≤ g := norm_nonneg _
  have ha0 : a ≠ 0 := by linarith
  have hb0 : b ≠ 0 := by linarith
  calc g * lineWeight L j j' ≤ g * (a * b) := mul_le_mul_of_nonneg_left hw hg
    _ = (g * (a ^ 3 * b ^ 3)) * ((a ^ 2)⁻¹ * (b ^ 2)⁻¹) := by field_simp
    _ ≤ K₃ * ((a ^ 2)⁻¹ * (b ^ 2)⁻¹) :=
        mul_le_mul_of_nonneg_right hG (mul_nonneg (inv_nonneg.mpr (sq_nonneg a))
          (inv_nonneg.mpr (sq_nonneg b)))
    _ ≤ K₃ * (imageRow L d.1 * imageRow L d.2) :=
        mul_le_mul_of_nonneg_left (mul_le_mul hr1 hr2 (inv_nonneg.mpr (sq_nonneg b))
          (imageRow_nonneg _ _)) hK0

/-- The weighted rescaled tree-line kernel. -/
noncomputable def weightedKernel (L : ℝ) (N : ℕ) (a a' : ProbeSite N) : ℝ≥0∞ :=
  ENNReal.ofReal ((L / N) ^ 2) *
    (2 * (ENNReal.ofReal (lineWeight L a.1 a'.1) * P.probeTupleKernel c0 L N a a'))

/-- **The row bound of the weighted kernel** (PROVEN). -/
theorem weightedKernel_row_le {L : ℝ} (hL : 1 ≤ L) {N : ℕ} (hN : 0 < N) (hh : L / N ≤ 1)
    {K₃ : ℝ} (hK0 : 0 ≤ K₃)
    (hK : ∀ (w : ℤˣ) (x : ℝ × ℝ), ‖P.positionPropagator c0 L 0 0 w x‖ *
      ((1 + circDist L x.1) ^ 3 * (1 + circDist L x.2) ^ 3) ≤ K₃) (a : ProbeSite N) :
    (∑' a' : ProbeSite N, P.weightedKernel c0 L N a a') ≤ ENNReal.ofReal (64 * K₃) := by
  have hL0 : 0 < L := by linarith
  set h := L / N
  have hh0 : 0 < h := div_pos hL0 (by exact_mod_cast hN)
  have hrow : ∑ a' : ProbeSite N, lineWeight L a.1 a'.1 *
      (‖P.probeCovariance c0 L N (probeEquiv N a) (probeEquiv N a')‖ +
        ‖P.probeCovariance c0 L N (probeEquiv N a') (probeEquiv N a)‖) =
      ∑ j' : Fin N × Fin N, lineWeight L a.1 j' *
        (‖P.positionPropagator c0 L 0 0 a.2 (samplePoint L N j' - samplePoint L N a.1)‖ +
          ‖P.positionPropagator c0 L 0 0 a.2 (samplePoint L N a.1 - samplePoint L N j')‖) := by
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun j' _ => ?_
    rw [Finset.sum_eq_single a.2]
    · simp [probeCovariance]
    · intro b _ hb
      simp [probeCovariance, hb, Ne.symm hb]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hterm : ∀ j' : Fin N × Fin N, lineWeight L a.1 j' *
      (‖P.positionPropagator c0 L 0 0 a.2 (samplePoint L N j' - samplePoint L N a.1)‖ +
        ‖P.positionPropagator c0 L 0 0 a.2 (samplePoint L N a.1 - samplePoint L N j')‖) ≤
      2 * K₃ * (imageRow L ((L / N) * (((j'.1 : ℕ) : ℝ)) - (L / N) * (((a.1.1 : ℕ) : ℝ))) *
        imageRow L ((L / N) * (((j'.2 : ℕ) : ℝ)) - (L / N) * (((a.1.2 : ℕ) : ℝ)))) := by
    intro j'
    have e1 := P.norm_positionPropagator_mul_lineWeight_le c0 hL hK a.2 a.1 j'
    have e2 := P.norm_positionPropagator_mul_lineWeight_le c0 hL hK a.2 j' a.1
    rw [lineWeight_symm L j' a.1] at e2
    have hneg1 : (samplePoint L N a.1 - samplePoint L N j').1 =
        -(samplePoint L N j' - samplePoint L N a.1).1 := by simp
    have hneg2 : (samplePoint L N a.1 - samplePoint L N j').2 =
        -(samplePoint L N j' - samplePoint L N a.1).2 := by simp
    rw [hneg1, hneg2, imageRow_neg, imageRow_neg] at e2
    simp only [samplePoint, Prod.mk_sub_mk] at e1 e2 ⊢
    nlinarith [e1, e2]
  have hgrid : h ^ 2 * ∑ j' : Fin N × Fin N,
      imageRow L (h * (((j'.1 : ℕ) : ℝ)) - h * (((a.1.1 : ℕ) : ℝ))) *
        imageRow L (h * (((j'.2 : ℕ) : ℝ)) - h * (((a.1.2 : ℕ) : ℝ))) ≤ 16 := by
    rw [Fintype.sum_prod_type]
    dsimp only
    rw [← Finset.sum_mul_sum]
    have s1 := sum_imageRow_le hL0 hN (h * (((a.1.1 : ℕ) : ℝ)))
    have s2 := sum_imageRow_le hL0 hN (h * (((a.1.2 : ℕ) : ℝ)))
    have n1 : 0 ≤ ∑ i : Fin N, imageRow L (h * ((i : ℕ) : ℝ) - h * (((a.1.1 : ℕ) : ℝ))) :=
      Finset.sum_nonneg fun _ _ => imageRow_nonneg _ _
    have n2 : 0 ≤ ∑ i : Fin N, imageRow L (h * ((i : ℕ) : ℝ) - h * (((a.1.2 : ℕ) : ℝ))) :=
      Finset.sum_nonneg fun _ _ => imageRow_nonneg _ _
    have b1 : h * ∑ i : Fin N, imageRow L (h * ((i : ℕ) : ℝ) - h * (((a.1.1 : ℕ) : ℝ))) ≤ 4 := by
      linarith
    have b2 : h * ∑ i : Fin N, imageRow L (h * ((i : ℕ) : ℝ) - h * (((a.1.2 : ℕ) : ℝ))) ≤ 4 := by
      linarith
    calc h ^ 2 * ((∑ i : Fin N, imageRow L (h * ((i : ℕ) : ℝ) - h * (((a.1.1 : ℕ) : ℝ)))) *
          ∑ i : Fin N, imageRow L (h * ((i : ℕ) : ℝ) - h * (((a.1.2 : ℕ) : ℝ))))
        = (h * ∑ i : Fin N, imageRow L (h * ((i : ℕ) : ℝ) - h * (((a.1.1 : ℕ) : ℝ)))) *
          (h * ∑ i : Fin N, imageRow L (h * ((i : ℕ) : ℝ) - h * (((a.1.2 : ℕ) : ℝ)))) := by ring
      _ ≤ 4 * 4 := mul_le_mul b1 b2 (by positivity) (by norm_num)
      _ = 16 := by norm_num
  unfold weightedKernel probeTupleKernel
  rw [tsum_fintype]
  simp_rw [← ENNReal.ofReal_mul (lineWeight_nonneg L _ _)]
  rw [← Finset.mul_sum, ← Finset.mul_sum, ← ENNReal.ofReal_sum_of_nonneg
    (fun _ _ => mul_nonneg (lineWeight_nonneg L _ _) (by positivity)), hrow,
    show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num, ← ENNReal.ofReal_mul (by norm_num),
    ← ENNReal.ofReal_mul (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  calc h ^ 2 * (2 * ∑ j' : Fin N × Fin N, lineWeight L a.1 j' *
        (‖P.positionPropagator c0 L 0 0 a.2 (samplePoint L N j' - samplePoint L N a.1)‖ +
          ‖P.positionPropagator c0 L 0 0 a.2 (samplePoint L N a.1 - samplePoint L N j')‖))
      ≤ h ^ 2 * (2 * ∑ j' : Fin N × Fin N, 2 * K₃ *
        (imageRow L (h * (((j'.1 : ℕ) : ℝ)) - h * (((a.1.1 : ℕ) : ℝ))) *
          imageRow L (h * (((j'.2 : ℕ) : ℝ)) - h * (((a.1.2 : ℕ) : ℝ))))) := by
        refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
          (Finset.sum_le_sum fun j' _ => hterm j') (by norm_num)) (by positivity)
    _ = 4 * K₃ * (h ^ 2 * ∑ j' : Fin N × Fin N,
        imageRow L (h * (((j'.1 : ℕ) : ℝ)) - h * (((a.1.1 : ℕ) : ℝ))) *
          imageRow L (h * (((j'.2 : ℕ) : ℝ)) - h * (((a.1.2 : ℕ) : ℝ)))) := by
        rw [← Finset.mul_sum]; ring
    _ ≤ 4 * K₃ * 16 := by gcongr
    _ = 64 * K₃ := by ring

theorem norm_gridTuple_le_lineWeight {L : ℝ} (hL : 0 ≤ L) {N r : ℕ} (hN : 0 < N)
    (τ' : Fin r → Fin N × Fin N)
    (S : {S : Finset (ForestPair (Fin (r + 1))) // S ∈ wickSpanningTrees}) :
    ‖gridTuple L N τ'‖ ≤ r * ∏ j : Fin r, lineWeight L
      ((Fin.cons (gridCentre N hN) τ' : Fin (r + 1) → Fin N × Fin N) (firstTreeLabelledParent S j))
      ((Fin.cons (gridCentre N hN) τ' : Fin (r + 1) → Fin N × Fin N) j.succ) := by
  set τ : Fin (r + 1) → Fin N × Fin N := Fin.cons (gridCentre N hN) τ' with hτ
  set X₁ : Fin (r + 1) → ℝ := fun v => (samplePoint L N (τ v)).1
  set X₂ : Fin (r + 1) → ℝ := fun v => (samplePoint L N (τ v)).2
  set D₁ : Fin r → ℝ := fun j => circDist L (X₁ j.succ - X₁ (firstTreeLabelledParent S j))
  set D₂ : Fin r → ℝ := fun j => circDist L (X₂ j.succ - X₂ (firstTreeLabelledParent S j))
  have hS₁ : 0 ≤ ∑ j, D₁ j := Finset.sum_nonneg fun j _ => circDist_nonneg _ _
  have hS₂ : 0 ≤ ∑ j, D₂ j := Finset.sum_nonneg fun j _ => circDist_nonneg _ _
  have hprod : 1 + ∑ j, (D₁ j + D₂ j) ≤ ∏ j : Fin r, lineWeight L (τ (firstTreeLabelledParent S j))
      (τ j.succ) := by
    have := one_add_sum_le_prod Finset.univ (fun j => D₁ j + D₂ j)
      (fun j => add_nonneg (circDist_nonneg _ _) (circDist_nonneg _ _))
    refine this.trans (le_of_eq (Finset.prod_congr rfl fun j _ => ?_))
    simp only [lineWeight, D₁, D₂, X₁, X₂, Prod.fst_sub, Prod.snd_sub]
    ring
  have hr : (0 : ℝ) ≤ r := Nat.cast_nonneg r
  refine (pi_norm_le_iff_of_nonneg (by
    have : 0 ≤ ∑ j, (D₁ j + D₂ j) := by rw [Finset.sum_add_distrib]; linarith
    nlinarith)).mpr fun v => ?_
  have hy : gridTuple L N τ' v = samplePoint L N (τ v.succ) - samplePoint L N (τ 0) := by
    simp only [hτ, Fin.cons_succ, Fin.cons_zero, gridTuple]
    exact (samplePoint_sub_gridCentre L hN (τ' v)).symm
  obtain ⟨hb1, hb2⟩ := abs_centredPoint_fst_le hL hN (τ' v)
  have hdist : ((firstTreeWickGraph S.val).dist 0 v.succ : ℝ) ≤ r := by
    exact_mod_cast firstTreeWickGraph_dist_le S v.succ
  have r1 := circDist_root_le_of_tree L X₁ S v.succ
  have r2 := circDist_root_le_of_tree L X₂ S v.succ
  have e1 : (gridTuple L N τ' v).1 = X₁ v.succ - X₁ 0 := by rw [hy]; rfl
  have e2 : (gridTuple L N τ' v).2 = X₂ v.succ - X₂ 0 := by rw [hy]; rfl
  have c1 : circDist L (gridTuple L N τ' v).1 = |(gridTuple L N τ' v).1| := circDist_eq_abs hL hb1
  have c2 : circDist L (gridTuple L N τ' v).2 = |(gridTuple L N τ' v).2| := circDist_eq_abs hL hb2
  rw [e1] at c1
  rw [e2] at c2
  have a1 : |(gridTuple L N τ' v).1| ≤ r * ∑ j, D₁ j := by
    rw [e1, ← c1]; exact r1.trans (mul_le_mul_of_nonneg_right hdist hS₁)
  have a2 : |(gridTuple L N τ' v).2| ≤ r * ∑ j, D₂ j := by
    rw [e2, ← c2]; exact r2.trans (mul_le_mul_of_nonneg_right hdist hS₂)
  have hsum : ∑ j, (D₁ j + D₂ j) = ∑ j, D₁ j + ∑ j, D₂ j := Finset.sum_add_distrib
  have hmul := mul_le_mul_of_nonneg_left hprod hr
  rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs]
  refine max_le ?_ ?_ <;> nlinarith

theorem edge_weightedKernel (L : ℝ) {N : ℕ} (y₁ y₂ : Fin N × Fin N) :
    firstTreeSupportEdge (P.weightedKernel c0 L N) (vertexSupport N y₁) (vertexSupport N y₂) =
      ENNReal.ofReal ((L / N) ^ 2) * (ENNReal.ofReal (lineWeight L y₁ y₂) *
        firstTreeSupportEdge (fun a a' => 2 * P.probeTupleKernel c0 L N a a')
          (vertexSupport N y₁) (vertexSupport N y₂)) := by
  unfold firstTreeSupportEdge weightedKernel
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a ha => ?_
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a' ha' => ?_
  rw [(mem_vertexSupport a y₁).mp ha, (mem_vertexSupport a' y₂).mp ha']
  ring

theorem norm_gradIntegrand_le (c : Bool) (r : ℕ) (w : ℤˣ) (G : ℤˣ → ℝ × ℝ → ℂ) {L : ℝ}
    (hL : 0 < L) (y : Fin r → ℝ × ℝ) :
    ‖gradIntegrand c r w G L y‖ ≤ 4 * ‖y‖ * ∑ S, ‖(monomialBasis _).coord S
      (formalCumulant r (realCovariance r G (rootedPos y)))‖ := by
  rw [gradIntegrand_eq, Finset.mul_sum]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun S _ => ?_)
  rw [norm_mul, mul_comm]
  exact mul_le_mul_of_nonneg_right (norm_gradFactor_le c r w hL y S) (norm_nonneg _)

/-- **The per-tuple weighted tree bound of the gradient integrand** (PROVEN). -/
theorem ofReal_norm_gradIntegrand_le (hc : 0 < c0) (c : Bool) {L : ℝ} (hL : 1 ≤ L) {N : ℕ}
    (hN : 0 < N) (r : ℕ) (w : ℤˣ) (τ' : Fin r → Fin N × Fin N) :
    ENNReal.ofReal ((L / N) ^ (2 * r) *
        ‖gradIntegrand c r w (fun w => P.positionPropagator c0 L 0 0 w) L (gridTuple L N τ')‖) ≤
      ENNReal.ofReal (4 * P.rootedLegConst c0 1 ^ (4 * (r + 1)) * r) *
        ∑ S : {S : Finset (ForestPair (Fin (r + 1))) // S ∈ wickSpanningTrees},
          ∏ j : Fin r, firstTreeSupportEdge (P.weightedKernel c0 L N)
            (vertexSupport N ((Fin.cons (gridCentre N hN) τ' : Fin (r + 1) → Fin N × Fin N)
              (firstTreeLabelledParent S j)))
            (vertexSupport N ((Fin.cons (gridCentre N hN) τ' : Fin (r + 1) → Fin N × Fin N)
              j.succ)) := by
  have hL0 : 0 < L := by linarith
  set τ : Fin (r + 1) → Fin N × Fin N := Fin.cons (gridCentre N hN) τ' with hτ
  set y := gridTuple L N τ'
  set A := P.rootedLegConst c0 1 ^ (4 * (r + 1))
  have hA : 0 ≤ A := pow_nonneg (P.rootedLegConst_nonneg c0 1) _
  set h := L / N
  have hh : 0 ≤ h := by positivity
  set Z := ∑ S, ‖(monomialBasis _).coord S (formalCumulant r
    (realCovariance r (fun w => P.positionPropagator c0 L 0 0 w) (rootedPos y)))‖
  have hZ0 : 0 ≤ Z := Finset.sum_nonneg fun _ _ => norm_nonneg _
  have h1 := norm_gradIntegrand_le c r w (fun w => P.positionPropagator c0 L 0 0 w) hL0 y
  have hz := P.sum_norm_coord_formalCumulant_le c0 hc hL hN r τ
  rw [P.localCovariance_rooted_eq c0 L hN τ'] at hz
  set E : {S : Finset (ForestPair (Fin (r + 1))) // S ∈ wickSpanningTrees} → Fin r → ℝ≥0∞ :=
    fun S j => firstTreeSupportEdge (fun a a' => 2 * P.probeTupleKernel c0 L N a a')
      (vertexSupport N (τ (firstTreeLabelledParent S j))) (vertexSupport N (τ j.succ))
  set W : {S : Finset (ForestPair (Fin (r + 1))) // S ∈ wickSpanningTrees} → Fin r → ℝ :=
    fun S j => lineWeight L (τ (firstTreeLabelledParent S j)) (τ j.succ)
  have hW : ∀ S j, 0 ≤ W S j := fun S j => lineWeight_nonneg L _ _
  have hy : ∀ S, ENNReal.ofReal ‖y‖ * ∏ j, E S j ≤
      ENNReal.ofReal r * ∏ j, (ENNReal.ofReal (W S j) * E S j) := by
    intro S
    rw [Finset.prod_mul_distrib, ← mul_assoc, ← ENNReal.ofReal_prod_of_nonneg
      (fun j _ => hW S j), ← ENNReal.ofReal_mul (Nat.cast_nonneg r)]
    gcongr
    exact norm_gridTuple_le_lineWeight hL0.le hN τ' S
  have hedge : ∀ S, ENNReal.ofReal (h ^ (2 * r)) * ∏ j, (ENNReal.ofReal (W S j) * E S j) =
      ∏ j : Fin r, firstTreeSupportEdge (P.weightedKernel c0 L N)
        (vertexSupport N (τ (firstTreeLabelledParent S j))) (vertexSupport N (τ j.succ)) := by
    intro S
    simp only [P.edge_weightedKernel c0 L]
    rw [Finset.prod_mul_distrib (s := Finset.univ) (f := fun _ => ENNReal.ofReal ((L / N) ^ 2)),
      Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      ← ENNReal.ofReal_pow (by positivity), ← pow_mul]
  calc ENNReal.ofReal (h ^ (2 * r) * ‖gradIntegrand c r w
        (fun w => P.positionPropagator c0 L 0 0 w) L y‖)
      ≤ ENNReal.ofReal (h ^ (2 * r) * (4 * ‖y‖ * Z)) :=
        ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left h1 (by positivity))
    _ = ENNReal.ofReal 4 * ENNReal.ofReal (h ^ (2 * r)) * ENNReal.ofReal ‖y‖ *
        ENNReal.ofReal Z := by
        rw [← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul (by positivity),
          ← ENNReal.ofReal_mul (by positivity)]
        congr 1; ring
    _ ≤ ENNReal.ofReal 4 * ENNReal.ofReal (h ^ (2 * r)) * ENNReal.ofReal ‖y‖ *
        (ENNReal.ofReal A * ∑ S, ∏ j, E S j) := by gcongr
    _ = ENNReal.ofReal 4 * ENNReal.ofReal A * ∑ S, ENNReal.ofReal (h ^ (2 * r)) *
        (ENNReal.ofReal ‖y‖ * ∏ j, E S j) := by
        simp only [Finset.mul_sum]
        exact Finset.sum_congr rfl fun S _ => by ring
    _ ≤ ENNReal.ofReal 4 * ENNReal.ofReal A * ∑ S, ENNReal.ofReal (h ^ (2 * r)) *
        (ENNReal.ofReal r * ∏ j, (ENNReal.ofReal (W S j) * E S j)) := by
        exact mul_le_mul' le_rfl (Finset.sum_le_sum fun S _ => mul_le_mul' le_rfl (hy S))
    _ = ENNReal.ofReal (4 * A * r) * ∑ S, ∏ j : Fin r, firstTreeSupportEdge
        (P.weightedKernel c0 L N)
        (vertexSupport N (τ (firstTreeLabelledParent S j))) (vertexSupport N (τ j.succ)) := by
        rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by norm_num), Finset.mul_sum,
          Finset.mul_sum]
        refine Finset.sum_congr rfl fun S _ => ?_
        rw [← hedge S]
        ring

/-- **The summed weighted tree bound of the gradient integrand** (PROVEN). -/
theorem sum_norm_gradIntegrand_le (hc : 0 < c0) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ (c : Bool) (r : ℕ) (w : ℤˣ) (L : ℝ), 1 ≤ L → ∀ (N : ℕ), 0 < N →
      L / N ≤ 1 →
      (L / N) ^ (2 * r) * ∑ τ' : Fin r → Fin N × Fin N,
        ‖gradIntegrand c r w (fun w => P.positionPropagator c0 L 0 0 w) L (gridTuple L N τ')‖ ≤
      4 * P.rootedLegConst c0 1 ^ (4 * (r + 1)) * r *
        (r.factorial * (Real.exp 2 * (4 * (D * Real.exp 2)) ^ r)) := by
  obtain ⟨K₃, hK₃0, hK₃⟩ := P.norm_positionPropagator_zero_le_pow c0 hc 3
  refine ⟨64 * K₃, by positivity, fun c r w L hL N hN hh => ?_⟩
  set A := P.rootedLegConst c0 1 ^ (4 * (r + 1))
  have hA : 0 ≤ A := pow_nonneg (P.rootedLegConst_nonneg c0 1) _
  have hrow := P.weightedKernel_row_le c0 hL hN hh (by positivity) (hK₃ L hL)
  have htree := rootedTreeSum_le (P.weightedKernel c0 L N) hrow r (gridCentre N hN)
  have hconv : ENNReal.ofReal (4 * A * r) * ((r.factorial : ℝ≥0∞) *
      (ENNReal.ofReal (Real.exp 2) * (4 * (ENNReal.ofReal (64 * K₃) *
        ENNReal.ofReal (Real.exp 2) / ENNReal.ofReal 1)) ^ r)) =
      ENNReal.ofReal (4 * A * r * (r.factorial * (Real.exp 2 * (4 * (64 * K₃ * Real.exp 2)) ^ r))) := by
    rw [ENNReal.ofReal_one, div_one, ← ENNReal.ofReal_mul (by positivity),
      show (4 : ℝ≥0∞) = ENNReal.ofReal 4 by norm_num, ← ENNReal.ofReal_mul (by norm_num),
      ← ENNReal.ofReal_pow (by positivity), ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_mul (by positivity)]
  have hE : ENNReal.ofReal ((L / N) ^ (2 * r) * ∑ τ' : Fin r → Fin N × Fin N,
      ‖gradIntegrand c r w (fun w => P.positionPropagator c0 L 0 0 w) L (gridTuple L N τ')‖) ≤
      ENNReal.ofReal (4 * A * r * (r.factorial * (Real.exp 2 * (4 * (64 * K₃ * Real.exp 2)) ^ r))) := by
    rw [← hconv, Finset.mul_sum, ENNReal.ofReal_sum_of_nonneg (fun _ _ => by positivity)]
    calc ∑ τ' : Fin r → Fin N × Fin N, ENNReal.ofReal ((L / N) ^ (2 * r) *
          ‖gradIntegrand c r w (fun w => P.positionPropagator c0 L 0 0 w) L (gridTuple L N τ')‖)
        ≤ ∑ τ' : Fin r → Fin N × Fin N, ENNReal.ofReal (4 * A * r) *
          ∑ S : {S : Finset (ForestPair (Fin (r + 1))) // S ∈ wickSpanningTrees},
            ∏ j : Fin r, firstTreeSupportEdge (P.weightedKernel c0 L N)
              (vertexSupport N ((Fin.cons (gridCentre N hN) τ' : Fin (r + 1) → Fin N × Fin N)
                (firstTreeLabelledParent S j)))
              (vertexSupport N ((Fin.cons (gridCentre N hN) τ' : Fin (r + 1) → Fin N × Fin N)
                j.succ)) :=
          Finset.sum_le_sum fun τ' _ => P.ofReal_norm_gradIntegrand_le c0 hc c hL hN r w τ'
      _ = ENNReal.ofReal (4 * A * r) * ∑ τ' : Fin r → Fin N × Fin N,
          ∑ S : {S : Finset (ForestPair (Fin (r + 1))) // S ∈ wickSpanningTrees},
            ∏ j : Fin r, firstTreeSupportEdge (P.weightedKernel c0 L N)
              (vertexSupport N ((Fin.cons (gridCentre N hN) τ' : Fin (r + 1) → Fin N × Fin N)
                (firstTreeLabelledParent S j)))
              (vertexSupport N ((Fin.cons (gridCentre N hN) τ' : Fin (r + 1) → Fin N × Fin N)
                j.succ)) := by rw [Finset.mul_sum]
      _ ≤ _ := mul_le_mul' le_rfl htree
  exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hE

theorem gradReadoutTerm_eq (t : ℝ) {L : ℝ} (hL : 1 ≤ L) (c : Bool) (w : ℤˣ) (r : ℕ)
    (hm0 : ((0 : ℤ), (0 : ℤ)) ∈ irModes c0 L) (hm1 : gradMode₁ c ∈ irModes c0 L)
    (hm2 : gradMode₂ c ∈ irModes c0 L) (hm3 : ((-1 : ℤ), (-1 : ℤ)) ∈ irModes c0 L) :
    P.gradReadoutTerm c0 c t w (r + 1) L =
      ((t : ℂ) ^ (r + 1) * (((r + 1).factorial : ℂ))⁻¹) *
        (((L / limitGridSize c0 L : ℝ) : ℂ) ^ (2 * r) *
          ∑ τ' : Fin r → Fin (limitGridSize c0 L) × Fin (limitGridSize c0 L),
            gradIntegrand c r w (fun w => P.positionPropagator c0 L 0 0 w) L
              (gridTuple L (limitGridSize c0 L) τ')) := by
  simp only [gradReadoutTerm, gradCombo, pairReadoutTerm, dite_eq_left hm0, dite_eq_left hm1,
    dite_eq_left hm2, dite_eq_left hm3, P.firstReadoutTerm_pair_eq c0 t hL r _ w]
  simp only [gradIntegrand, gradCombo, Finset.mul_sum, ← Finset.sum_sub_distrib,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun τ' _ => ?_
  ring

/-- **The volume-uniform geometric bound of the gradient orders** (PROVEN, premise `0 < c₀`). -/
theorem norm_gradReadoutTerm_le (hc : 0 < c0) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ (c : Bool) (t : ℝ) (w : ℤˣ) (r : ℕ) (L : ℝ), 1 ≤ L →
      ((0 : ℤ), (0 : ℤ)) ∈ irModes c0 L → gradMode₁ c ∈ irModes c0 L →
      gradMode₂ c ∈ irModes c0 L → ((-1 : ℤ), (-1 : ℤ)) ∈ irModes c0 L →
      ‖P.gradReadoutTerm c0 c t w (r + 1) L‖ ≤
        4 * Real.exp 2 * (|t| * P.rootedLegConst c0 1 ^ 4) ^ (r + 1) *
          (4 * (D * Real.exp 2)) ^ r := by
  obtain ⟨D, hD0, hD⟩ := P.sum_norm_gradIntegrand_le c0 hc
  refine ⟨D, hD0, fun c t w r L hL hm0 hm1 hm2 hm3 => ?_⟩
  have hL0 : 0 < L := by linarith
  set N := limitGridSize c0 L
  have hN := limitGridSize_pos c0 L
  have hh : L / N ≤ 1 := (limitGridSize_mesh_le c0 hL).trans (by
    rw [div_le_one hL0]; exact hL)
  have hsum := hD c r w L hL N hN hh
  set A := P.rootedLegConst c0 1
  have hA : 0 ≤ A := P.rootedLegConst_nonneg c0 1
  rw [P.gradReadoutTerm_eq c0 t hL c w r hm0 hm1 hm2 hm3]
  have hn1 : ‖(t : ℂ) ^ (r + 1) * (((r + 1).factorial : ℂ))⁻¹‖ =
      |t| ^ (r + 1) / (r + 1).factorial := by
    rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, norm_inv, Complex.norm_natCast,
      div_eq_mul_inv]
  have hn2 : ‖((L / N : ℝ) : ℂ) ^ (2 * r)‖ = (L / N) ^ (2 * r) := by
    rw [norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  have hfp : (0 : ℝ) < (r + 1).factorial := by exact_mod_cast Nat.factorial_pos _
  have hf : ((r + 1).factorial : ℝ) = (r + 1) * r.factorial := by
    rw [Nat.factorial_succ]; push_cast; ring
  have hrr : (r : ℝ) * r.factorial ≤ (r + 1).factorial := by
    rw [hf]; nlinarith [Nat.cast_nonneg (α := ℝ) r.factorial]
  calc ‖(t : ℂ) ^ (r + 1) * (((r + 1).factorial : ℂ))⁻¹ * (((L / N : ℝ) : ℂ) ^ (2 * r) *
        ∑ τ' : Fin r → Fin N × Fin N, gradIntegrand c r w (fun w => P.positionPropagator c0 L 0 0 w)
          L (gridTuple L N τ'))‖
      ≤ |t| ^ (r + 1) / (r + 1).factorial * ((L / N) ^ (2 * r) *
        ∑ τ' : Fin r → Fin N × Fin N, ‖gradIntegrand c r w
          (fun w => P.positionPropagator c0 L 0 0 w) L (gridTuple L N τ')‖) := by
        refine (norm_mul _ _).le.trans ?_
        rw [hn1]
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        refine (norm_mul _ _).le.trans ?_
        rw [hn2]
        exact mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)
    _ ≤ |t| ^ (r + 1) / (r + 1).factorial * (4 * A ^ (4 * (r + 1)) * r *
        (r.factorial * (Real.exp 2 * (4 * (D * Real.exp 2)) ^ r))) := by gcongr
    _ = 4 * Real.exp 2 * (|t| * A ^ 4) ^ (r + 1) * (4 * (D * Real.exp 2)) ^ r *
        ((r * r.factorial) / (r + 1).factorial) := by
        rw [show (|t| * A ^ 4) ^ (r + 1) = |t| ^ (r + 1) * A ^ (4 * (r + 1)) by
          rw [mul_pow, ← pow_mul]]
        field_simp
    _ ≤ 4 * Real.exp 2 * (|t| * A ^ 4) ^ (r + 1) * (4 * (D * Real.exp 2)) ^ r * 1 := by
        gcongr
        rw [div_le_one hfp]; exact hrr
    _ = _ := mul_one _

theorem pairReadoutTerm_zero (t : ℝ) (m : ℤ × ℤ) (w : ℤˣ) (L : ℝ) :
    P.pairReadoutTerm c0 t m w 0 L = 0 := by
  unfold pairReadoutTerm
  split_ifs
  · have h0 : P.firstCumulant c0 t L 0 = 0 := by
      simp [firstCumulant, gaussianCovarianceJointCumulant, gaussianJointCumulant]
    rw [firstReadoutTerm, h0, map_zero, mul_zero, mul_zero]
  · rfl

theorem gradReadoutTerm_zero (c : Bool) (t : ℝ) (w : ℤˣ) (L : ℝ) :
    P.gradReadoutTerm c0 c t w 0 L = 0 := by
  simp only [gradReadoutTerm, gradCombo, pairReadoutTerm_zero, sub_zero, add_zero, mul_zero]

/-- The gradient readout in direction `c`. -/
noncomputable def gradReadout (c : Bool) (L : ℝ) (V : Alg (irDim c0 L)) (w : ℤˣ) : ℂ :=
  if c then ((finiteLocalValues c0 L V).grad w).1 else ((finiteLocalValues c0 L V).grad w).2

theorem gradReadout_eq (c : Bool) (L : ℝ) (V : Alg (irDim c0 L)) (w : ℤˣ) :
    gradReadout c0 c L V w = ((L : ℂ) / (4 * Real.pi)) *
      gradCombo c (fun m => twoPointKernel c0 L V m w) := by
  cases c <;> simp [gradReadout, finiteLocalValues, gradCombo, gradMode₁, gradMode₂]

/-- **Connected series, bounds and limits of the gradient readouts of `V^{(1)}`** (PROVEN, premise
`0 < c₀`): for `|t| < ε`, the gradient readouts converge, and the limit in direction `c` has norm
at most `8 e² ρ_g` with `ρ_g = |t| A₁⁴ M_g`. -/
theorem tendsto_gradReadout_pureLocalPotential_one (hc : 0 < c0) :
    ∃ ε > 0, ∃ B : ℝ, 0 ≤ B ∧ ∀ t : ℝ, |t| < ε → ∀ (c : Bool) (w : ℤˣ), ∃ x,
      Tendsto (fun L => gradReadout c0 c L (P.pureLocalPotential c0 t 1 L) w) atTop (𝓝 x) ∧
      ‖x‖ ≤ B * |t| := by
  obtain ⟨ε₁, hε₁, hrep⟩ := P.weighted_coord_pureLocalPotential_one c0 hc
  obtain ⟨D, hD0, hbd⟩ := P.norm_firstReadoutTerm_le c0 hc
  obtain ⟨Dg, hDg0, hbdg⟩ := P.norm_gradReadoutTerm_le c0 hc
  set A₂ := P.rootedLegConst c0 2
  set A₁ := P.rootedLegConst c0 1
  set M := max 1 (8 * D * Real.exp 2)
  set Mg := max 1 (4 * (Dg * Real.exp 2))
  have hpos : ∀ s : ℕ, 0 < P.rootedLegConst c0 s := by
    intro s
    unfold rootedLegConst
    have := le_max_left 1 (Real.sqrt ((c0 / Real.pi + 5) ^ 2 * (4 / (P.sqrtDisc * c0))))
    have : (0 : ℝ) ≤ s := Nat.cast_nonneg s
    linarith
  have hA₂ : 0 < A₂ ^ 4 * M := by have := hpos 2; positivity
  have hA₁ : 0 < A₁ ^ 4 * Mg := by have := hpos 1; positivity
  have hMg : 1 ≤ Mg := le_max_left _ _
  refine ⟨min ε₁ (min (1 / (2 * (A₂ ^ 4 * M))) (1 / (2 * (A₁ ^ 4 * Mg)))),
    lt_min hε₁ (lt_min (by positivity) (by positivity)), 8 * Real.exp 2 * (A₁ ^ 4 * Mg),
    by positivity, fun t ht c w => ?_⟩
  have ht₁ : |t| < ε₁ := lt_of_lt_of_le ht (min_le_left _ _)
  have ht₂ : |t| < 1 / (2 * (A₂ ^ 4 * M)) :=
    lt_of_lt_of_le ht ((min_le_right _ _).trans (min_le_left _ _))
  have ht₃ : |t| < 1 / (2 * (A₁ ^ 4 * Mg)) :=
    lt_of_lt_of_le ht ((min_le_right _ _).trans (min_le_right _ _))
  set ρ := |t| * A₂ ^ 4 * M
  set ρg := |t| * A₁ ^ 4 * Mg
  have hρ0 : 0 ≤ ρ := by positivity
  have hρg0 : 0 ≤ ρg := by positivity
  have hρ1 : ρ ≤ 1 / 2 := by
    have h1 : |t| * (A₂ ^ 4 * M) ≤ 1 / (2 * (A₂ ^ 4 * M)) * (A₂ ^ 4 * M) :=
      mul_le_mul_of_nonneg_right ht₂.le hA₂.le
    have h2 : 1 / (2 * (A₂ ^ 4 * M)) * (A₂ ^ 4 * M) = 1 / 2 := by
      rw [one_div, mul_comm, ← div_eq_mul_inv, mul_comm 2, ← div_div, div_self hA₂.ne']
    have h3 : ρ = |t| * (A₂ ^ 4 * M) := by simp only [ρ]; ring
    linarith
  have hρg1 : ρg ≤ 1 / 2 := by
    have h1 : |t| * (A₁ ^ 4 * Mg) ≤ 1 / (2 * (A₁ ^ 4 * Mg)) * (A₁ ^ 4 * Mg) :=
      mul_le_mul_of_nonneg_right ht₃.le hA₁.le
    have h2 : 1 / (2 * (A₁ ^ 4 * Mg)) * (A₁ ^ 4 * Mg) = 1 / 2 := by
      rw [one_div, mul_comm, ← div_eq_mul_inv, mul_comm 2, ← div_div, div_self hA₁.ne']
    have h3 : ρg = |t| * (A₁ ^ 4 * Mg) := by simp only [ρg]; ring
    linarith
  obtain ⟨hm1, hm2⟩ := gradMode_minimal c
  -- the pair terms are summable
  have hpairBound : ∀ m, ∀ L, 1 ≤ L → ∀ n, ‖P.pairReadoutTerm c0 t m w n L‖ ≤ Real.exp 2 * ρ ^ n := by
    intro m L hL n
    unfold pairReadoutTerm
    split_ifs with hmL
    · have := hbd t L hL (pairSet (irEquiv c0 L (⟨m, hmL⟩, w))) n
      rwa [pairSet_card] at this
    · rw [norm_zero]; positivity
  have hsumm : ∀ m, ∀ L, 1 ≤ L → Summable fun n => P.pairReadoutTerm c0 t m w n L := by
    intro m L hL
    refine Summable.of_norm_bounded ?_ (hpairBound m L hL)
    exact (summable_geometric_of_lt_one hρ0 (by linarith)).mul_left _
  have htpk : ∀ m, (m = (0, 0) ∨ m = (-1, 0) ∨ m = (0, -1) ∨ m = (-1, -1)) → ∀ᶠ L in atTop,
      twoPointKernel c0 L (P.pureLocalPotential c0 t 1 L) m w =
        ∑' n, -P.pairReadoutTerm c0 t m w n L := by
    intro m hm
    filter_upwards [eventually_minimalMode_mem c0 hc hm, eventually_ge_atTop 1] with L hmL hL
    rw [twoPointKernel_eq_weighted c0 _ hmL, hrep t ht₁ L hL _ (pairSet_nonempty _), tsum_neg]
    unfold pairReadoutTerm
    simp only [dite_eq_left hmL]
  have hgbound : ∀ᶠ L in atTop, ∀ n, ‖-P.gradReadoutTerm c0 c t w n L‖ ≤
      4 * Real.exp 2 * ρg ^ n := by
    filter_upwards [eventually_minimalMode_mem c0 hc (Or.inl rfl),
      eventually_minimalMode_mem c0 hc hm1, eventually_minimalMode_mem c0 hc hm2,
      eventually_minimalMode_mem c0 hc (Or.inr (Or.inr (Or.inr rfl))), eventually_ge_atTop 1]
      with L h0 h1 h2 h3 hL n
    rw [norm_neg]
    cases n with
    | zero => rw [gradReadoutTerm_zero, norm_zero]; positivity
    | succ r =>
      refine (hbdg c t w r L hL h0 h1 h2 h3).trans ?_
      have hpow : (4 * (Dg * Real.exp 2)) ^ r ≤ Mg ^ (r + 1) :=
        (pow_le_pow_left₀ (by positivity) (le_max_right _ _) r).trans
          (pow_le_pow_right₀ hMg (Nat.le_succ r))
      calc 4 * Real.exp 2 * (|t| * A₁ ^ 4) ^ (r + 1) * (4 * (Dg * Real.exp 2)) ^ r
          ≤ 4 * Real.exp 2 * (|t| * A₁ ^ 4) ^ (r + 1) * Mg ^ (r + 1) := by gcongr
        _ = 4 * Real.exp 2 * ρg ^ (r + 1) := by simp only [ρg]; ring
  have hgrep : ∀ᶠ L in atTop, gradReadout c0 c L (P.pureLocalPotential c0 t 1 L) w =
      ∑' n, -P.gradReadoutTerm c0 c t w n L := by
    filter_upwards [htpk _ (Or.inl rfl), htpk _ hm1, htpk _ hm2,
      htpk _ (Or.inr (Or.inr (Or.inr rfl))), eventually_ge_atTop 1] with L e0 e1 e2 e3 hL
    rw [gradReadout_eq, gradCombo, e0, e1, e2, e3]
    have s0 := hsumm (0, 0) L hL
    have s1 := hsumm (gradMode₁ c) L hL
    have s2 := hsumm (gradMode₂ c) L hL
    have s3 := hsumm (-1, -1) L hL
    simp only [gradReadoutTerm, gradCombo]
    rw [show (fun n => -(((L : ℂ) / (4 * Real.pi)) * (P.pairReadoutTerm c0 t (0, 0) w n L -
        P.pairReadoutTerm c0 t (gradMode₁ c) w n L + P.pairReadoutTerm c0 t (gradMode₂ c) w n L -
        P.pairReadoutTerm c0 t (-1, -1) w n L))) = fun n => (-((L : ℂ) / (4 * Real.pi))) *
        (P.pairReadoutTerm c0 t (0, 0) w n L - P.pairReadoutTerm c0 t (gradMode₁ c) w n L +
          P.pairReadoutTerm c0 t (gradMode₂ c) w n L - P.pairReadoutTerm c0 t (-1, -1) w n L) by
      funext n; ring, tsum_mul_left, ((s0.sub s1).add s2).tsum_sub s3, (s0.sub s1).tsum_add s2,
      s0.tsum_sub s1, tsum_neg, tsum_neg, tsum_neg, tsum_neg]
    ring
  have hconv := tendsto_of_tsum_termwise (F := fun n L => -P.gradReadoutTerm c0 c t w n L)
    (K := 4 * Real.exp 2) hρg0 (by linarith) hgrep hgbound
    (fun n => by
      obtain ⟨a, ha⟩ := P.tendsto_gradReadoutTerm c0 hc c t w n
      exact ⟨-a, ha.neg⟩)
  obtain ⟨x, hx⟩ := hconv
  refine ⟨x, hx, ?_⟩
  have hnorm : ∀ᶠ L in atTop, ‖gradReadout c0 c L (P.pureLocalPotential c0 t 1 L) w‖ ≤
      8 * Real.exp 2 * ρg := by
    filter_upwards [hgrep, hgbound] with L hr hb
    rw [hr]
    have hgeo : Summable fun n : ℕ => 4 * Real.exp 2 * ρg ^ n :=
      (summable_geometric_of_lt_one hρg0 (by linarith)).mul_left _
    have hsF : Summable fun n => ‖-P.gradReadoutTerm c0 c t w n L‖ :=
      hgeo.of_nonneg_of_le (fun _ => norm_nonneg _) hb
    have hgeo' : Summable fun n : ℕ => 4 * Real.exp 2 * ρg ^ (n + 1) :=
      (summable_nat_add_iff 1).mpr hgeo
    calc ‖∑' n, -P.gradReadoutTerm c0 c t w n L‖
        ≤ ∑' n, ‖-P.gradReadoutTerm c0 c t w n L‖ := norm_tsum_le_tsum_norm hsF
      _ = ∑' n, ‖-P.gradReadoutTerm c0 c t w (n + 1) L‖ := by
          rw [hsF.tsum_eq_zero_add, gradReadoutTerm_zero, neg_zero, norm_zero, zero_add]
      _ ≤ ∑' n : ℕ, 4 * Real.exp 2 * ρg ^ (n + 1) :=
          ((summable_nat_add_iff 1).mpr hsF).tsum_le_tsum (fun n => hb (n + 1)) hgeo'
      _ = 4 * Real.exp 2 * ρg * (1 - ρg)⁻¹ := by
          simp only [pow_succ, ← mul_assoc]
          rw [show (fun n : ℕ => 4 * Real.exp 2 * ρg ^ n * ρg) =
            fun n => (4 * Real.exp 2 * ρg) * ρg ^ n by funext n; ring, tsum_mul_left,
            tsum_geometric_of_lt_one hρg0 (by linarith)]
      _ ≤ 8 * Real.exp 2 * ρg := by
          have h1 : (1 - ρg)⁻¹ ≤ 2 := by
            rw [inv_le_comm₀ (by linarith) (by norm_num)]; linarith
          calc 4 * Real.exp 2 * ρg * (1 - ρg)⁻¹ ≤ 4 * Real.exp 2 * ρg * 2 :=
                mul_le_mul_of_nonneg_left h1 (by positivity)
            _ = 8 * Real.exp 2 * ρg := by ring
  have hlim : ‖x‖ ≤ 8 * Real.exp 2 * ρg :=
    le_of_tendsto ((continuous_norm.tendsto x).comp hx) hnorm
  calc ‖x‖ ≤ 8 * Real.exp 2 * ρg := hlim
    _ = 8 * Real.exp 2 * (A₁ ^ 4 * Mg) * |t| := by simp only [ρg]; ring

/-- **Clause (i) of the construction lemma after the first integration** (PROVEN, premise
`0 < c₀`): one `ε > 0` such that for `|t| < ε` all four local values of `V^{(1)}` converge as
`L → ∞`. -/
theorem localValuesConverge_pureLocalPotential_one (hc : 0 < c0) :
    ∃ ε > 0, ∀ t : ℝ, |t| < ε → LocalValuesConverge c0 (P.pureLocalPotential c0 t 1) := by
  obtain ⟨ε₁, hε₁, h₁⟩ := P.tendsto_nu_quartic_pureLocalPotential_one c0 hc
  obtain ⟨ε₂, hε₂, B, -, h₂⟩ := P.tendsto_gradReadout_pureLocalPotential_one c0 hc
  refine ⟨min ε₁ ε₂, lt_min hε₁ hε₂, fun t ht => ?_⟩
  obtain ⟨hnu, hq⟩ := h₁ t (lt_of_lt_of_le ht (min_le_left _ _))
  have ht₂ : |t| < ε₂ := lt_of_lt_of_le ht (min_le_right _ _)
  refine ⟨hnu, fun w => ?_, fun w => ?_, hq⟩
  · obtain ⟨x, hx, -⟩ := h₂ t ht₂ true w
    exact ⟨x, by simpa [gradReadout] using hx⟩
  · obtain ⟨x, hx, -⟩ := h₂ t ht₂ false w
    exact ⟨x, by simpa [gradReadout] using hx⟩

/-- **Clause (ii) of the construction lemma after the first integration** (PROVEN, premise
`0 < c₀`): one `ε > 0` such that `‖z₁(t)‖ < 1/2` for `|t| < ε`. -/
theorem norm_pureLocalScalarRatio_one_lt (hc : 0 < c0) :
    ∃ ε > 0, ∀ t : ℝ, |t| < ε → ‖P.pureLocalScalarRatio c0 t 1‖ < 1 / 2 := by
  obtain ⟨ε₂, hε₂, B, hB, h₂⟩ := P.tendsto_gradReadout_pureLocalPotential_one c0 hc
  have hs := P.sqrtDisc_pos
  refine ⟨min ε₂ (P.sqrtDisc / (4 * (B + 1))), lt_min hε₂ (by positivity), fun t ht => ?_⟩
  have ht₂ : |t| < ε₂ := lt_of_lt_of_le ht (min_le_left _ _)
  have ht₃ : |t| < P.sqrtDisc / (4 * (B + 1)) := lt_of_lt_of_le ht (min_le_right _ _)
  obtain ⟨x, hx, hxb⟩ := h₂ t ht₂ false 1
  have hx' : Tendsto (fun L => ((finiteLocalValues c0 L (P.pureLocalPotential c0 t 1 L)).grad 1).2)
      atTop (𝓝 x) := by simpa [gradReadout] using hx
  have hlim : ((limitLocalValues c0 (P.pureLocalPotential c0 t 1)).grad 1).2 = x :=
    hx'.limUnder_eq
  unfold pureLocalScalarRatio scalarRatio
  rw [hlim, norm_div, norm_neg, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hs,
    div_lt_iff₀ hs]
  have hBt : B * |t| ≤ (B + 1) * |t| := by nlinarith [abs_nonneg t]
  have : (B + 1) * |t| < (B + 1) * (P.sqrtDisc / (4 * (B + 1))) :=
    mul_lt_mul_of_pos_left ht₃ (by linarith)
  have heq : (B + 1) * (P.sqrtDisc / (4 * (B + 1))) = P.sqrtDisc / 4 := by
    field_simp
  linarith

/-- **The vacuum clause of the construction lemma at the first integration** (PROVEN, premise
`0 < c₀`): for `|t| < ε` and `L ≥ 1` the vacuum factor of the first integration is nonzero (it is the
exponential of the scalar part of the connected series). -/
theorem scalarPart_pureLocalStepArgument_zero_ne (hc : 0 < c0) :
    ∃ ε > 0, ∀ t : ℝ, |t| < ε → ∀ᶠ L in atTop, scalarPart (P.pureLocalStepArgument c0 t 0 L) ≠ 0 := by
  obtain ⟨ε, hε, hb⟩ := P.pureLocalCumulantBound_zero c0 hc
  refine ⟨ε, hε, fun t ht => ?_⟩
  filter_upwards [eventually_ge_atTop 1] with L hL
  have hV : scalarPart (P.pureLocalPotential c0 t 0 L) = 0 := map_zero _
  rw [(P.pureLocalPotential_succ_eq_connected_of_summable c0 hV
    (P.summable_coord_pureLocalStepLogCoefficient_of_cumulantBound c0 (hb t ht L hL))).1]
  exact Complex.exp_ne_zero _

/-- **The construction clauses at the first two indices** (PROVEN, premise `0 < c₀`): one `ε > 0` such
that for `|t| < ε` the three clauses of `PureLocalConstruction` hold at `J = 0`, and the first two
(convergence of the local values, `‖z₁‖ < 1/2`) at `J = 1`. The vacuum clause at `J = 1` and all
`J ≥ 2` are NOT covered. -/
theorem pureLocalConstruction_clauses_zero_one (hc : 0 < c0) :
    ∃ ε > 0, ∀ t : ℝ, |t| < ε →
      (LocalValuesConverge c0 (P.pureLocalPotential c0 t 0) ∧
        ‖P.pureLocalScalarRatio c0 t 0‖ < 1 / 2 ∧
        ∀ᶠ L in atTop, scalarPart (P.pureLocalStepArgument c0 t 0 L) ≠ 0) ∧
      (LocalValuesConverge c0 (P.pureLocalPotential c0 t 1) ∧
        ‖P.pureLocalScalarRatio c0 t 1‖ < 1 / 2) := by
  obtain ⟨ε₁, hε₁, h₁⟩ := P.scalarPart_pureLocalStepArgument_zero_ne c0 hc
  obtain ⟨ε₂, hε₂, h₂⟩ := P.localValuesConverge_pureLocalPotential_one c0 hc
  obtain ⟨ε₃, hε₃, h₃⟩ := P.norm_pureLocalScalarRatio_one_lt c0 hc
  refine ⟨min ε₁ (min ε₂ ε₃), lt_min hε₁ (lt_min hε₂ hε₃), fun t ht => ?_⟩
  have ht₁ : |t| < ε₁ := lt_of_lt_of_le ht (min_le_left _ _)
  have ht₂ : |t| < ε₂ := lt_of_lt_of_le ht ((min_le_right _ _).trans (min_le_left _ _))
  have ht₃ : |t| < ε₃ := lt_of_lt_of_le ht ((min_le_right _ _).trans (min_le_right _ _))
  obtain ⟨hc0, hz0⟩ := P.pureLocalConstruction_clauses_zero c0 t
  exact ⟨⟨hc0, by rw [hz0, norm_zero]; norm_num, h₁ t ht₁⟩, h₂ t ht₂, h₃ t ht₃⟩

end GMT20Parameters

end TiltedIsing.Impl.Reference
