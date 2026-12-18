-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.Analysis.SpecialFunctions.JapaneseBracket
public import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Tactic

/-!
# Riemann sums on centred grids with a decaying majorant

The rooted readout sums of the first pure-local step (clause (i) of the construction lemma ) are sums over `r`-tuples of points of the centred torus grid
`x = (L/N)(j - ⌊N/2⌋)`, `j ∈ {0, …, N-1}²`, weighted by the cell volume `(L/N)^{2r}`. This file
proves the elementary limit theorem used for them: if the mesh `L/N` tends to zero, the summands
converge continuously to `g`, and they are bounded on the grid by `K(1+‖x‖)^{-p}` with `p > 2r`,
then the weighted grid sums converge to `∫ g`. The proof is the step-function form of dominated
convergence (H. Lebesgue; Mathlib's `tendsto_integral_filter_of_dominated_convergence`), with the
majorant `(1+‖x‖)^{-p}` integrable by `integrable_one_add_norm`.

## Statement

* `tendsto_gridSum` (PROVEN): for `N: ℝ → ℕ` with `N L > 0` eventually and `L/N L → 0`, for
 `F: ℝ → (Fin r → ℝ×ℝ) → ℂ` and `g`, if `‖F L x‖ ≤ K(1+‖x‖)^{-p}` at the grid points eventually
 (`p > 2r`) and `F L (q L) → g u` whenever `q L → u`, then
 `(L/N)^{2r} Σ_τ F L (x_τ) → ∫ g` as `L → ∞`.
-/

@[expose] public section

open MeasureTheory Filter Topology
open scoped BigOperators

namespace TiltedIsing.Impl.Reference

/-- The centred grid point `(L/N)(j - ⌊N/2⌋)`. -/
noncomputable def centredPoint (L : ℝ) (N : ℕ) (j : Fin N × Fin N) : ℝ × ℝ :=
  (L / N * (((j.1 : ℕ) : ℝ) - ((N / 2 : ℕ) : ℝ)), L / N * (((j.2 : ℕ) : ℝ) - ((N / 2 : ℕ) : ℝ)))

/-- The centred grid tuple of a tuple of sample indices. -/
noncomputable def gridTuple {r : ℕ} (L : ℝ) (N : ℕ) (τ : Fin r → Fin N × Fin N) :
    Fin r → ℝ × ℝ :=
  fun v => centredPoint L N (τ v)

/-- The half-open cell `[x, x+h)²`. -/
def gridCell (h : ℝ) (x : ℝ × ℝ) : Set (ℝ × ℝ) :=
  Set.Ico x.1 (x.1 + h) ×ˢ Set.Ico x.2 (x.2 + h)

/-- The product cell of a tuple. -/
def tupleCell {r : ℕ} (h : ℝ) (y : Fin r → ℝ × ℝ) : Set (Fin r → ℝ × ℝ) :=
  Set.pi Set.univ fun v => gridCell h (y v)

/-- The step function of a grid sum. -/
noncomputable def gridStep {r : ℕ} (L : ℝ) (N : ℕ) (f : (Fin r → ℝ × ℝ) → ℂ)
    (u : Fin r → ℝ × ℝ) : ℂ :=
  ∑ τ : Fin r → Fin N × Fin N,
    (tupleCell (L / N) (gridTuple L N τ)).indicator (fun _ => f (gridTuple L N τ)) u

theorem measurableSet_tupleCell {r : ℕ} (h : ℝ) (y : Fin r → ℝ × ℝ) :
    MeasurableSet (tupleCell h y) :=
  MeasurableSet.univ_pi fun _ => measurableSet_Ico.prod measurableSet_Ico

theorem volume_tupleCell {r : ℕ} {h : ℝ} (hh : 0 ≤ h) (y : Fin r → ℝ × ℝ) :
    volume (tupleCell h y) = ENNReal.ofReal (h ^ (2 * r)) := by
  rw [tupleCell, volume_pi_pi]
  have hv : ∀ v, volume (gridCell h (y v)) = ENNReal.ofReal (h * h) := by
    intro v
    rw [gridCell, Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ico, Real.volume_Ico,
      ← ENNReal.ofReal_mul (by linarith)]
    congr 1
    ring
  simp only [hv, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [← ENNReal.ofReal_pow (by positivity)]
  congr 1
  ring

/-- **The integral of the step function is the weighted grid sum** (PROVEN). -/
theorem integral_gridStep {r : ℕ} {L : ℝ} (hL : 0 ≤ L) (N : ℕ) (f : (Fin r → ℝ × ℝ) → ℂ) :
    ∫ u, gridStep L N f u = ((L / N : ℝ) : ℂ) ^ (2 * r) *
      ∑ τ : Fin r → Fin N × Fin N, f (gridTuple L N τ) := by
  have hh : 0 ≤ L / N := div_nonneg hL (Nat.cast_nonneg N)
  unfold gridStep
  rw [integral_finsetSum]
  · rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun τ _ => ?_
    rw [integral_indicator_const _ (measurableSet_tupleCell _ _), Measure.real,
      volume_tupleCell hh, ENNReal.toReal_ofReal (by positivity), Complex.real_smul]
    push_cast
    ring
  · intro τ _
    refine (integrable_indicator_iff (measurableSet_tupleCell _ _)).mpr ?_
    refine integrableOn_const ?_
    rw [volume_tupleCell hh]
    exact ENNReal.ofReal_ne_top

theorem mem_gridCell_iff {h : ℝ} (hh : 0 < h) (m : ℕ) (k : ℕ) (x : ℝ) :
    (x ∈ Set.Ico (h * ((k : ℝ) - (m : ℝ))) (h * ((k : ℝ) - (m : ℝ)) + h)) ↔
      ⌊x / h⌋ = (k : ℤ) - (m : ℤ) := by
  rw [Int.floor_eq_iff, Set.mem_Ico, le_div_iff₀ hh, div_lt_iff₀ hh]
  push_cast
  constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> nlinarith

theorem mem_tupleCell_iff {r : ℕ} {L : ℝ} {N : ℕ} (hh : 0 < L / N) (τ : Fin r → Fin N × Fin N)
    (u : Fin r → ℝ × ℝ) :
    u ∈ tupleCell (L / N) (gridTuple L N τ) ↔ ∀ v,
      ⌊(u v).1 / (L / N)⌋ = (((τ v).1 : ℕ) : ℤ) - ((N / 2 : ℕ) : ℤ) ∧
      ⌊(u v).2 / (L / N)⌋ = (((τ v).2 : ℕ) : ℤ) - ((N / 2 : ℕ) : ℤ) := by
  simp only [tupleCell, gridCell, Set.mem_pi, Set.mem_univ, true_implies, Set.mem_prod,
    gridTuple, centredPoint]
  refine forall_congr' fun v => ?_
  rw [mem_gridCell_iff hh, mem_gridCell_iff hh]

theorem tupleCell_unique {r : ℕ} {L : ℝ} {N : ℕ} (hh : 0 < L / N) {τ τ' : Fin r → Fin N × Fin N}
    {u : Fin r → ℝ × ℝ} (h1 : u ∈ tupleCell (L / N) (gridTuple L N τ))
    (h2 : u ∈ tupleCell (L / N) (gridTuple L N τ')) : τ = τ' := by
  rw [mem_tupleCell_iff hh] at h1 h2
  funext v
  obtain ⟨a1, a2⟩ := h1 v
  obtain ⟨b1, b2⟩ := h2 v
  refine Prod.ext (Fin.ext ?_) (Fin.ext ?_)
  · have := a1.symm.trans b1; omega
  · have := a2.symm.trans b2; omega

theorem gridStep_eq_of_mem {r : ℕ} {L : ℝ} {N : ℕ} (hh : 0 < L / N) (f : (Fin r → ℝ × ℝ) → ℂ)
    {τ : Fin r → Fin N × Fin N} {u : Fin r → ℝ × ℝ}
    (hu : u ∈ tupleCell (L / N) (gridTuple L N τ)) :
    gridStep L N f u = f (gridTuple L N τ) := by
  unfold gridStep
  rw [Finset.sum_eq_single τ, Set.indicator_of_mem hu]
  · intro τ' _ hne
    refine Set.indicator_of_notMem (fun h' => hne ?_) _
    exact tupleCell_unique hh h' hu
  · simp

theorem gridStep_eq_zero {r : ℕ} {L : ℝ} {N : ℕ} (f : (Fin r → ℝ × ℝ) → ℂ)
    {u : Fin r → ℝ × ℝ} (hu : ∀ τ : Fin r → Fin N × Fin N, u ∉ tupleCell (L / N) (gridTuple L N τ)) :
    gridStep L N f u = 0 :=
  Finset.sum_eq_zero fun τ _ => Set.indicator_of_notMem (hu τ) _

theorem norm_sub_le_of_mem_tupleCell {r : ℕ} {h : ℝ} (hh : 0 ≤ h) {y u : Fin r → ℝ × ℝ}
    (hu : u ∈ tupleCell h y) : ‖u - y‖ ≤ h := by
  refine (pi_norm_le_iff_of_nonneg hh).mpr fun v => ?_
  have hv := hu v (Set.mem_univ v)
  simp only [gridCell, Set.mem_prod, Set.mem_Ico] at hv
  rw [Pi.sub_apply, Prod.norm_def, max_le_iff, Prod.fst_sub, Prod.snd_sub, Real.norm_eq_abs,
    Real.norm_eq_abs, abs_le, abs_le]
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> linarith

/-- For a fixed point and a fine, large grid, the point lies in a cell. -/
theorem exists_mem_tupleCell {r : ℕ} {L : ℝ} {N : ℕ} (hN : 0 < N) (hh : 0 < L / N)
    (hh1 : L / N ≤ 1) (u : Fin r → ℝ × ℝ) (hL : 2 * ‖u‖ + 3 ≤ L) :
    ∃ τ : Fin r → Fin N × Fin N, u ∈ tupleCell (L / N) (gridTuple L N τ) := by
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  have hLN : L / N * N = L := by field_simp
  have hm2 : 2 * (N / 2) ≤ N := Nat.mul_div_le N 2
  have hm1 : N ≤ 2 * (N / 2) + 1 := by omega
  have hc1 : ((N : ℝ) - 1) / 2 ≤ ((N / 2 : ℕ) : ℝ) := by
    have h' : (N : ℝ) ≤ 2 * ((N / 2 : ℕ) : ℝ) + 1 := by exact_mod_cast hm1
    linarith
  have hc2 : ((N / 2 : ℕ) : ℝ) ≤ (N : ℝ) / 2 := by
    have h' : (2 * (N / 2) : ℕ) ≤ (N : ℝ) := by exact_mod_cast hm2
    push_cast at h'
    linarith
  have hmh1 : (L - L / N) / 2 ≤ ((N / 2 : ℕ) : ℝ) * (L / N) := by
    calc (L - L / N) / 2 = ((N : ℝ) - 1) / 2 * (L / N) := by
          rw [show ((N : ℝ) - 1) / 2 * (L / N) = (L / N * N - L / N) / 2 by ring, hLN]
      _ ≤ ((N / 2 : ℕ) : ℝ) * (L / N) := mul_le_mul_of_nonneg_right hc1 hh.le
  have hmh2 : ((N / 2 : ℕ) : ℝ) * (L / N) ≤ L / 2 := by
    calc ((N / 2 : ℕ) : ℝ) * (L / N) ≤ (N : ℝ) / 2 * (L / N) :=
          mul_le_mul_of_nonneg_right hc2 hh.le
      _ = L / 2 := by rw [show (N : ℝ) / 2 * (L / N) = L / N * N / 2 by ring, hLN]
  have hcoord : ∀ x : ℝ, |x| ≤ ‖u‖ → -((N / 2 : ℕ) : ℤ) ≤ ⌊x / (L / N)⌋ ∧
      ⌊x / (L / N)⌋ + ((N / 2 : ℕ) : ℤ) < N := by
    intro x hx
    have hx1 := neg_abs_le x
    have hx2 := le_abs_self x
    generalize hmdef : N / 2 = m at hmh1 hmh2 ⊢
    constructor
    · rw [Int.le_floor, le_div_iff₀ hh]
      have : ((-(m : ℤ) : ℤ) : ℝ) = -(m : ℝ) := by push_cast; ring
      rw [this]
      nlinarith
    · have : ⌊x / (L / N)⌋ < (N : ℤ) - (m : ℤ) := by
        rw [Int.floor_lt, div_lt_iff₀ hh]
        have : (((N : ℤ) - (m : ℤ) : ℤ) : ℝ) = (N : ℝ) - (m : ℝ) := by push_cast; ring
        rw [this]
        nlinarith
      omega
  have hu1 : ∀ v, |(u v).1| ≤ ‖u‖ := fun v =>
    (le_max_left _ _).trans ((Prod.norm_def _).symm.le.trans (norm_le_pi_norm u v))
  have hu2 : ∀ v, |(u v).2| ≤ ‖u‖ := fun v =>
    (le_max_right _ _).trans ((Prod.norm_def _).symm.le.trans (norm_le_pi_norm u v))
  refine ⟨fun v => (⟨(⌊(u v).1 / (L / N)⌋ + ((N / 2 : ℕ) : ℤ)).toNat, ?_⟩,
    ⟨(⌊(u v).2 / (L / N)⌋ + ((N / 2 : ℕ) : ℤ)).toNat, ?_⟩), ?_⟩
  · have := hcoord _ (hu1 v); omega
  · have := hcoord _ (hu2 v); omega
  · rw [mem_tupleCell_iff hh]
    intro v
    have a := hcoord _ (hu1 v)
    have b := hcoord _ (hu2 v)
    constructor <;> simp only <;> omega

private theorem rpow_neg_le_two_mul {a b p : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hp : 0 ≤ p)
    (hab : 1 + b ≤ 2 * (1 + a)) : (1 + a) ^ (-p) ≤ 2 ^ p * (1 + b) ^ (-p) := by
  have h1 : 0 < 1 + a := by linarith
  have h2 : 0 < 1 + b := by linarith
  have key : (1 + a) ^ (-p) ≤ ((1 + b) / 2) ^ (-p) :=
    Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith) (by linarith)
  rw [Real.div_rpow h2.le (by norm_num), Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2),
    div_inv_eq_mul] at key
  linarith [key, show (1 + b) ^ (-p) * 2 ^ p = 2 ^ p * (1 + b) ^ (-p) from mul_comm _ _]

/-- The centered-grid Riemann limit along a countably generated filter of periods. -/
theorem tendsto_gridSum_filter {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated]
    (T : ι → ℝ) (hT : Tendsto T l atTop) {r : ℕ} (N : ι → ℕ) (F : ι → (Fin r → ℝ × ℝ) → ℂ)
    (g : (Fin r → ℝ × ℝ) → ℂ) (hN : ∀ᶠ L in l, 0 < N L)
    (hh : Tendsto (fun L => T L / N L) l (𝓝 0)) {K p : ℝ} (hp : ((2 * r : ℕ) : ℝ) < p)
    (hK : 0 ≤ K)
    (hbd : ∀ᶠ L in l, ∀ τ : Fin r → Fin (N L) × Fin (N L),
      ‖F L (gridTuple (T L) (N L) τ)‖ ≤ K * (1 + ‖gridTuple (T L) (N L) τ‖) ^ (-p))
    (hconv : ∀ (u : Fin r → ℝ × ℝ) (q : ι → Fin r → ℝ × ℝ), Tendsto q l (𝓝 u) →
      Tendsto (fun L => F L (q L)) l (𝓝 (g u))) :
    Tendsto (fun L => ((T L / N L : ℝ) : ℂ) ^ (2 * r) *
      ∑ τ : Fin r → Fin (N L) × Fin (N L), F L (gridTuple (T L) (N L) τ)) l (𝓝 (∫ u, g u)) := by
  have hp0 : 0 ≤ p := le_trans (Nat.cast_nonneg _) hp.le
  have hev : ∀ᶠ L in l, 0 < N L ∧ 0 < T L / N L ∧ T L / N L ≤ 1 ∧ 1 ≤ T L := by
    have h1 : ∀ᶠ L in l, T L / N L ≤ 1 := (hh.eventually (gt_mem_nhds one_pos)).mono
      fun _ h => h.le
    filter_upwards [hN, h1, hT (eventually_ge_atTop 1)] with L hNL h1L hL
    exact ⟨hNL, div_pos (zero_lt_one.trans_le hL) (by exact_mod_cast hNL), h1L, hL⟩
  have hrep : ∀ᶠ L in l, ∫ u, gridStep (T L) (N L) (F L) u = ((T L / N L : ℝ) : ℂ) ^ (2 * r) *
      ∑ τ : Fin r → Fin (N L) × Fin (N L), F L (gridTuple (T L) (N L) τ) := by
    filter_upwards [hT (eventually_ge_atTop 0)] with L hL
    exact integral_gridStep hL (N L) (F L)
  refine (tendsto_integral_filter_of_dominated_convergence
    (fun u => K * 2 ^ p * (1 + ‖u‖) ^ (-p)) ?_ ?_ ?_ ?_).congr' hrep
  · refine Eventually.of_forall fun L => ?_
    refine (Finset.measurable_sum _ fun τ _ => ?_).aestronglyMeasurable
    exact measurable_const.indicator (measurableSet_tupleCell _ _)
  · filter_upwards [hev, hbd] with L hL hb
    obtain ⟨hNL, hhL, hh1, -⟩ := hL
    refine Eventually.of_forall fun u => ?_
    by_cases hu : ∃ τ : Fin r → Fin (N L) × Fin (N L), u ∈ tupleCell (T L / N L) (gridTuple (T L) (N L) τ)
    · obtain ⟨τ, hτ⟩ := hu
      rw [gridStep_eq_of_mem hhL _ hτ]
      refine (hb τ).trans ?_
      have hd := norm_sub_le_of_mem_tupleCell hhL.le hτ
      have hnu : ‖u‖ ≤ ‖gridTuple (T L) (N L) τ‖ + 1 := by
        have := norm_sub_norm_le u (gridTuple (T L) (N L) τ)
        linarith
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left
        (rpow_neg_le_two_mul (norm_nonneg _) (norm_nonneg _) hp0
          (by linarith [norm_nonneg (gridTuple (T L) (N L) τ)])) hK
    · push Not at hu
      rw [gridStep_eq_zero _ hu, norm_zero]
      positivity
  · have : (volume : Measure (ℝ × ℝ)).IsAddHaarMeasure := Measure.prod.instIsAddHaarMeasure _ _
    have hfin : ((Module.finrank ℝ (Fin r → ℝ × ℝ) : ℕ) : ℝ) < p := by
      rw [Module.finrank_pi_fintype]
      simp only [Module.finrank_prod, Module.finrank_self, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, smul_eq_mul]
      simpa [mul_comm] using hp
    exact (integrable_one_add_norm hfin).const_mul _
  · refine Eventually.of_forall fun u => ?_
    classical
    let q : ι → Fin r → ℝ × ℝ := fun L =>
      if h : ∃ τ : Fin r → Fin (N L) × Fin (N L), u ∈ tupleCell (T L / N L) (gridTuple (T L) (N L) τ)
      then gridTuple (T L) (N L) h.choose else u
    have hmem : ∀ᶠ L in l, ∃ τ : Fin r → Fin (N L) × Fin (N L),
        u ∈ tupleCell (T L / N L) (gridTuple (T L) (N L) τ) := by
      filter_upwards [hev, hT (eventually_ge_atTop (2 * ‖u‖ + 3))] with L hL hL'
      exact exists_mem_tupleCell hL.1 hL.2.1 hL.2.2.1 u hL'
    have hq : Tendsto q l (𝓝 u) := by
      rw [tendsto_iff_norm_sub_tendsto_zero]
      refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hh
      filter_upwards [hmem, hev] with L hL hL'
      simp only [q, dite_eq_left hL]
      rw [norm_sub_rev]
      exact norm_sub_le_of_mem_tupleCell hL'.2.1.le hL.choose_spec
    refine (hconv u q hq).congr' ?_
    filter_upwards [hmem, hev] with L hL hL'
    simp only [q, dite_eq_left hL]
    exact (gridStep_eq_of_mem hL'.2.1 _ hL.choose_spec).symm

/-- **Riemann sums on centred grids** (PROVEN). -/
theorem tendsto_gridSum {r : ℕ} (N : ℝ → ℕ) (F : ℝ → (Fin r → ℝ × ℝ) → ℂ)
    (g : (Fin r → ℝ × ℝ) → ℂ) (hN : ∀ᶠ L in atTop, 0 < N L)
    (hh : Tendsto (fun L => L / N L) atTop (𝓝 0)) {K p : ℝ} (hp : ((2 * r : ℕ) : ℝ) < p)
    (hK : 0 ≤ K)
    (hbd : ∀ᶠ L in atTop, ∀ τ : Fin r → Fin (N L) × Fin (N L),
      ‖F L (gridTuple L (N L) τ)‖ ≤ K * (1 + ‖gridTuple L (N L) τ‖) ^ (-p))
    (hconv : ∀ (u : Fin r → ℝ × ℝ) (q : ℝ → Fin r → ℝ × ℝ), Tendsto q atTop (𝓝 u) →
      Tendsto (fun L => F L (q L)) atTop (𝓝 (g u))) :
    Tendsto (fun L => ((L / N L : ℝ) : ℂ) ^ (2 * r) *
      ∑ τ : Fin r → Fin (N L) × Fin (N L), F L (gridTuple L (N L) τ)) atTop (𝓝 (∫ u, g u)) :=
  tendsto_gridSum_filter id tendsto_id N F g hN hh hp hK hbd hconv

end TiltedIsing.Impl.Reference
