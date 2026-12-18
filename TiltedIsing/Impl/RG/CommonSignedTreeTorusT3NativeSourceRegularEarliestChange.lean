-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceRegularShellRows
import Mathlib.Tactic

/-! # Regular-shell Taylor rows from an earliest-change split of functions

The target of eq. (5.40) [`eq:finite-source-shell-difference`] is, for
`0 ≤ j < J` and fixed source positions,
`|W^{N,θ}_{j,m}(e) - W_{j,m}(e)| ≤ C_F^m 2^{-κ j} e^{-c √(N s_j)}`.
Its proof (the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]) marks the earliest finite-size difference: a
difference first occurring at scale `k ≤ j` pays its own mark
`e^{-c √(N s_k)}` and at most `2^{b(j-k)}` for the Taylor gain it lacks on the
way to `j`, and `eq:winding-pays-relevance` sums these marks.

This file states that step at the level of functions of the sources. If the
difference is a finite sum over the earliest changed scale of functions with
their own Taylor rows, or a telescoping sum along hybrid prefixes, then the
difference has the rows read by `physicalT3_nativeSourceScalarPieces_of_taylorRows`.
In the wrapper's index `l = j - k`.
-/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Transfer

/-- The ordered scalar Taylor order is additive in its coefficient array. -/
theorem hmsosSampledScalarOrder_sum {E : Finset CoefficientRgEdge} (m : ℕ) {ι : Type*}
    (S : Finset ι) (K : ι → (Fin (m + 1) → E) → ℂ) (A : CoefficientRgFiniteSource E) :
    hmsosSampledScalarOrder m (fun e => ∑ i ∈ S, K i e) A =
      ∑ i ∈ S, hmsosSampledScalarOrder m (K i) A := by
  unfold hmsosSampledScalarOrder
  simp_rw [Finset.sum_mul]
  exact Finset.sum_comm

/-- On the source disc `|E| B r ≤ 1/2`, the order series of a family of
Taylor rows is absolutely summable. -/
theorem hmsosSampledScalarTaylorRows_summable {E : Finset CoefficientRgEdge}
    {r B factor : ℝ} {f : CoefficientRgFiniteSource E → ℂ}
    (R : HmsosSampledScalarTaylorRows E r B factor f)
    (hr : 0 ≤ r) (hB : 0 ≤ B) (hf : 0 ≤ factor)
    (hdisc : (E.card : ℝ) * B * r ≤ 1 / 2)
    (A : CoefficientRgFiniteSource E) (hA : ‖A‖ ≤ r) :
    Summable (fun m => hmsosSampledScalarOrder m (R.coefficient m) A) := by
  classical
  let a := (E.card : ℝ) * B * r
  have ha : 0 ≤ a := by dsimp only [a]; positivity
  have horder (m : ℕ) :
      ‖hmsosSampledScalarOrder m (R.coefficient m) A‖ ≤ (1 / 2 : ℝ) ^ (m + 1) * factor := by
    calc
      _ ≤ ∑ e : Fin (m + 1) → E, ‖R.coefficient m e * ∏ i, A (e i)‖ := norm_sum_le _ _
      _ ≤ ∑ _e : Fin (m + 1) → E, (B ^ (m + 1) * factor) * r ^ (m + 1) := by
        refine Finset.sum_le_sum fun e _ => ?_
        rw [norm_mul, norm_prod]
        have hsource : (∏ i, ‖A (e i)‖) ≤ r ^ (m + 1) := by
          calc
            _ ≤ ∏ _ : Fin (m + 1), r := Finset.prod_le_prod₀
              (fun _ _ => norm_nonneg _) (fun i _ => (norm_le_pi_norm A (e i)).trans hA)
            _ = _ := by simp
        exact mul_le_mul (R.bound m e) hsource (by positivity) (by positivity)
      _ = a ^ (m + 1) * factor := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
          Fintype.card_coe, nsmul_eq_mul]
        push_cast
        dsimp only [a]
        rw [mul_pow, mul_pow]
        ring
      _ ≤ (1 / 2 : ℝ) ^ (m + 1) * factor :=
        mul_le_mul_of_nonneg_right (pow_le_pow_left₀ ha hdisc _) hf
  have hg : Summable (fun m : ℕ => (1 / 2 : ℝ) ^ (m + 1) * factor) := by
    have := (summable_geometric_of_norm_lt_one (x := (1 / 2 : ℝ)) (by norm_num)).mul_right
      ((1 / 2 : ℝ) * factor)
    refine this.congr fun m => ?_
    ring
  exact Summable.of_norm_bounded hg horder

/-- Earliest-change split of functions: if the shell-`j` difference is a sum
over `l ≤ j` (the earliest changed scale being `j - l`) of functions with
Taylor rows paying `2^(b l) 2^(-(j-l)/2) exp(-c √(N s_(j-l)))`, then it has the
regular-shell rows with factor `dyadicSourceTerm (1/2) c' (N · A.shell.dStar) j`.
The constant `C` precedes the chart, torus, shell, support and rows. -/
theorem physicalT3_regularShellTaylorRows_of_earliestChangeSplit
    (lo b c c' : ℝ) (hlo : 0 < lo) (hc' : 0 < c') (hcc' : c' < c) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (A : AdaptedInfraredCutoffData) (T : RGTorusShape) (j : ℕ)
        {E : Finset CoefficientRgEdge} (r L : ℝ) (_hr : 0 ≤ r) (_hL : 0 ≤ L)
        (_hdisc : (E.card : ℝ) * L * r ≤ 1 / 2)
        (f : CoefficientRgFiniteSource E → ℂ) (g : ℕ → CoefficientRgFiniteSource E → ℂ),
        let s := infraredScale (physicalNativeShellChart A).shell
        let N : ℝ := (T.scale : ℕ)
        lo ≤ N * s j →
        (∀ X, ‖X‖ ≤ r → f X = ∑ l ∈ Finset.range (j + 1), g l X) →
        (∀ l ≤ j, Nonempty (HmsosSampledScalarTaylorRows E r L
          ((2 : ℝ) ^ (b * (l : ℝ)) * (2 : ℝ) ^ (-((j - l : ℕ) : ℝ) / 2) *
            Real.exp (-c * Real.sqrt (N * s (j - l)))) (g l))) →
        Nonempty (HmsosSampledScalarTaylorRows E r (max C 1 * L)
          (dyadicSourceTerm (1 / 2) c' (N * A.shell.dStar.val) j) f) := by
  obtain ⟨C, hC, hWrap⟩ :=
    physicalT3_regularShellTaylorRows_of_earliestShellRows lo b c c' hlo hc' hcc'
  refine ⟨C, hC, ?_⟩
  intro A T j E r L hr hL hdisc f g s N hsize hf hg
  classical
  let factor (l : ℕ) : ℝ := (2 : ℝ) ^ (b * (l : ℝ)) * (2 : ℝ) ^ (-((j - l : ℕ) : ℝ) / 2) *
    Real.exp (-c * Real.sqrt (N * s (j - l)))
  have hfactor (l : ℕ) : 0 ≤ factor l := by unfold factor; positivity
  let R (l : ℕ) (hl : l ≤ j) : HmsosSampledScalarTaylorRows E r L (factor l) (g l) :=
    (hg l hl).some
  let row (m : ℕ) (e : Fin (m + 1) → E) (l : ℕ) : ℂ :=
    if hl : l ≤ j then (R l hl).coefficient m e else 0
  let coef (m : ℕ) (e : Fin (m + 1) → E) : ℂ := ∑ l ∈ Finset.range (j + 1), row m e l
  refine hWrap A T j r L hL f coef row hsize (fun _ _ => rfl) ?_ ?_
  · intro m e l hl
    have h := (R l hl).bound m e
    simp only [row, hl, dite_true]
    refine h.trans_eq ?_
    unfold factor
    ring
  · intro X hX
    have hsum (l : ℕ) (hl : l ∈ Finset.range (j + 1)) :
        Summable (fun m => hmsosSampledScalarOrder m (row m · l) X) := by
      have hlj := Nat.le_of_lt_succ (Finset.mem_range.mp hl)
      have h := hmsosSampledScalarTaylorRows_summable (R l hlj) hr hL (hfactor l) hdisc X hX
      refine h.congr fun m => ?_
      simp only [row, hlj, dite_true]
    rw [hf X hX]
    simp_rw [coef, hmsosSampledScalarOrder_sum]
    rw [Summable.tsum_finsetSum hsum]
    refine Finset.sum_congr rfl fun l hl => ?_
    have hlj := Nat.le_of_lt_succ (Finset.mem_range.mp hl)
    rw [(R l hlj).expansion X hX]
    simp only [row, hlj, dite_true]

/-- Telescoping form of the earliest-change split. Let `H k` be the hybrid
prefix in which the first `k` shells are replaced by their bulk values, so that
`H 0` is the finite-volume quantity and `H (j+1)` the bulk one. If every
increment `H k - H (k+1)`, whose earliest finite-size difference is at scale
`k`, has Taylor rows paying `2^(b(j-k)) 2^(-k/2) exp(-c √(N s_k))`, then the
difference `H 0 - H (j+1)` has the regular-shell rows (the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]). -/
theorem physicalT3_regularShellTaylorRows_of_hybridIncrements
    (lo b c c' : ℝ) (hlo : 0 < lo) (hc' : 0 < c') (hcc' : c' < c) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (A : AdaptedInfraredCutoffData) (T : RGTorusShape) (j : ℕ)
        {E : Finset CoefficientRgEdge} (r L : ℝ) (_hr : 0 ≤ r) (_hL : 0 ≤ L)
        (_hdisc : (E.card : ℝ) * L * r ≤ 1 / 2)
        (f : CoefficientRgFiniteSource E → ℂ) (H : ℕ → CoefficientRgFiniteSource E → ℂ),
        let s := infraredScale (physicalNativeShellChart A).shell
        let N : ℝ := (T.scale : ℕ)
        lo ≤ N * s j →
        (∀ X, ‖X‖ ≤ r → f X = H 0 X - H (j + 1) X) →
        (∀ k ≤ j, Nonempty (HmsosSampledScalarTaylorRows E r L
          ((2 : ℝ) ^ (b * ((j - k : ℕ) : ℝ)) * (2 : ℝ) ^ (-(k : ℝ) / 2) *
            Real.exp (-c * Real.sqrt (N * s k))) (fun X => H k X - H (k + 1) X))) →
        Nonempty (HmsosSampledScalarTaylorRows E r (max C 1 * L)
          (dyadicSourceTerm (1 / 2) c' (N * A.shell.dStar.val) j) f) := by
  obtain ⟨C, hC, hSplit⟩ :=
    physicalT3_regularShellTaylorRows_of_earliestChangeSplit lo b c c' hlo hc' hcc'
  refine ⟨C, hC, ?_⟩
  intro A T j E r L hr hL hdisc f H s N hsize hf hH
  refine hSplit A T j r L hr hL hdisc f (fun l X => H (j - l) X - H (j - l + 1) X) hsize ?_ ?_
  · intro X hX
    rw [hf X hX]
    have h := Finset.sum_range_sub' (fun k => H k X) (j + 1)
    rw [← Finset.sum_range_reflect] at h
    refine h.symm.trans ?_
    refine Finset.sum_congr rfl fun l hl => ?_
    have hlj := Nat.le_of_lt_succ (Finset.mem_range.mp hl)
    have : j + 1 - 1 - l = j - l := by omega
    simp only [this]
  · intro l hl
    have hk : j - l ≤ j := Nat.sub_le j l
    have hjk : j - (j - l) = l := by omega
    obtain ⟨R⟩ := hH (j - l) hk
    rw [hjk] at R
    exact ⟨R⟩

end TiltedIsing.Impl.RG.Packet3
