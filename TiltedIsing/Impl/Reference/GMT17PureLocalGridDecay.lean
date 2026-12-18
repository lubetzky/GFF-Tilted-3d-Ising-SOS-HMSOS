-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PureLocalImageIdentity
public import TiltedIsing.Impl.Reference.GMT17PureLocalShellDecay
public import TiltedIsing.Impl.Reference.GMT17PureLocalTreeBound
import Mathlib.Tactic

/-!
# The tree-line decay of the first shell, and the first-step cluster bound

Step (E3) of ingredient (e) of the cluster bound (sub-step (3) of the construction lemma ): the first-shell position propagator is summable on every sample grid of spacing at most
`π/c₀`, uniformly in the volume. Together with the image identity (E1,
`positionPropagator_zero_eq_image`) and the planar decay (E2, `planarShell_decay`) this proves
`FirstShellGridDecay`, hence the cluster bound at `J = 0` with no premise. This is the tree-line
decay of GMT17 §6.1 (arXiv:1406.7710; BM04 §2, arXiv:cond-mat/0303319): the propagator lines of
the Battle–Brydges–Federbush tree are summed in position space with the polynomial decay of the
single-scale propagator.

The lattice sums are elementary: with `w(u) = (1+|u|)^{-2}`, the telescoping bound
`h w(t + h) ≤ (1+t)^{-1} - (1+t+h)^{-1}` (`t ≥ 0`) gives `h Σ_{b ∈ ℕ} w(t₀ + hb) ≤ 1 + h`, hence
`h Σ_{z ∈ ℤ} w(hz - a) ≤ 2(1+h)` for every `a` and every spacing `h > 0`. The images of a grid
point under the torus periods are distinct points of the lattice `hℤ`, so the image series summed
over the grid is dominated by the full lattice sum.

## Statement

* `latticeWeight_int_sum` (PROVEN): `h > 0` ⇒ `Σ_{z ∈ ℤ} h w(hz - a)` converges and is `≤ 2(1+h)`.
* `norm_imageSeries_le` (PROVEN): if `‖G y‖ ≤ C w(y₁) w(y₂)` then
 `‖Σ_k imageSign k · G(x - Lk)‖ ≤ C · imageRow L x₁ · imageRow L x₂`.
* `firstShellGridDecay` (PROVEN, premise `c₀ > 0` only): `FirstShellGridDecay P c0`, with the
 constant `D = 2C(2(1 + π/c₀))²`, `C` the planar decay constant of `planarShell_decay`
 (maximised over the two chiralities). Quantifier order as in the definition: `D` before `L`, `N`.
* `pureLocalCumulantBound_zero` (PROVEN, premise `c₀ > 0` only): one `ε > 0` such that
 `PureLocalCumulantBound c0 t 0 L` for all `|t| < ε` and all `L ≥ 1`
 (sub-step (3) at `J = 0`; stronger than the `∀ᶠ L` form).
-/

@[expose] public section

open scoped BigOperators ContDiff

namespace TiltedIsing.Impl.Reference

open TiltedIsing.Impl.RG

/-! ### One-dimensional lattice sums -/

/-- The one-dimensional lattice weight `(1+|u|)^{-2}`. -/
noncomputable def latticeWeight (u : ℝ) : ℝ := ((1 + |u|) ^ 2)⁻¹

theorem latticeWeight_nonneg (u : ℝ) : 0 ≤ latticeWeight u := by
  unfold latticeWeight; positivity

theorem latticeWeight_le_one (u : ℝ) : latticeWeight u ≤ 1 := by
  unfold latticeWeight
  apply inv_le_one_of_one_le₀
  nlinarith [abs_nonneg u]

theorem latticeWeight_neg (u : ℝ) : latticeWeight (-u) = latticeWeight u := by
  simp [latticeWeight, abs_neg]

/-- The telescoping step `h w(t + h) ≤ (1+t)^{-1} - (1+t+h)^{-1}` for `t ≥ 0`. -/
theorem mul_latticeWeight_le {t h : ℝ} (ht : 0 ≤ t) (hh : 0 < h) :
    h * latticeWeight (t + h) ≤ (1 + t)⁻¹ - (1 + (t + h))⁻¹ := by
  unfold latticeWeight
  rw [abs_of_nonneg (by linarith : 0 ≤ t + h)]
  have h1 : 0 < 1 + t := by linarith
  have h2 : 0 < 1 + (t + h) := by linarith
  have key : (1 + t)⁻¹ - (1 + (t + h))⁻¹ = h / ((1 + t) * (1 + (t + h))) := by
    field_simp; ring
  rw [key, ← div_eq_mul_inv]
  apply div_le_div_of_nonneg_left hh.le (by positivity)
  nlinarith

/-- Half-line sums: `h Σ_{b ∈ ℕ} w(t₀ + hb) ≤ 1 + h` for `t₀ ≥ 0`. -/
theorem latticeWeight_nat_sum {t₀ h : ℝ} (ht : 0 ≤ t₀) (hh : 0 < h) :
    Summable (fun b : ℕ => h * latticeWeight (t₀ + h * b)) ∧
      ∑' b : ℕ, h * latticeWeight (t₀ + h * b) ≤ 1 + h := by
  have hnn : ∀ b : ℕ, 0 ≤ h * latticeWeight (t₀ + h * b) :=
    fun b => mul_nonneg hh.le (latticeWeight_nonneg _)
  have hpart : ∀ n : ℕ, ∑ b ∈ Finset.range n, h * latticeWeight (t₀ + h * b) ≤ 1 + h := by
    intro n
    cases n with
    | zero => simp; linarith
    | succ n =>
      rw [Finset.sum_range_succ']
      let φ : ℕ → ℝ := fun b => (1 + (t₀ + h * (b : ℝ)))⁻¹
      have hstep : ∀ b ∈ Finset.range n,
          h * latticeWeight (t₀ + h * ((b + 1 : ℕ) : ℝ)) ≤ φ b - φ (b + 1) := by
        intro b _
        have hb : 0 ≤ t₀ + h * (b : ℝ) := by positivity
        have := mul_latticeWeight_le hb hh
        have e1 : t₀ + h * ((b + 1 : ℕ) : ℝ) = t₀ + h * (b : ℝ) + h := by push_cast; ring
        simp only [φ, e1]
        convert this using 3
      have hsum := Finset.sum_le_sum hstep
      rw [Finset.sum_range_sub'] at hsum
      have hφ0 : φ 0 ≤ 1 := by
        simp only [φ, Nat.cast_zero, mul_zero, add_zero]
        exact inv_le_one_of_one_le₀ (by linarith)
      have hφn : 0 ≤ φ n := by simp only [φ]; positivity
      have h0 : h * latticeWeight (t₀ + h * ((0 : ℕ) : ℝ)) ≤ h := by
        have := latticeWeight_le_one (t₀ + h * ((0 : ℕ) : ℝ))
        nlinarith
      linarith
  exact ⟨summable_of_sum_range_le hnn hpart, Real.tsum_le_of_sum_range_le hnn hpart⟩

/-- **Lattice sums** (PROVEN): `h Σ_{z ∈ ℤ} w(hz - a) ≤ 2(1+h)` for every `a` and `h > 0`. -/
theorem latticeWeight_int_sum (a : ℝ) {h : ℝ} (hh : 0 < h) :
    Summable (fun z : ℤ => h * latticeWeight (h * z - a)) ∧
      ∑' z : ℤ, h * latticeWeight (h * z - a) ≤ 2 * (1 + h) := by
  set z₀ : ℤ := ⌈a / h⌉
  set t₀ : ℝ := h * z₀ - a
  have ht0 : 0 ≤ t₀ := by
    have h1 := Int.le_ceil (a / h)
    rw [div_le_iff₀ hh] at h1
    simp only [t₀]
    linarith
  have ht1 : t₀ < h := by
    have h1 := Int.ceil_lt_add_one (a / h)
    have h2 : h * (z₀ : ℝ) < h * (a / h + 1) := mul_lt_mul_of_pos_left h1 hh
    rw [mul_add, mul_div_cancel₀ _ hh.ne', mul_one] at h2
    simp only [t₀]
    linarith
  set F : ℤ → ℝ := fun z => h * latticeWeight (h * z - a)
  obtain ⟨hs1, hb1⟩ := latticeWeight_nat_sum ht0 hh
  obtain ⟨hs2, hb2⟩ := latticeWeight_nat_sum (t₀ := h - t₀) (by linarith) hh
  let G : ℤ → ℝ := fun v => F (v + z₀)
  have e1 : (fun n : ℕ => G n) = fun b : ℕ => h * latticeWeight (t₀ + h * b) := by
    funext n
    simp only [G, F, t₀]
    congr 2
    push_cast; ring
  have e2 : (fun n : ℕ => G (-(n + 1))) = fun b : ℕ => h * latticeWeight (h - t₀ + h * b) := by
    funext n
    simp only [G, F, t₀]
    rw [← latticeWeight_neg]
    congr 2
    push_cast; ring
  have hG1 : Summable (fun n : ℕ => G n) := by rw [e1]; exact hs1
  have hG2 : Summable (fun n : ℕ => G (-(n + 1))) := by rw [e2]; exact hs2
  have hGs : Summable G := Summable.of_nat_of_neg_add_one hG1 hG2
  have hFs : Summable F := (Equiv.addRight z₀).summable_iff.mp hGs
  refine ⟨hFs, ?_⟩
  change ∑' z, F z ≤ _
  rw [← (Equiv.addRight z₀).tsum_eq F]
  change ∑' v, G v ≤ _
  rw [tsum_of_nat_of_neg_add_one hG1 hG2, e1, e2]
  linarith

theorem summable_latticeWeight_sub (a : ℝ) {h : ℝ} (hh : 0 < h) :
    Summable (fun z : ℤ => latticeWeight (h * z - a)) :=
  (summable_mul_left_iff hh.ne').mp (latticeWeight_int_sum a hh).1

/-! ### Image rows -/

/-- The image row `Σ_{k ∈ ℤ} w(y - Lk)`. -/
noncomputable def imageRow (L y : ℝ) : ℝ := ∑' k : ℤ, latticeWeight (y - L * k)

theorem summable_imageRow_terms {L : ℝ} (hL : 0 < L) (y : ℝ) :
    Summable (fun k : ℤ => latticeWeight (y - L * k)) := by
  have := summable_latticeWeight_sub y hL
  refine this.congr fun k => ?_
  rw [← latticeWeight_neg]
  congr 1; ring

theorem imageRow_nonneg (L y : ℝ) : 0 ≤ imageRow L y :=
  tsum_nonneg fun _ => latticeWeight_nonneg _

theorem imageRow_neg (L y : ℝ) : imageRow L (-y) = imageRow L y := by
  unfold imageRow
  rw [← (Equiv.neg ℤ).tsum_eq]
  congr 1
  funext k
  rw [← latticeWeight_neg]
  congr 1
  simp only [Equiv.neg_apply, Int.cast_neg]
  ring

/-- **The image series is dominated by the image rows** (PROVEN). -/
theorem norm_imageSeries_le {G : ℝ × ℝ → ℂ} {C : ℝ}
    (hG : ∀ y, ‖G y‖ ≤ C * (latticeWeight y.1 * latticeWeight y.2)) {L : ℝ} (hL : 0 < L)
    (x : ℝ × ℝ) :
    ‖∑' k : ℤ × ℤ, imageSign k * G (x - (L * (k.1 : ℝ), L * (k.2 : ℝ)))‖ ≤
      C * (imageRow L x.1 * imageRow L x.2) := by
  have h1 := summable_imageRow_terms hL x.1
  have h2 := summable_imageRow_terms hL x.2
  have hprod : Summable (fun k : ℤ × ℤ =>
      latticeWeight (x.1 - L * k.1) * latticeWeight (x.2 - L * k.2)) :=
    h1.mul_of_nonneg h2 (fun _ => latticeWeight_nonneg _) (fun _ => latticeWeight_nonneg _)
  have hdom : ∀ k : ℤ × ℤ, ‖imageSign k * G (x - (L * (k.1 : ℝ), L * (k.2 : ℝ)))‖ ≤
      C * (latticeWeight (x.1 - L * k.1) * latticeWeight (x.2 - L * k.2)) := by
    intro k
    rw [norm_mul, norm_imageSign, one_mul]
    exact hG _
  have hsn : Summable (fun k : ℤ × ℤ =>
      ‖imageSign k * G (x - (L * (k.1 : ℝ), L * (k.2 : ℝ)))‖) :=
    (hprod.mul_left C).of_nonneg_of_le (fun _ => norm_nonneg _) hdom
  calc _ ≤ ∑' k : ℤ × ℤ, ‖imageSign k * G (x - (L * (k.1 : ℝ), L * (k.2 : ℝ)))‖ :=
        norm_tsum_le_tsum_norm hsn
    _ ≤ ∑' k : ℤ × ℤ, C * (latticeWeight (x.1 - L * k.1) * latticeWeight (x.2 - L * k.2)) :=
        hsn.tsum_le_tsum hdom (hprod.mul_left C)
    _ = C * (imageRow L x.1 * imageRow L x.2) := by
        rw [tsum_mul_left, imageRow, imageRow, h1.tsum_mul_tsum h2 hprod]

/-- The images of the grid points are distinct lattice points. -/
theorem gridImage_injective (N : ℕ) :
    Function.Injective (fun p : Fin N × ℤ => ((p.1 : ℕ) : ℤ) - N * p.2) := by
  rintro ⟨r, k⟩ ⟨r', k'⟩ h
  simp only at h
  have hr : ((r : ℕ) : ℤ) < N := by exact_mod_cast r.isLt
  have hr' : ((r' : ℕ) : ℤ) < N := by exact_mod_cast r'.isLt
  have hr0 : (0 : ℤ) ≤ ((r : ℕ) : ℤ) := Int.natCast_nonneg _
  have hr0' : (0 : ℤ) ≤ ((r' : ℕ) : ℤ) := Int.natCast_nonneg _
  have hN : (0 : ℤ) ≤ N := Int.natCast_nonneg _
  have hk : k = k' := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · have : (0 : ℤ) ≤ (k' - k - 1) * N := mul_nonneg (by linarith) hN
      nlinarith
    · have : (0 : ℤ) ≤ (k - k' - 1) * N := mul_nonneg (by linarith) hN
      nlinarith
  subst hk
  have : ((r : ℕ) : ℤ) = ((r' : ℕ) : ℤ) := by linarith
  exact Prod.ext (Fin.ext (by exact_mod_cast this)) rfl

/-- **Grid rows** (PROVEN): `(L/N) Σ_{r < N} imageRow L ((L/N) r - a) ≤ 2(1 + L/N)`. -/
theorem sum_imageRow_le {L : ℝ} (hL : 0 < L) {N : ℕ} (hN : 0 < N) (a : ℝ) :
    (L / N) * ∑ r : Fin N, imageRow L ((L / N) * ((r : ℕ) : ℝ) - a) ≤ 2 * (1 + L / N) := by
  set h := L / (N : ℝ) with hhdef
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  have hh : 0 < h := div_pos hL hNr
  have hLh : L = h * N := by rw [hhdef]; field_simp
  set F : ℤ → ℝ := fun z => latticeWeight (h * z - a)
  have hF : Summable F := summable_latticeWeight_sub a hh
  have hFnn : ∀ z, 0 ≤ F z := fun _ => latticeWeight_nonneg _
  set ι := fun p : Fin N × ℤ => ((p.1 : ℕ) : ℤ) - N * p.2
  have hι := gridImage_injective N
  have hFι : Summable (F ∘ ι) := hF.comp_injective hι
  have hrow : ∀ r : Fin N, imageRow L (h * ((r : ℕ) : ℝ) - a) = ∑' k : ℤ, (F ∘ ι) (r, k) := by
    intro r
    unfold imageRow
    congr 1
    funext k
    simp only [Function.comp, F, ι, hLh]
    congr 1
    push_cast; ring
  have e : ∑' p : Fin N × ℤ, (F ∘ ι) p = ∑ r : Fin N, ∑' k : ℤ, (F ∘ ι) (r, k) := by
    rw [hFι.tsum_prod' (fun r => hFι.prod_factor r), tsum_fintype]
  have hsum : ∑ r : Fin N, imageRow L (h * ((r : ℕ) : ℝ) - a) ≤ ∑' z : ℤ, F z := by
    simp_rw [hrow]
    rw [← e]
    exact tsum_comp_le_tsum_of_inj hF hFnn hι
  have hint := (latticeWeight_int_sum a hh).2
  rw [tsum_mul_left] at hint
  calc h * ∑ r : Fin N, imageRow L (h * ((r : ℕ) : ℝ) - a) ≤ h * ∑' z : ℤ, F z :=
        mul_le_mul_of_nonneg_left hsum hh.le
    _ ≤ 2 * (1 + h) := hint

namespace GMT20Parameters

variable (P : GMT20Parameters) (c0 : ℝ)

/-- Every single-scale multiplier is compactly supported (in `|q| ≤ c₀`). -/
theorem hasCompactSupport_shellMultiplier (hc : 0 < c0) (k : ℕ) (z : ℂ) (w : ℤˣ) :
    HasCompactSupport (P.shellMultiplier c0 k z w) := by
  apply HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : ℝ × ℝ) c0)
  intro q hq
  rw [Metric.mem_closedBall, dist_zero_right]
  by_contra hlt
  push Not at hlt
  apply hq
  apply P.shellMultiplier_eq_zero_of_le c0 hc k z w
  rw [Prod.norm_def] at hlt
  rcases le_max_iff.mp (le_of_lt hlt) with h | h
  · exact h.trans ((Real.norm_eq_abs _).le.trans (abs_fst_le_planeNorm q))
  · exact h.trans ((Real.norm_eq_abs _).le.trans (abs_snd_le_planeNorm q))

/-- The planar decay of a smooth single-scale multiplier, uniformly in the chirality, in
product form (PROVEN, premise: smoothness). -/
theorem planarShell_decay_uniform_of_contDiff (hc : 0 < c0) {k : ℕ} {z : ℂ}
    (hm : ∀ w, ContDiff ℝ ∞ (P.shellMultiplier c0 k z w)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (w : ℤˣ) (y : ℝ × ℝ),
      ‖shellInverseFourierInterpolation (P.shellMultiplier c0 k z w) y‖ ≤
        C * (latticeWeight y.1 * latticeWeight y.2) := by
  obtain ⟨C₁, hC₁, h₁⟩ := planar_decay_of_contDiff (hm 1) (P.hasCompactSupport_shellMultiplier c0 hc k z 1)
  obtain ⟨C₂, hC₂, h₂⟩ :=
    planar_decay_of_contDiff (hm (-1)) (P.hasCompactSupport_shellMultiplier c0 hc k z (-1))
  refine ⟨C₁ + C₂, by positivity, fun w y => ?_⟩
  have hpos : 0 < (1 + |y.1|) ^ 2 * (1 + |y.2|) ^ 2 := by positivity
  have hw : latticeWeight y.1 * latticeWeight y.2 = ((1 + |y.1|) ^ 2 * (1 + |y.2|) ^ 2)⁻¹ := by
    simp only [latticeWeight, mul_inv]
  rw [hw, ← div_eq_mul_inv, le_div_iff₀ hpos]
  rcases Int.units_eq_one_or w with rfl | rfl
  · exact (h₁ y).trans (by linarith)
  · exact (h₂ y).trans (by linarith)

/-- The first-shell case of `planarShell_decay_uniform_of_contDiff`. -/
theorem planarShell_decay_uniform (hc : 0 < c0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (w : ℤˣ) (y : ℝ × ℝ),
      ‖shellInverseFourierInterpolation (P.shellMultiplier c0 0 0 w) y‖ ≤
        C * (latticeWeight y.1 * latticeWeight y.2) :=
  P.planarShell_decay_uniform_of_contDiff c0 hc (P.contDiff_shellMultiplier_zero c0 hc)

/-- One grid row of the single-scale propagator, from the image identity. -/
theorem norm_positionPropagator_le (hc : 0 < c0) {k : ℕ} {z : ℂ}
    (hm : ∀ w, ContDiff ℝ ∞ (P.shellMultiplier c0 k z w)) {C : ℝ}
    (hG : ∀ (w : ℤˣ) (y : ℝ × ℝ),
      ‖shellInverseFourierInterpolation (P.shellMultiplier c0 k z w) y‖ ≤
        C * (latticeWeight y.1 * latticeWeight y.2))
    {L : ℝ} (hL : 0 < L) (w : ℤˣ) (x : ℝ × ℝ) :
    ‖P.positionPropagator c0 L k z w x‖ ≤ C * (imageRow L x.1 * imageRow L x.2) := by
  rw [P.positionPropagator_eq_image c0 hc hL k z w (hm w) x]
  exact norm_imageSeries_le (hG w) hL x

/-- The tree-line decay at scale `k` with absorbed ratio `z`, as a closed statement: the
single-scale position propagator is summable on every sample grid of spacing at most `π/c₀`,
uniformly in the volume. At `(k, z) = (0, 0)` this is `FirstShellGridDecay`. -/
def ShellGridDecay (k : ℕ) (z : ℂ) : Prop :=
  ∃ D : ℝ, ∀ L : ℝ, 1 ≤ L → ∀ N : ℕ, 0 < N → L ≤ N * (Real.pi / c0) →
    ∀ (w : ℤˣ) (j : Fin N × Fin N), (L / N) ^ 2 * ∑ j' : Fin N × Fin N,
      (‖P.positionPropagator c0 L k z w (samplePoint L N j' - samplePoint L N j)‖ +
        ‖P.positionPropagator c0 L k z w (samplePoint L N j - samplePoint L N j')‖) ≤ D

/-- **The tree-line decay at one scale** (PROVEN, premise: smoothness of the multiplier). -/
theorem shellGridDecay_of_contDiff (hc : 0 < c0) {k : ℕ} {z : ℂ}
    (hm : ∀ w, ContDiff ℝ ∞ (P.shellMultiplier c0 k z w)) : P.ShellGridDecay c0 k z := by
  obtain ⟨C, hC, hG⟩ := P.planarShell_decay_uniform_of_contDiff c0 hc hm
  refine ⟨2 * C * (2 * (1 + Real.pi / c0)) ^ 2, fun L hL N hN hsp w j => ?_⟩
  have hL0 : 0 < L := by linarith
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  set h := L / (N : ℝ) with hhdef
  have hh : 0 < h := div_pos hL0 hNr
  have hhle : h ≤ Real.pi / c0 := by
    rw [hhdef, div_le_iff₀ hNr]; linarith [hsp, mul_comm (N : ℝ) (Real.pi / c0)]
  set a₁ : ℝ := h * ((j.1 : ℕ) : ℝ)
  set a₂ : ℝ := h * ((j.2 : ℕ) : ℝ)
  set R₁ : Fin N → ℝ := fun r => imageRow L (h * ((r : ℕ) : ℝ) - a₁)
  set R₂ : Fin N → ℝ := fun r => imageRow L (h * ((r : ℕ) : ℝ) - a₂)
  have hdiff1 : ∀ j' : Fin N × Fin N,
      (samplePoint L N j' - samplePoint L N j).1 = h * ((j'.1 : ℕ) : ℝ) - a₁ := by
    intro j'; simp [samplePoint, a₁, h]
  have hdiff2 : ∀ j' : Fin N × Fin N,
      (samplePoint L N j' - samplePoint L N j).2 = h * ((j'.2 : ℕ) : ℝ) - a₂ := by
    intro j'; simp [samplePoint, a₂, h]
  have hterm : ∀ j' : Fin N × Fin N,
      ‖P.positionPropagator c0 L k z w (samplePoint L N j' - samplePoint L N j)‖ +
        ‖P.positionPropagator c0 L k z w (samplePoint L N j - samplePoint L N j')‖ ≤
        2 * C * (R₁ j'.1 * R₂ j'.2) := by
    intro j'
    have e1 := P.norm_positionPropagator_le c0 hc hm hG hL0 w
      (samplePoint L N j' - samplePoint L N j)
    have e2 := P.norm_positionPropagator_le c0 hc hm hG hL0 w
      (samplePoint L N j - samplePoint L N j')
    have hx1 : (samplePoint L N j - samplePoint L N j').1 = -(h * ((j'.1 : ℕ) : ℝ) - a₁) := by
      simp only [samplePoint, Prod.fst_sub, a₁, h]; ring
    have hx2 : (samplePoint L N j - samplePoint L N j').2 = -(h * ((j'.2 : ℕ) : ℝ) - a₂) := by
      simp only [samplePoint, Prod.snd_sub, a₂, h]; ring
    rw [hx1, hx2, imageRow_neg, imageRow_neg] at e2
    rw [hdiff1, hdiff2] at e1
    simp only [R₁, R₂]
    linarith
  have hsum := Finset.sum_le_sum fun j' (_ : j' ∈ Finset.univ) => hterm j'
  have hfac : ∑ i : Fin N × Fin N, R₁ i.1 * R₂ i.2 = (∑ r : Fin N, R₁ r) * ∑ r : Fin N, R₂ r := by
    rw [Fintype.sum_prod_type, Finset.sum_mul_sum]
  rw [← Finset.mul_sum, hfac] at hsum
  have hR₁ := sum_imageRow_le hL0 hN a₁
  have hR₂ := sum_imageRow_le hL0 hN a₂
  have hR₁0 : 0 ≤ ∑ r : Fin N, R₁ r := Finset.sum_nonneg fun _ _ => imageRow_nonneg _ _
  have hR₂0 : 0 ≤ ∑ r : Fin N, R₂ r := Finset.sum_nonneg fun _ _ => imageRow_nonneg _ _
  have hb : (2 * (1 + h)) ≤ 2 * (1 + Real.pi / c0) := by linarith
  have hprod : (h * ∑ r : Fin N, R₁ r) * (h * ∑ r : Fin N, R₂ r) ≤
      (2 * (1 + Real.pi / c0)) ^ 2 := by
    rw [sq]
    exact mul_le_mul (hR₁.trans hb) (hR₂.trans hb) (by positivity) (by positivity)
  calc (L / N) ^ 2 * ∑ j' : Fin N × Fin N,
        (‖P.positionPropagator c0 L k z w (samplePoint L N j' - samplePoint L N j)‖ +
          ‖P.positionPropagator c0 L k z w (samplePoint L N j - samplePoint L N j')‖)
      ≤ h ^ 2 * (2 * C * ((∑ r : Fin N, R₁ r) * ∑ r : Fin N, R₂ r)) :=
        mul_le_mul_of_nonneg_left hsum (by positivity)
    _ = 2 * C * ((h * ∑ r : Fin N, R₁ r) * (h * ∑ r : Fin N, R₂ r)) := by ring
    _ ≤ 2 * C * (2 * (1 + Real.pi / c0)) ^ 2 := mul_le_mul_of_nonneg_left hprod (by positivity)

/-- **The tree-line decay of the first shell** (PROVEN; ingredient (e) at `J = 0`). -/
theorem firstShellGridDecay (hc : 0 < c0) : P.FirstShellGridDecay c0 :=
  P.shellGridDecay_of_contDiff c0 hc (P.contDiff_shellMultiplier_zero c0 hc)

/-- **The first-step cluster bound** (PROVEN, premise `c₀ > 0` only): sub-step (3) of the
construction lemma at `J = 0`, uniformly in the volume. -/
theorem pureLocalCumulantBound_zero (hc : 0 < c0) :
    ∃ ε > 0, ∀ t : ℝ, |t| < ε → ∀ L : ℝ, 1 ≤ L → P.PureLocalCumulantBound c0 t 0 L :=
  P.pureLocalCumulantBound_zero_of_gridDecay c0 hc (P.firstShellGridDecay c0 hc)

end GMT20Parameters

end TiltedIsing.Impl.Reference
