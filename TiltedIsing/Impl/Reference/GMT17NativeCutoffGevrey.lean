-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17NativeCutoffScalar
public import TiltedIsing.Impl.RG.DefsAnalytic
import TiltedIsing.Impl.Reference.GMT17PureLocalRadialGevrey
import TiltedIsing.Impl.RG.InfraredCovarianceFourier
import Mathlib.Algebra.Order.ToIntervalMod
import Mathlib.Tactic

/-! # Appendix C regularity in momentum coordinates

The undilated shells in the Fourier integral consist of the top shell and
one common radial shell. Both satisfy a global factorial-square bound.
A derivative of order n on the original shell costs a factor (2^{jn}). -/

@[expose] public section

namespace TiltedIsing.Impl.Reference.GMT17Native

open GMT17NativeShell TiltedIsing.Impl.RG Set Filter Metric
open scoped ContDiff Topology BigOperators

private theorem norm_iteratedFDeriv_linear_comp_le {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : E → ℝ} (hf : ContDiff ℝ ∞ f) (L : F →L[ℝ] E) (n : ℕ) (p : F) :
    ‖iteratedFDeriv ℝ n (f ∘ L) p‖ ≤
      ‖iteratedFDeriv ℝ n f (L p)‖ * ‖L‖ ^ n := by
  rw [L.iteratedFDeriv_comp_right (hf.of_le (by simp :
    (n : ℕ∞ω) ≤ (∞ : ℕ∞ω))) p le_rfl]
  simpa using ContinuousMultilinearMap.norm_compContinuousLinearMap_le
    (iteratedFDeriv ℝ n f (L p)) (fun _ => L)

private theorem topFactor_comp_gevrey (L : (ℝ × ℝ) →L[ℝ] ℝ) (hL : ‖L‖ ≤ 1) :
    IsGevreyTwo (topFactor ∘ L) := by
  obtain ⟨A, B, hA, hB, h⟩ := topFactor_gevrey
  refine ⟨topFactor_smooth.comp L.contDiff, A, B, hA, hB, fun n p => ?_⟩
  apply (norm_iteratedFDeriv_linear_comp_le topFactor_smooth L n p).trans
  rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv]
  exact (mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hL)).trans (h n _)

private theorem realProduct_gevrey {f g : ℝ × ℝ → ℝ}
    (hf : IsGevreyTwo f) (hg : IsGevreyTwo g) :
    IsGevreyTwo (fun p => f p * g p) := by
  obtain ⟨hf, A, B, hA, hB, hfj⟩ := hf
  obtain ⟨hg, C, D, hC, hD, hgj⟩ := hg
  let R := max B D
  have hR : 0 < R := hB.trans_le (le_max_left _ _)
  refine ⟨hf.mul hg, A * C, 2 * R, by positivity, by positivity, fun n p => ?_⟩
  apply (norm_iteratedFDeriv_mul_le hf hg p (n := n) (by simp)).trans
  have hterm (i : ℕ) (hi : i ∈ Finset.range (n + 1)) :
      (n.choose i : ℝ) * ‖iteratedFDeriv ℝ i f p‖ * ‖iteratedFDeriv ℝ (n - i) g p‖ ≤
        A * C * R ^ n * (n.factorial : ℝ) ^ 2 := by
    have hin : i ≤ n := by simpa using Finset.mem_range.mp hi
    have hfac := infraredJet_factorialTerm_le n 0 i 0 hin (le_refl 0)
    simp only [Nat.add_zero, Nat.choose_zero_right, Nat.cast_one, mul_one] at hfac
    calc
      _ ≤ (n.choose i : ℝ) * (A * R ^ i * (i.factorial : ℝ) ^ 2) *
          (C * R ^ (n - i) * ((n - i).factorial : ℝ) ^ 2) := by
        gcongr
        · exact (hfj i p).trans (by gcongr; exact le_max_left _ _)
        · exact (hgj (n - i) p).trans (by gcongr; exact le_max_right _ _)
      _ = A * C * R ^ n * ((n.choose i : ℝ) * (i.factorial : ℝ) ^ 2 *
            ((n - i).factorial : ℝ) ^ 2) := by
        have hp : R ^ n = R ^ i * R ^ (n - i) := by
          rw [← pow_add, Nat.add_sub_of_le hin]
        rw [hp]
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hfac (by positivity)
  apply (Finset.sum_le_sum hterm).trans
  have hcount : (n + 1 : ℝ) ≤ 2 ^ n := by
    clear hterm
    induction n with
    | zero => norm_num
    | succ n ih =>
      rw [Nat.cast_succ, pow_succ]
      linarith [Nat.cast_nonneg (α := ℝ) n]
  simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
  calc
    _ ≤ (2 : ℝ) ^ n * (A * C * R ^ n * (n.factorial : ℝ) ^ 2) :=
      mul_le_mul_of_nonneg_right hcount (by positivity)
    _ = _ := by rw [mul_pow]; ring

/-- Gevrey-2 bound for the lift of the product (C.2) top. -/
theorem topLift_gevrey : IsGevreyTwo topLift :=
  realProduct_gevrey
    (topFactor_comp_gevrey (ContinuousLinearMap.fst ℝ ℝ ℝ) (ContinuousLinearMap.norm_fst_le ..))
    (topFactor_comp_gevrey (ContinuousLinearMap.snd ℝ ℝ ℝ) (ContinuousLinearMap.norm_snd_le ..))

/-- Gevrey-2 bound for the lift of (C.3) in the common radius-one chart. -/
theorem unitProfile_gevrey : IsGevreyTwo unitProfile := by
  let P : GMT20Parameters :=
    ⟨1, 0, 0, 1, by norm_num, 1, one_pos, chartProfile⟩
  have h : (fun q => P.chi (GMT20Parameters.planeNorm q)) = unitProfile := by
    funext q
    exact chartProfile_eq_theta (momentumNorm_nonneg q)
  rw [← h]
  exact P.radialProfile_gevrey

private theorem radialCutoff_gevrey (j : ℕ) : IsGevreyTwo (GMT17NativeShell.cutoff j) := by
  let a := (2 : ℝ) ^ j / (Real.pi / 3)
  have ha : 0 < a := by positivity
  convert isGevreyTwo_translate_scale _ unitProfile_gevrey (0 : ℝ × ℝ) a ha using 1
  funext p
  simp [unitProfile, GMT17NativeShell.cutoff, Prod.smul_def, smul_eq_mul,
    momentumNorm_scale p a ha, a]
  congr 1
  field_simp [Real.pi_ne_zero]

theorem cutoffLift_gevrey (j : ℕ) : IsGevreyTwo (cutoffLift j) := by
  cases j with
  | zero => exact topLift_gevrey
  | succ j => exact radialCutoff_gevrey (j + 1)

/-- The shell multiplier in the Fourier integration variable (q=2^j p).
For every inner scale it is independent of j. -/
noncomputable def rescaledShell : ℕ → (ℝ × ℝ) → ℝ
  | 0 => shellLift 0
  | _ + 1 => GMT17NativeShell.shell 0

theorem shellLift_eq_rescaledShell (j : ℕ) (p : ℝ × ℝ) :
    shellLift j p = rescaledShell j (((2 : ℝ) ^ j) • p) := by
  cases j with
  | zero => simp [rescaledShell]
  | succ j =>
    have h : 0 < (2 : ℝ) ^ (j + 1) := by positivity
    simp only [shellLift, cutoffLift, rescaledShell, GMT17NativeShell.shell,
      GMT17NativeShell.cutoff, Prod.smul_def, smul_eq_mul, momentumNorm_scale p _ h,
      pow_zero, one_mul, pow_one]
    rw [pow_succ (2 : ℝ) (j + 1)]
    ring_nf

/-- The shell as a function of the rescaled momentum used in Appendix C. -/
theorem shellLift_rescale (j : ℕ) (q : ℝ × ℝ) :
    shellLift j (radius j • q) = rescaledShell j q := by
  rw [shellLift_eq_rescaledShell, smul_smul, radius,
    mul_inv_cancel₀ (by positivity : (2 : ℝ) ^ j ≠ 0), one_smul]

private theorem radialCutoff_zero_of_large_norm (j : ℕ) {p : ℝ × ℝ}
    (hp : 2 * Real.pi / 3 ≤ ‖p‖) : GMT17NativeShell.cutoff j p = 0 := by
  have hnorm : ‖p‖ ≤ momentumNorm p := by
    rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs, max_le_iff]
    exact coord_le_momentumNorm p
  have hscale := mul_le_mul_of_nonneg_right (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2) (n := j))
    (momentumNorm_nonneg p)
  apply theta_zero width_pos width_le_half_pi
  unfold width
  linarith

/-- All rescaled shells have support in a fixed compact box, as required
to obtain integrated derivative bounds for the Fourier estimates. -/
theorem rescaledShell_support (j : ℕ) :
    Function.support (rescaledShell j) ⊆ closedBall (0 : ℝ × ℝ) (2 * Real.pi / 3) := by
  intro p hp
  by_contra hn
  have hp' : 2 * Real.pi / 3 < ‖p‖ := by simpa [mem_closedBall, dist_zero_right] using hn
  apply hp
  cases j with
  | zero =>
    have htop : topLift p = 0 := by
      rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs, lt_max_iff] at hp'
      rcases hp' with h | h
      · simp [topLift, topFactor_zero h.le]
      · simp [topLift, topFactor_zero h.le]
    simp [rescaledShell, shellLift, cutoffLift, htop, radialCutoff_zero_of_large_norm 1 hp'.le]
  | succ j =>
    simp [rescaledShell, GMT17NativeShell.shell, radialCutoff_zero_of_large_norm _ hp'.le]

theorem rescaledShell_hasCompactSupport (j : ℕ) : HasCompactSupport (rescaledShell j) :=
  HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall _ _) (rescaledShell_support j)

/-- One Gevrey bound for every shell in the Fourier integration variable. -/
theorem rescaledShell_gevrey :
    (∀ j, ContDiff ℝ ∞ (rescaledShell j)) ∧
    ∃ A B : ℝ, 0 < A ∧ 0 < B ∧ ∀ j n p,
      ‖iteratedFDeriv ℝ n (rescaledShell j) p‖ ≤
        A * B ^ n * (n.factorial : ℝ) ^ 2 := by
  obtain ⟨hs₀, A₀, B₀, hA₀, hB₀, hb₀⟩ :=
    isGevreyTwo_sub (cutoffLift_gevrey 0) (cutoffLift_gevrey 1)
  obtain ⟨hs₁, A₁, B₁, hA₁, hB₁, hb₁⟩ :=
    isGevreyTwo_sub (radialCutoff_gevrey 0) (radialCutoff_gevrey 1)
  refine ⟨fun j => ?_, max A₀ A₁, max B₀ B₁,
    hA₀.trans_le (le_max_left _ _), hB₀.trans_le (le_max_left _ _), ?_⟩
  · cases j
    · exact hs₀
    · exact hs₁
  intro j n p
  cases j with
  | zero => exact (hb₀ n p).trans (by gcongr <;> exact le_max_left _ _)
  | succ j => exact (hb₁ n p).trans (by gcongr <;> exact le_max_right _ _)

/-- The scale factor in the original momentum derivative estimates. -/
theorem shellLift_gevrey :
    (∀ j, ContDiff ℝ ∞ (shellLift j)) ∧
    ∃ A B : ℝ, 0 < A ∧ 0 < B ∧ ∀ j n p,
      ‖iteratedFDeriv ℝ n (shellLift j) p‖ ≤
        A * (B * (2 : ℝ) ^ j) ^ n * (n.factorial : ℝ) ^ 2 := by
  obtain ⟨hs, A, B, hA, hB, hb⟩ := rescaledShell_gevrey
  refine ⟨fun j => (cutoffLift_gevrey j).1.sub (cutoffLift_gevrey (j + 1)).1,
    A, B, hA, hB, fun j n p => ?_⟩
  let L : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) := (2 : ℝ) ^ j • ContinuousLinearMap.id ℝ _
  have he : shellLift j = rescaledShell j ∘ L := funext (shellLift_eq_rescaledShell j)
  have hL : ‖L‖ = (2 : ℝ) ^ j := by
    dsimp [L]
    rw [norm_smul, ContinuousLinearMap.norm_id, mul_one, Real.norm_eq_abs, abs_of_pos (by positivity)]
  rw [he]
  calc
    _ ≤ ‖iteratedFDeriv ℝ n (rescaledShell j) (L p)‖ * ‖L‖ ^ n :=
      norm_iteratedFDeriv_linear_comp_le (hs j) L n p
    _ ≤ (A * B ^ n * (n.factorial : ℝ) ^ 2) * ‖L‖ ^ n :=
      mul_le_mul_of_nonneg_right (hb j n _) (by positivity)
    _ = _ := by rw [hL, mul_pow]; ring

private theorem centered_shift (p : ℝ × ℝ) :
    ∃ m : ℤ × ℤ, |(p + momentumShift m).1| < 7 * Real.pi / 6 ∧
        |(p + momentumShift m).2| < 7 * Real.pi / 6 := by
  have hp : 0 < 2 * Real.pi := by positivity
  have h (x : ℝ) : ∃ n : ℤ, |x + 2 * Real.pi * (n : ℝ)| < 7 * Real.pi / 6 := by
    obtain ⟨n, ⟨hl, hu⟩, _⟩ := existsUnique_add_zsmul_mem_Ico hp x (-Real.pi)
    rw [zsmul_eq_mul, mul_comm (n : ℝ)] at hl hu
    exact ⟨n, abs_lt.mpr ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩⟩
  obtain ⟨n, hn⟩ := h p.1
  obtain ⟨m, hm⟩ := h p.2
  exact ⟨(n, m), hn, hm⟩

private theorem cutoff_eventuallyEq_cutoffLift (j : ℕ) (p : ℝ × ℝ) :
    ∃ m : ℤ × ℤ, cutoff j =ᶠ[𝓝 p] (fun y => cutoffLift j (momentumShift m + y)) := by
  obtain ⟨m, hm₁, hm₂⟩ := centered_shift p
  refine ⟨m, ?_⟩
  have h₁ : ∀ᶠ y in 𝓝 p, |(y + momentumShift m).1| < 7 * Real.pi / 6 :=
    (isOpen_lt (by fun_prop) continuous_const).mem_nhds hm₁
  have h₂ : ∀ᶠ y in 𝓝 p, |(y + momentumShift m).2| < 7 * Real.pi / 6 :=
    (isOpen_lt (by fun_prop) continuous_const).mem_nhds hm₂
  filter_upwards [h₁, h₂] with y hy₁ hy₂
  rw [add_comm, ← cutoff_eq_cutoffLift j hy₁ hy₂, cutoff_periodic]

/-- Periodization preserves the constants in the Gevrey bound for each cutoff. -/
theorem cutoff_gevrey (j : ℕ) : IsGevreyTwo (cutoff j) := by
  obtain ⟨hs, A, B, hA, hB, hb⟩ := cutoffLift_gevrey j
  refine ⟨contDiff_iff_contDiffAt.mpr (fun p => ?_), A, B, hA, hB, fun n p => ?_⟩
  · obtain ⟨m, hm⟩ := cutoff_eventuallyEq_cutoffLift j p
    exact (hs.comp (contDiff_const.add contDiff_id)).contDiffAt.congr_of_eventuallyEq hm
  · obtain ⟨m, hm⟩ := cutoff_eventuallyEq_cutoffLift j p
    rw [(hm.iteratedFDeriv (𝕜 := ℝ) n).eq_of_nhds, iteratedFDeriv_comp_add_left]
    exact hb n _

/-- Coordinate mixed derivative of orders a and b, evaluated on the first
and second standard coordinate vectors. -/
noncomputable def mixedPartial (f : ℝ × ℝ → ℝ) (a b : ℕ) (p : ℝ × ℝ) : ℝ :=
  iteratedFDeriv ℝ (a + b) f p
    (Fin.append (fun _ : Fin a => (1, 0)) (fun _ : Fin b => (0, 1)))

private theorem mixedPartial_le_norm (f : ℝ × ℝ → ℝ) (a b : ℕ) (p : ℝ × ℝ) :
    |mixedPartial f a b p| ≤ ‖iteratedFDeriv ℝ (a + b) f p‖ := by
  rw [← Real.norm_eq_abs, mixedPartial]
  refine (ContinuousMultilinearMap.le_opNorm_mul_prod_of_le _ (b := fun _ => 1) ?_).trans_eq
    (by simp)
  intro i
  refine Fin.addCases ?_ ?_ i
  · intro k
    simp [Prod.norm_def]
  · intro k
    simp [Prod.norm_def]

private theorem mixed_factorial_le (a b : ℕ) :
    ((a + b).factorial : ℝ) ≤ (2 : ℝ) ^ (a + b) * ((a.factorial : ℝ) * b.factorial) := by
  have h : ((a + b).choose b : ℝ) ≤ (2 : ℝ) ^ (a + b) := by
    exact_mod_cast Nat.choose_le_two_pow (a + b) b
  have he : ((a + b).choose b : ℝ) * (a.factorial * b.factorial : ℝ) =
      ((a + b).factorial : ℝ) := by
    rw [← mul_assoc]
    exact_mod_cast Nat.add_choose_mul_factorial_mul_factorial a b
  rw [← he]
  exact mul_le_mul_of_nonneg_right h (by positivity)

private theorem mixed_bound {f : ℝ × ℝ → ℝ} {A B : ℝ} (hA : 0 < A) (hB : 0 < B)
    (hf : ∀ n p, ‖iteratedFDeriv ℝ n f p‖ ≤ A * B ^ n * (n.factorial : ℝ) ^ 2)
    (a b : ℕ) (p : ℝ × ℝ) :
    |mixedPartial f a b p| ≤
      A * (4 * B) ^ (a + b) * ((a.factorial : ℝ) * b.factorial) ^ 2 := by
  refine (mixedPartial_le_norm ..).trans ((hf _ _).trans ?_)
  calc
    _ ≤ A * B ^ (a + b) *
        ((2 : ℝ) ^ (a + b) * ((a.factorial : ℝ) * b.factorial)) ^ 2 := by
      gcongr
      exact mixed_factorial_le a b
    _ = _ := by
      rw [mul_pow 4 B, mul_pow _ _ 2, ← pow_mul, Nat.mul_comm (a + b), pow_mul]
      norm_num
      ring

/-- (C.1) with s = 2 for the periodic cutoffs, globally in momentum. -/
theorem cutoff_mixed_gevrey (j : ℕ) :
    ∃ A μ : ℝ, 0 < A ∧ 0 < μ ∧ ∀ a b p,
      |mixedPartial (cutoff j) a b p| ≤
        A * μ ^ (a + b) * ((a.factorial : ℝ) * b.factorial) ^ 2 := by
  obtain ⟨_, A, B, hA, hB, hb⟩ := cutoff_gevrey j
  exact ⟨A, 4 * B, hA, by positivity, mixed_bound hA hB hb⟩

/-- Both the original and rescaled lifted shells satisfy (C.1) with the
same constants once the chain-rule factor is extracted. -/
theorem shell_mixed_gevrey :
    ∃ A μ : ℝ, 0 < A ∧ 0 < μ ∧ ∀ j a b p,
      |mixedPartial (rescaledShell j) a b p| ≤
        A * μ ^ (a + b) * ((a.factorial : ℝ) * b.factorial) ^ 2 ∧
      |mixedPartial (shellLift j) a b p| ≤
        A * (μ * (2 : ℝ) ^ j) ^ (a + b) * ((a.factorial : ℝ) * b.factorial) ^ 2 := by
  obtain ⟨_, A₁, B₁, hA₁, hB₁, hb₁⟩ := rescaledShell_gevrey
  obtain ⟨_, A₂, B₂, hA₂, hB₂, hb₂⟩ := shellLift_gevrey
  let A := max A₁ A₂
  let B := max B₁ B₂
  have hA : 0 < A := hA₁.trans_le (le_max_left _ _)
  have hB : 0 < B := hB₁.trans_le (le_max_left _ _)
  refine ⟨A, 4 * B, hA, by positivity, fun j a b p => ⟨?_, ?_⟩⟩
  · apply mixed_bound hA hB (fun n x => (hb₁ j n x).trans ?_) a b p
    gcongr <;> exact le_max_left _ _
  · rw [mul_assoc (4 : ℝ) B ((2 : ℝ) ^ j)]
    apply mixed_bound hA (mul_pos hB (by positivity))
      (fun n x => (hb₂ j n x).trans ?_) a b p
    gcongr <;> exact le_max_right _ _

end TiltedIsing.Impl.Reference.GMT17Native
