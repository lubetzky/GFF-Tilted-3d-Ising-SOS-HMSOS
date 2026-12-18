-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CriticalFlowNativeFixedSourceSeed
public import TiltedIsing.Impl.RG.CriticalFlowNativeUVSourceAnalytic
import Mathlib.Tactic

/-! # Analytic Taylor seeds on a common finite-support disc -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Lozenge
open scoped ENNReal

/-- Evaluate the positive-order part of an ordered source kernel. -/
@[expose] noncomputable def orderedSourceSeed (U : SourceWord → Raw) {E : Finset CoefficientRgEdge}
    (A : CoefficientRgFiniteSource E) : Raw :=
  fun n a x => ∑' m : ℕ, coefficientRgSourceTaylorSum (m + 1)
    (fun e => U (List.ofFn (Subtype.val ∘ e)) n a x) A

private theorem fixedSourceWordWeight_perm
    {m : ℕ} (κ ρ s : ℝ) (e : Fin m → CoefficientRgEdge) (z : SourceRGFixedMarkWord)
    (σ : Equiv.Perm (Fin m)) :
    sourceRGFixedMarkWordWeight κ ρ s (e ∘ σ) z = sourceRGFixedMarkWordWeight κ ρ s e z := by
  unfold sourceRGFixedMarkWordWeight sourceRGFixedMarkOutgoingWeight
  rw [show (fun k => rgIntegerDisplacement (selectedPatchFourierCoord ((e ∘ σ) k).1)) =
    (fun k => rgIntegerDisplacement (selectedPatchFourierCoord (e k).1)) ∘ σ from rfl,
    σ.surjective.range_comp]

private theorem orderedSourceSeed_series_of_scaledBound
    (U : SourceWord → Raw) (E : Finset CoefficientRgEdge) (z : SourceRGFixedMarkWord)
    {L : ℝ} (hL : 0 < L) {C : ℂ} (hC₀ : C ≠ 0) :
    let W (m : ℕ) (e : Fin m → CoefficientRgEdge) (z : SourceRGFixedMarkWord) :=
      if m = 0 then 0 else U (List.ofFn e) z.1.val (fun j => (z.2 j).1) (fun j => (z.2 j).2)
    (∀ m e, ‖C⁻¹ * W m e z‖ ≤ L ^ m) →
    ∃ p : FormalMultilinearSeries ℂ (CoefficientRgFiniteSource E) ℂ,
      (∀ m, p m = coefficientRgSourceTaylorMultilinear m (fun e => W m (Subtype.val ∘ e) z)) ∧
      HasFPowerSeriesOnBall (fun t => orderedSourceSeed U t z.1.val
        (fun j => (z.2 j).1) (fun j => (z.2 j).2)) p 0
        (ENNReal.ofReal (1 / (2 * L * ((E.card : ℝ) + 1)))) := by
  classical
  intro W hCoeff
  let K (m : ℕ) (e : Fin m → CoefficientRgEdge) := C⁻¹ * W m e z
  let p : FormalMultilinearSeries ℂ (CoefficientRgFiniteSource E) ℂ :=
    fun m => coefficientRgSourceTaylorMultilinear m (fun e => K m (Subtype.val ∘ e))
  have hp := (coefficientRgSource_hasPowerSeries_of_orderedBound E K hL hCoeff).1
  let q : FormalMultilinearSeries ℂ (CoefficientRgFiniteSource E) ℂ :=
    fun m => coefficientRgSourceTaylorMultilinear m (fun e => W m (Subtype.val ∘ e) z)
  have hq : C • p = q := by
    funext m
    ext v
    change C * p m v = q m v
    simp only [p, q, coefficientRgSourceTaylorMultilinear_apply, Finset.mul_sum, K]
    apply Finset.sum_congr rfl
    intro e _
    rw [← mul_assoc, ← mul_assoc, mul_inv_cancel₀ hC₀, one_mul]
  have hpc := HasFPowerSeriesOnBall.const_smul (c := C) hp
  rw [show (fun m => coefficientRgSourceTaylorMultilinear m
    (fun e : Fin m → E => K m (Subtype.val ∘ e))) = p from rfl, hq] at hpc
  refine ⟨q, fun _ => rfl, hpc.congr ?_⟩
  intro t ht
  change C * (∑' m, coefficientRgSourceTaylorSum m (fun e => K m (Subtype.val ∘ e)) t) = _
  rw [← tsum_mul_left]
  have hTerms (m : ℕ) :
      C * coefficientRgSourceTaylorSum m (fun e => K m (Subtype.val ∘ e)) t =
        coefficientRgSourceTaylorSum m (fun e => W m (Subtype.val ∘ e) z) t := by
    simp only [coefficientRgSourceTaylorSum, Finset.mul_sum, K]
    apply Finset.sum_congr rfl
    intro e _
    rw [← mul_assoc, ← mul_assoc, mul_inv_cancel₀ hC₀, one_mul]
  simp_rw [hTerms]
  have hsums := hpc.hasSum ht
  simp only [zero_add, q, coefficientRgSourceTaylorMultilinear_apply_const] at hsums
  have hShift := hsums.summable.sum_add_tsum_nat_add 1
  simp only [Finset.sum_range_one, show coefficientRgSourceTaylorSum 0
    (fun e : Fin 0 → E => W 0 (Subtype.val ∘ e) z) t = 0 by
      simp [coefficientRgSourceTaylorSum, W], zero_add] at hShift
  exact hShift.symm

/-- Geometric fixed-source bounds for the ordered coefficients give
a common disc at every field word of degree at least two. The intrinsic
Taylor coefficients are a normalized permutation average, so the same
bound propagates without a source factorial loss. -/
theorem orderedSourceSeed_series_and_wordMass_of_geometric
    (U : SourceWord → Raw) {κ ρ s A L : ℝ}
    (hκ : 0 ≤ κ) (hρ : 0 < ρ) (hs : 0 < s) (hA : 0 < A) (hL : 0 < L)
    (hMass : ∀ {m : ℕ}, 0 < m → ∀ e : Fin m → CoefficientRgEdge,
      let row := fun z : SourceRGFixedMarkWord => sourceRGFixedMarkWordWeight κ ρ s e z *
        ‖U (List.ofFn e) z.1.val (fun j => (z.2 j).1) (fun j => (z.2 j).2)‖
      Summable row ∧ (∑' z, row z) ≤ A * L ^ m) :
    let r (E : Finset CoefficientRgEdge) := 1 / (2 * L * ((E.card : ℝ) + 1))
    (∀ (E : Finset CoefficientRgEdge) n (_hn : 2 ≤ n) a x, ∃ p,
      HasFPowerSeriesOnBall (𝕜 := ℂ) (fun t : CoefficientRgFiniteSource E =>
        orderedSourceSeed U t n a x) p 0 (ENNReal.ofReal (r E))) ∧
    ∀ {m : ℕ}, 0 < m → ∀ {E : Finset CoefficientRgEdge} (e : Fin m → E),
      let row (z : SourceRGFixedMarkWord) := sourceRGFixedMarkWordWeight κ ρ s (Subtype.val ∘ e) z *
        ‖coefficientRgSourceTaylorReadout (fun t => orderedSourceSeed U t z.1.val
          (fun j => (z.2 j).1) (fun j => (z.2 j).2)) e‖
      Summable row ∧ (∑' z, row z) ≤ A * L ^ m := by
  classical
  intro r
  let W (m : ℕ) (e : Fin m → CoefficientRgEdge) (z : SourceRGFixedMarkWord) :=
    if m = 0 then 0 else U (List.ofFn e) z.1.val (fun j => (z.2 j).1) (fun j => (z.2 j).2)
  let N {m : ℕ} (e : Fin m → CoefficientRgEdge) (z : SourceRGFixedMarkWord) :=
    sourceRGFixedMarkWordWeight κ ρ s e z * ‖W m e z‖
  let fac (z : SourceRGFixedMarkWord) := sourceRGFixedMarkWordWeight 0 ρ s (fun i : Fin 0 => i.elim0) z
  have hFac (z : SourceRGFixedMarkWord) : 0 < fac z := by
    simp only [fac, sourceRGFixedMarkWordWeight, sourceRGFixedMarkOutgoingWeight,
      zero_mul, Real.exp_zero, mul_one]
    positivity
  have hFacLe {m : ℕ} (e : Fin m → CoefficientRgEdge) (z : SourceRGFixedMarkWord) :
      fac z ≤ sourceRGFixedMarkWordWeight κ ρ s e z := by
    simp only [fac, sourceRGFixedMarkWordWeight, sourceRGFixedMarkOutgoingWeight,
      zero_mul, Real.exp_zero, mul_one]
    gcongr
    exact le_mul_of_one_le_right (by positivity)
      (Real.one_le_exp (mul_nonneg hκ (Real.sqrt_nonneg _)))
  have hN {m : ℕ} (hm : 0 < m) (e : Fin m → CoefficientRgEdge) :
      Summable (N e) ∧ ∑' z, N e z ≤ A * L ^ m := by
    simpa only [N, W, hm.ne', ite_false] using hMass hm e
  let c (z : SourceRGFixedMarkWord) := (A / fac z : ℝ)
  have hC (z : SourceRGFixedMarkWord) : 0 < c z := div_pos hA (hFac z)
  have hCoeff (z : SourceRGFixedMarkWord) (m : ℕ) (e : Fin m → CoefficientRgEdge) :
      ‖(c z : ℂ)⁻¹ * W m e z‖ ≤ L ^ m := by
    by_cases hm : m = 0
    · simp [W, hm]
    have hbound := ((hN (Nat.pos_of_ne_zero hm) e).1.le_tsum z (fun j _ => by
      unfold N
      exact mul_nonneg ((hFac _).le.trans (hFacLe e _)) (norm_nonneg _))).trans
      (hN (Nat.pos_of_ne_zero hm) e).2
    have h := (mul_le_mul_of_nonneg_right (hFacLe e z) (norm_nonneg _)).trans hbound
    rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg (hC z).le]
    apply (inv_mul_le_iff₀ (hC z)).mpr
    calc
      _ ≤ A * L ^ m / fac z := (le_div_iff₀ (hFac z)).mpr (by simpa only [mul_comm] using h)
      _ = _ := by unfold c; ring
  have hAt (E : Finset CoefficientRgEdge) (z : SourceRGFixedMarkWord) :=
    orderedSourceSeed_series_of_scaledBound U E z hL
      (Complex.ofReal_ne_zero.mpr (hC z).ne') (hCoeff z)
  refine ⟨fun E n hn a x => ?_, ?_⟩
  · obtain ⟨p, _, hp⟩ := hAt E ⟨⟨n, hn⟩, fun j => (a j, x j)⟩
    exact ⟨p, hp⟩
  · intro m hm E e row
    let e' := Subtype.val ∘ e
    let major (z : SourceRGFixedMarkWord) :=
      ((m.factorial : ℝ)⁻¹) * ∑ σ : Equiv.Perm (Fin m), N (e' ∘ σ) z
    have hSum : Summable (fun z : SourceRGFixedMarkWord => ∑ σ : Equiv.Perm (Fin m), N (e' ∘ σ) z) :=
      summable_sum fun σ _ => (hN hm (e' ∘ σ)).1
    have hMaj : Summable major := hSum.mul_left _
    have hrow (z : SourceRGFixedMarkWord) : row z ≤ major z := by
      obtain ⟨p, hp, hPower⟩ := hAt E z
      let v (i : Fin m) : CoefficientRgFiniteSource E := Pi.single (e i) 1
      have hEval (σ : Equiv.Perm (Fin m)) : p m (v ∘ σ) = W m (e' ∘ σ) z := by
        rw [hp m, coefficientRgSourceTaylorMultilinear_apply, Finset.sum_eq_single (e ∘ σ)]
        · simp only [v, Function.comp_apply, Pi.single_eq_same, Finset.prod_const_one, mul_one]
          rfl
        · intro b _ hb
          obtain ⟨i, hi⟩ := Function.ne_iff.mp hb
          exact mul_eq_zero_of_right _ (Finset.prod_eq_zero (Finset.mem_univ i)
            (Pi.single_eq_of_ne hi 1))
        · simp
      change sourceRGFixedMarkWordWeight κ ρ s e' z *
        ‖(m.factorial : ℂ)⁻¹ * iteratedFDeriv ℂ m _ 0 v‖ ≤ major z
      rw [hPower.iteratedFDeriv_eq_sum_of_completeSpace v]
      have hEval' : (∑ σ : Equiv.Perm (Fin m), p m (fun i => v (σ i))) =
          ∑ σ : Equiv.Perm (Fin m), W m (e' ∘ σ) z :=
        Finset.sum_congr rfl fun σ _ => hEval σ
      rw [hEval']
      simp only [norm_mul, norm_inv, Complex.norm_natCast]
      have hw := (hFac z).le.trans (hFacLe e' z)
      refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity))
        hw).trans_eq ?_
      unfold major N
      simp only [fixedSourceWordWeight_perm, ← Finset.mul_sum]
      ring
    have hRow₀ (z : SourceRGFixedMarkWord) : 0 ≤ row z :=
      mul_nonneg ((hFac z).le.trans (hFacLe e' z)) (norm_nonneg _)
    have hS := hMaj.of_nonneg_of_le hRow₀ hrow
    refine ⟨hS, (hS.tsum_le_tsum hrow hMaj).trans ?_⟩
    unfold major
    rw [tsum_mul_left]
    have hInter : (∑' z : SourceRGFixedMarkWord, ∑ σ : Equiv.Perm (Fin m), N (e' ∘ σ) z) =
        ∑ σ : Equiv.Perm (Fin m), ∑' z : SourceRGFixedMarkWord, N (e' ∘ σ) z :=
      Summable.tsum_finsetSum (s := Finset.univ) (f := fun σ : Equiv.Perm (Fin m) => N (e' ∘ σ))
        (fun σ _ => (hN hm (e' ∘ σ)).1)
    rw [hInter]
    refine (mul_le_mul_of_nonneg_left (Finset.sum_le_sum
      (fun (σ : Equiv.Perm (Fin m)) _ => (hN hm (e' ∘ σ)).2))
      (show 0 ≤ ((m.factorial : ℝ)⁻¹) by positivity)).trans_eq ?_
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
      nsmul_eq_mul, ← mul_assoc, inv_mul_cancel₀ (by positivity), one_mul]

end TiltedIsing.Impl.RG.Packet3
