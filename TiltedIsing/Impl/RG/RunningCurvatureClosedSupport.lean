-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RunningCurvatureSymbol
import Mathlib.Tactic

/-! # Running curvature on a closed support region

The reciprocal subtraction only needs denominator bounds on a closed region containing the
cutoff support. This version supports the elliptic adapted shells `χ(A_y q)` of §5.4.1 [`sec:infrared-scales`].
-/

public section
open Filter
open scoped ContDiff Topology
namespace TiltedIsing.Impl.RG

/-- Smoothness of the curvature error when both denominators are controlled on a closed set
containing the cutoff support. -/
theorem runningCurvatureErrorSymbol_contDiff_of_closed_support
    {K : Set (ℝ × ℝ)} (hK : IsClosed K) {cut l e : ℝ × ℝ → ℂ}
    (hc : ContDiff ℝ ∞ cut) (hl : ContDiff ℝ ∞ l) (he : ContDiff ℝ ∞ e) (r : ℝ)
    (hsupp : Function.support cut ⊆ K)
    (hnz : ∀ q ∈ K, l q ≠ 0 ∧ l q + (r : ℂ) * e q ≠ 0) :
    ContDiff ℝ ∞ (runningCurvatureErrorSymbol cut l e r) := by
  rw [contDiff_iff_contDiffAt]
  intro q
  by_cases hq : q ∈ K
  · exact (((hc.contDiffAt.mul he.contDiffAt).mul
      (hl.contDiffAt.inv (hnz q hq).1)).mul
      ((hl.add (contDiff_const.mul he)).contDiffAt.inv (hnz q hq).2))
  · have hz : runningCurvatureErrorSymbol cut l e r =ᶠ[𝓝 q] (fun _ => (0 : ℂ)) := by
      filter_upwards [hK.isOpen_compl.mem_nhds hq] with y hy
      have hcy : cut y = 0 := by
        by_contra h
        exact hy (hsupp (Function.mem_support.mpr h))
      simp [runningCurvatureErrorSymbol, hcy]
    exact contDiffAt_const.congr_of_eventuallyEq hz

/-- Uniform factorial-square jets of the normalized error on any closed support region. -/
theorem runningCurvatureErrorSymbol_uniform_jets_of_closed_support
    (δ A B Kc R : ℝ) (hδ : 0 < δ) (hA : 0 < A) (hB : 0 < B)
    (hKc : 0 < Kc) (hR : 0 < R) {K : Set (ℝ × ℝ)} (hclosed : IsClosed K) :
    ∃ C S : ℝ, 0 < C ∧ 0 < S ∧
    ∀ (cut l e : ℝ × ℝ → ℂ), ContDiff ℝ ∞ cut → ContDiff ℝ ∞ l → ContDiff ℝ ∞ e →
    Function.support cut ⊆ K →
    (∀ q a b, ‖shellMultiPartial cut (a, b) q‖ ≤
      Kc * R ^ (a + b) * (Nat.factorial (a + b) : ℝ) ^ 2) →
    (∀ q ∈ K, δ ≤ ‖l q‖ ∧
      (∀ a b, ‖shellMultiPartial l (a, b) q‖ ≤
        A * R ^ (a + b) * (Nat.factorial (a + b) : ℝ) ^ 2) ∧
      (∀ a b, ‖shellMultiPartial e (a, b) q‖ ≤
        B * R ^ (a + b) * (Nat.factorial (a + b) : ℝ) ^ 2)) →
    ∀ r : ℝ, 0 ≤ r → r ≤ 1 → r * B ≤ δ / 2 →
    ∀ q a b, ‖shellMultiPartial (runningCurvatureErrorSymbol cut l e r) (a, b) q‖ ≤
      C * S ^ (a + b) * (Nat.factorial (a + b) : ℝ) ^ 2 := by
  obtain ⟨I, S, hI, hS, hi⟩ :=
    runningCurvature_inverse_uniform_jets δ A B R hδ hA hB hR
  let T := R + S
  have hT : 0 < T := add_pos hR hS
  refine ⟨((Kc * B) * I) * I, 8 * T, by positivity, by positivity, ?_⟩
  intro cut l e hc hl he hsupp hjc hj r hr₀ hr₁ hr q a b
  by_cases hq : q ∈ K
  · obtain ⟨hlo, hjl, hje⟩ := hj q hq
    have hinv := hi l e hl he r hr₀ hr₁ hr q hlo hjl hje
    let f := fun y => l y + (r : ℂ) * e y
    have hf : ContDiff ℝ ∞ f := hl.add (contDiff_const.mul he)
    have hlnz : l q ≠ 0 := norm_pos_iff.mp (hδ.trans_le hlo)
    have hfnz : f q ≠ 0 := by
      have he₀ := hje 0 0
      simp only [shellMultiPartial, shellPartialXIterate, shellPartialYIterate,
        Nat.zero_add, pow_zero, Nat.factorial_zero, Nat.cast_one, one_pow, mul_one] at he₀
      have hpert : ‖(r : ℂ) * e q‖ ≤ ‖l q‖ / 2 := by
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hr₀]
        exact (mul_le_mul_of_nonneg_left he₀ hr₀).trans (hr.trans (by linarith))
      have hh := runningCurvature_denominator_lower (A := l q) (E := (r : ℂ) * e q)
        (t := 1) (by norm_num) (by norm_num) hpert
      simp only [Complex.ofReal_one, one_mul] at hh
      exact norm_pos_iff.mp ((by positivity : 0 < ‖l q‖ / 2).trans_le hh)
    let U := {y | l y ≠ 0 ∧ f y ≠ 0}
    have hU : IsOpen U := (isOpen_ne_fun hl.continuous continuous_const).inter
      (isOpen_ne_fun hf.continuous continuous_const)
    have hmem : q ∈ U := ⟨hlnz, hfnz⟩
    have hli : ContDiffOn ℝ ∞ (fun y => (l y)⁻¹) U :=
      hl.contDiffOn.inv (fun _ hy => hy.1)
    have hfi : ContDiffOn ℝ ∞ (fun y => (f y)⁻¹) U :=
      hf.contDiffOn.inv (fun _ hy => hy.2)
    have hce : ∀ u v, ‖shellMultiPartial (fun y => cut y * e y) (u, v) q‖ ≤
        (Kc * B) * (2 * T) ^ (u + v) * (Nat.factorial (u + v) : ℝ) ^ 2 := by
      intro u v
      exact shellMultiPartial_mul_gevreyTwo_bound hU hc.contDiffOn he.contDiffOn q hmem
        Kc B T hKc.le hB.le hT.le
        (fun i j => (hjc q i j).trans (by dsimp [T]; gcongr; linarith))
        (fun i j => (hje i j).trans (by dsimp [T]; gcongr; linarith)) u v
    have hcei : ∀ u v, ‖shellMultiPartial
        (fun y => cut y * e y * (l y)⁻¹) (u, v) q‖ ≤
        ((Kc * B) * I) * (4 * T) ^ (u + v) * (Nat.factorial (u + v) : ℝ) ^ 2 := by
      intro u v
      convert shellMultiPartial_mul_gevreyTwo_bound hU
        (hc.mul he).contDiffOn hli q hmem (Kc * B) I (2 * T)
        (by positivity) hI.le (by positivity) hce
        (fun i j => ((hinv i j).1).trans (by dsimp [T]; gcongr; linarith)) u v using 1 <;> ring
    change ‖shellMultiPartial
      (fun y => cut y * e y * (l y)⁻¹ * (f y)⁻¹) (a, b) q‖ ≤ _
    convert shellMultiPartial_mul_gevreyTwo_bound hU
      ((hc.mul he).contDiffOn.mul hli) hfi q hmem ((Kc * B) * I) I (4 * T)
      (by positivity) hI.le (by positivity) hcei
      (fun i j => ((hinv i j).2).trans (by dsimp [T]; gcongr; linarith)) a b using 1 <;> ring
  · have hz : runningCurvatureErrorSymbol cut l e r =ᶠ[𝓝 q] (fun _ => (0 : ℂ)) := by
      filter_upwards [hclosed.isOpen_compl.mem_nhds hq] with y hy
      have hcy : cut y = 0 := by
        by_contra h
        exact hy (hsupp (Function.mem_support.mpr h))
      simp [runningCurvatureErrorSymbol, hcy]
    have hzero : shellMultiPartial (runningCurvatureErrorSymbol cut l e r) (a, b) q = 0 := by
      simp only [shellMultiPartial, ← infraredDirectionalJet_eq_partialX,
        ← infraredDirectionalJet_eq_partialY]
      rw [(infraredDirectionalJet_congr (1, 0) a
        (infraredDirectionalJet_congr (0, 1) b hz)).eq_of_nhds]
      simp [infraredDirectionalJet_const]
    rw [hzero, norm_zero]
    positivity

/-- The curvature error is supported in the same closed set as its cutoff. -/
theorem runningCurvatureErrorSymbol_support_subset_of_closed_support
    {K : Set (ℝ × ℝ)} {cut l e : ℝ × ℝ → ℂ} (r : ℝ)
    (hsupp : Function.support cut ⊆ K) :
    Function.support (runningCurvatureErrorSymbol cut l e r) ⊆ K := by
  intro q hq
  have hcut : cut q ≠ 0 := by
    intro hz
    exact hq (by simp [runningCurvatureErrorSymbol, hz])
  exact hsupp hcut

end TiltedIsing.Impl.RG
