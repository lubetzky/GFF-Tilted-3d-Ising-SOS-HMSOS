-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.ContinuumSourceSelfContraction
import TiltedIsing.Impl.RG.JetKernelOneStepGram
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Tactic

/-! # Whole signed determinants for the absorbed planar shell -/

public section

open Filter Matrix
open scoped InnerProductSpace Topology

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG GMT20Parameters

private theorem inner_chirality_single {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (w v : ℤˣ) (a b : H) :
    ⟪(PiLp.single 2 w a : PiLp 2 (fun _ : ℤˣ => H)), PiLp.single 2 v b⟫_ℂ =
      if w = v then ⟪a, b⟫_ℂ else 0 := by
  classical
  simp only [PiLp.inner_apply, PiLp.single_apply]
  by_cases h : w = v
  · subst v
    rw [ite_eq_left (rfl : w = w), Finset.sum_eq_single w]
    · simp only [ite_true]
    · intro t _ ht
      simp only [ite_eq_right ht, inner_zero_left]
    · intro hw
      exact (hw (Finset.mem_univ w)).elim
  · rw [ite_eq_right h]
    apply Finset.sum_eq_zero
    intro t _
    by_cases ht : t = w
    · subst t
      simp only [ite_eq_right h, inner_zero_right]
    · simp only [ite_eq_right ht, inner_zero_left]

/-- An absorbed planar shell entry. The two chirality sectors are orthogonal,
and the positions refer to the same lifted shell on both sides. -/
@[expose] noncomputable def absorbedPlanarShellEntry (P : GMT20Parameters)
    (c : ℝ) (j : ℕ) (z : ℂ) (u v : ℤˣ × (ℝ × ℝ)) : ℂ :=
  if u.1 = v.1 then
    shellInverseFourierInterpolation (P.shellMultiplier c j z u.1) (u.2 - v.2)
  else 0

/-- In finite volume, the actual signed Wick matrix can use the same
pair of Gram vectors throughout the forest interpolation. The chirality
sectors are orthogonal in the finite shell itself. -/
theorem norm_det_absorbedTorusShell_interpolated_le {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] (P : GMT20Parameters) {c L : ℝ}
    (hc : 0 < c) (hL : 0 < L) {z : ℂ} (hz : ‖z‖ ≤ 1 / 2) (j : ℕ) {n : ℕ}
    (u v : Fin n → ℤˣ × (ℝ × ℝ)) (α β : Fin n → E)
    (hα : ∀ i, ‖α i‖ = 1) (hβ : ∀ k, ‖β k‖ = 1) :
    let C := Matrix.of fun i k => ⟪α i, β k⟫_ℂ * (if (u i).1 = (v k).1 then
      P.positionPropagator c L j z (u i).1 ((u i).2 - (v k).2) else 0)
    ‖C.det‖ ≤ ((192 * c / (Real.pi ^ 2 * P.sqrtDisc)) / 2 ^ j) ^ n := by
  classical
  intro C
  let b : ℝ := (192 * c / (Real.pi ^ 2 * P.sqrtDisc)) / 2 ^ j
  choose A B hAB hA hB using fun w => P.positionPropagator_gram_scale c hc hL j hz w
  let H := MeasureTheory.Lp ℂ 2 (infraredDiscreteMomentumMeasure (irModes c L) (adaptedMode L) (L ^ 2)⁻¹)
  let U (x : ℤˣ × (ℝ × ℝ)) : PiLp 2 (fun _ : ℤˣ => H) :=
    PiLp.single (p := 2) x.1 (A x.1 x.2)
  let V (x : ℤˣ × (ℝ × ℝ)) : PiLp 2 (fun _ : ℤˣ => H) :=
    PiLp.single (p := 2) x.1 (B x.1 x.2)
  have hC : C = Matrix.of fun i k => ⟪α i, β k⟫_ℂ * ⟪U (u i), V (v k)⟫_ℂ := by
    ext i k
    dsimp only [C, Matrix.of_apply, U, V]
    rw [inner_chirality_single]
    congr 1
    by_cases h : (u i).1 = (v k).1
    · simpa only [← h, ite_true] using hAB (u i).1 (u i).2 (v k).2
    · simp only [ite_eq_right h]
  have hU (x) : ‖U x‖ ≤ √b := by
    simpa only [U, PiLp.norm_single] using Real.le_sqrt_of_sq_le (hA x.1 x.2)
  have hV (x) : ‖V x‖ ≤ √b := by
    simpa only [V, PiLp.norm_single] using Real.le_sqrt_of_sq_le (hB x.1 x.2)
  have hb : 0 ≤ b := by dsimp [b]; positivity [P.sqrtDisc_pos]
  change ‖C.det‖ ≤ b ^ n
  rw [hC]
  simpa only [pow_zero, inv_one, one_mul, Real.sq_sqrt hb] using
    jetKernelOneStep_interpolated_det_bound 1 (√b) (fun _ => 0) (fun _ => 0) U V
      zero_lt_one (Real.sqrt_nonneg b) (by simpa only [pow_zero, mul_one] using hU)
      (by simpa only [pow_zero, mul_one] using hV) u v α β hα hβ

/-- The Gram bound of the absorbed planar shell survives multiplication by
unit Gram interpolation factors. The torus vectors occupy orthogonal
chirality components before the fixed-depth plane limit. -/
theorem norm_det_absorbedPlanarShell_interpolated_le {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] (P : GMT20Parameters) {c : ℝ} (hc : 0 < c)
    {z : ℂ} (hz : ‖z‖ ≤ 1 / 2) (j : ℕ) {n : ℕ}
    (u v : Fin n → ℤˣ × (ℝ × ℝ)) (α β : Fin n → E)
    (hα : ∀ i, ‖α i‖ = 1) (hβ : ∀ k, ‖β k‖ = 1) :
    ‖(Matrix.of fun i k => ⟪α i, β k⟫_ℂ * absorbedPlanarShellEntry P c j z (u i) (v k)).det‖ ≤
      ((192 * c / (Real.pi ^ 2 * P.sqrtDisc)) / 2 ^ j) ^ n := by
  classical
  let b : ℝ := (192 * c / (Real.pi ^ 2 * P.sqrtDisc)) / 2 ^ j
  let C (L : ℝ) : Matrix (Fin n) (Fin n) ℂ := Matrix.of fun i k =>
    ⟪α i, β k⟫_ℂ * (if (u i).1 = (v k).1 then
      P.positionPropagator c L j z (u i).1 ((u i).2 - (v k).2) else 0)
  let M : Matrix (Fin n) (Fin n) ℂ := Matrix.of fun i k =>
    ⟪α i, β k⟫_ℂ * absorbedPlanarShellEntry P c j z (u i) (v k)
  have hentry (i k : Fin n) : Tendsto (fun L => C L i k) atTop (𝓝 (M i k)) := by
    by_cases h : (u i).1 = (v k).1
    · simpa only [C, M, Matrix.of_apply, absorbedPlanarShellEntry, ite_eq_left h] using
        (tendsto_positionPropagator_absorbedPlanarShell P hc (by linarith) j (u i).1
          ((u i).2 - (v k).2)).const_mul ⟪α i, β k⟫_ℂ
    · simpa only [C, M, Matrix.of_apply, absorbedPlanarShellEntry, ite_eq_right h, mul_zero] using
        (tendsto_const_nhds (x := (0 : ℂ)) : Tendsto (fun _ : ℝ => (0 : ℂ)) atTop (𝓝 0))
  have hlim : Tendsto C atTop (𝓝 M) :=
    tendsto_pi_nhds.mpr fun i => tendsto_pi_nhds.mpr (hentry i)
  have hdet : Continuous (fun X : Matrix (Fin n) (Fin n) ℂ => X.det) := continuous_id.matrix_det
  apply le_of_tendsto ((hdet.tendsto M).comp hlim).norm
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with L hL
  exact norm_det_absorbedTorusShell_interpolated_le P hc hL hz j u v α β hα hβ

/-- The unmodified absorbed shell determinant, including coincident positions. -/
theorem norm_det_absorbedPlanarShell_le (P : GMT20Parameters) {c : ℝ} (hc : 0 < c)
    {z : ℂ} (hz : ‖z‖ ≤ 1 / 2) (j : ℕ) {n : ℕ}
    (u v : Fin n → ℤˣ × (ℝ × ℝ)) :
    ‖(Matrix.of fun i k => absorbedPlanarShellEntry P c j z (u i) (v k)).det‖ ≤
      ((192 * c / (Real.pi ^ 2 * P.sqrtDisc)) / 2 ^ j) ^ n := by
  simpa using norm_det_absorbedPlanarShell_interpolated_le P hc hz j u v
    (fun _ => (1 : ℂ)) (fun _ => (1 : ℂ)) (fun _ => norm_one) (fun _ => norm_one)

end TiltedIsing.Impl.Reference.Packet7R1
