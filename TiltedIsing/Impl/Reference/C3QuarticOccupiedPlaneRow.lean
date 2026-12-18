-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.C3QuarticOccupiedRowPinning
import all TiltedIsing.Impl.Reference.C3WardVacuumIntegratedRows
import TiltedIsing.Impl.RG.RenormalizedTreeVertexEstimate
import Mathlib.Tactic

/-! # Pointwise plane limits of the fast factors of an occupied C.3 row -/

public section

open MeasureTheory Filter
open scoped Topology Matrix.Norms.Elementwise

namespace TiltedIsing.Impl.Reference

open TiltedIsing.Impl.RG TiltedIsing.Impl.Grassmann GMT20Parameters

/-- At each fixed depth the occupied covariance, on fixed incoming
positions, tends to the inverse Fourier transform of the outgoing-cutoff
multiplier in the transported units. The factor `-√Δ` is retained. -/
theorem packet7C3OccupiedProbeMatrix_tendsto_plane
    {m : ℕ} (G : AdaptedInfraredCutoffData) (s : ℝ) (hs : 0 < s)
    (j : ℕ) (z : ℂ) (hz : ‖z‖ ≤ 1/2)
    (χ ψ : Fin m → Bool) (x y : Fin m → ℝ × ℝ) :
    let P := packet7C3Parameters G
    let C : Matrix (Fin m) (Fin m) ℂ := Matrix.of fun i k =>
      if χ i = ψ k then -(P.sqrtDisc : ℂ) *
        shellInverseFourierInterpolation
          (packet7C3WardVacuumMultiplier P 2 j z (if χ i then 1 else -1)) (y k-x i)
      else 0
    Tendsto (fun L : ℝ => packet7C3OccupiedProbeMatrix P s L j z χ ψ x y) atTop (𝓝 C) := by
  intro P C
  have hT : Tendsto (fun L : ℝ => s*L) atTop atTop := by
    apply tendsto_atTop.mpr
    intro a
    filter_upwards [eventually_ge_atTop (a/s)] with L hL
    exact mul_comm L s ▸ (div_le_iff₀ hs).mp hL
  obtain ⟨K,hK,hBound⟩ := packet7C3WardVacuumPosition_sub_plane_le G 2 (by norm_num) j 1
  apply tendsto_pi_nhds.mpr
  intro i
  apply tendsto_pi_nhds.mpr
  intro k
  have hEq : (fun L : ℝ => packet7C3OccupiedProbeMatrix P s L j z χ ψ x y i k) =ᶠ[atTop]
      (fun L => if χ i = ψ k then -(P.sqrtDisc : ℂ) *
        packet7C3WardVacuumPosition P 2 (s*L) j z (if χ i then 1 else -1) (y k-x i) else 0) := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with L hL
    exact packet7C3OccupiedProbeMatrix_apply P s L hs hL j z χ ψ x y i k
  refine Tendsto.congr' hEq.symm ?_
  by_cases he : χ i = ψ k
  · let w : ℤˣ := if χ i then 1 else -1
    let p := y k-x i
    let B := shellInverseFourierInterpolation (packet7C3WardVacuumMultiplier P 2 j z w) p
    have hLine : Tendsto (fun L : ℝ => packet7C3WardVacuumPosition P 2 (s*L) j z w p) atTop (𝓝 B) := by
      rw [tendsto_iff_norm_sub_tendsto_zero]
      have hDen : Tendsto (fun L : ℝ => 1 + s*L/2) atTop atTop := by
        apply tendsto_atTop.mpr
        intro a
        filter_upwards [hT.eventually_ge_atTop (2*(a-1))] with L hL'
        linarith
      have hLim : Tendsto (fun L : ℝ => K / (1+s*L/2)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop hDen
      refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hLim
      filter_upwards [hT.eventually_ge_atTop 2, hT.eventually_ge_atTop (2*‖p‖)] with L hL hP
      have hp : ‖p‖ ≤ s*L/2 := by linarith
      simpa only [B, pow_one] using hBound (s*L) hL z hz w p hp
    simpa only [C, Matrix.of_apply, ite_eq_left he, B, w, p] using hLine.const_mul (-(P.sqrtDisc : ℂ))
  · simpa only [C, Matrix.of_apply, ite_eq_right he] using
      (tendsto_const_nhds : Tendsto (fun _ : ℝ => (0 : ℂ)) atTop (𝓝 0))

/-- On the coherent central chart the torus line shares an arbitrarily
high polynomial spatial bound with the plane line. The same constant
works on the closed kinetic-ratio disc at the given depth. -/
theorem packet7C3WardVacuumPosition_norm_le_on_center
    (G : AdaptedInfraredCutoffData) (c : ℝ) (hc : 0 < c) (j d : ℕ) :
    let P := packet7C3Parameters G
    ∃ K ≥ 0, ∀ (T : ℝ), 2 ≤ T → ∀ (z : ℂ), ‖z‖ ≤ 1/2 →
      ∀ (w : ℤˣ) (x : ℝ × ℝ), ‖x‖ ≤ T/2 →
        ‖packet7C3WardVacuumPosition P c T j z w x‖ ≤ K/(1+‖x‖)^d := by
  intro P
  obtain ⟨E,hE,hError⟩ := packet7C3WardVacuumPosition_sub_plane_le G c hc j d
  obtain ⟨A,a,hA,ha,hPlane⟩ := packet7C3WardVacuumMultiplier_inverse_fourier_decay
  let s := c / (2 * (2 : ℝ)^j)
  have hs : 0 < s := by dsimp only [s]; positivity
  let b := a * Real.sqrt s
  have hb : 0 < b := mul_pos ha (Real.sqrt_pos.2 hs)
  obtain ⟨M,hM,hPower⟩ := renormalizedSpatialWeight_le_stretched b hb d
  let B := A*s/P.sqrtDisc
  have hB : 0 ≤ B := div_nonneg (mul_nonneg hA.le hs.le) P.sqrtDisc_pos.le
  refine ⟨E+B*M, add_nonneg hE (mul_nonneg hB hM.le), ?_⟩
  intro T hT z hz w x hx
  let Q := shellInverseFourierInterpolation (packet7C3WardVacuumMultiplier P c j z w) x
  have hQ : ‖Q‖ * (1+‖x‖)^d ≤ B*M := by
    have hexp : Real.exp (-a * Real.sqrt (s * momentumNorm x)) ≤
        Real.exp (-(b * Real.sqrt ‖x‖)) := by
      apply Real.exp_le_exp.mpr
      calc
        _ = -(a * (Real.sqrt s * Real.sqrt (momentumNorm x))) := by rw [Real.sqrt_mul hs.le, neg_mul]
        _ ≤ -(a * (Real.sqrt s * Real.sqrt ‖x‖)) := neg_le_neg
          (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
            (Real.sqrt_le_sqrt (momentumProductNorm_le x)) (Real.sqrt_nonneg _)) ha.le)
        _ = _ := by simp only [b, mul_assoc]
    have hNorm : ‖Q‖ ≤ B * Real.exp (-(b * Real.sqrt ‖x‖)) :=
      (hPlane G c hc j z hz w x).trans (mul_le_mul_of_nonneg_left hexp hB)
    calc
      _ ≤ (B * Real.exp (-(b * Real.sqrt ‖x‖))) * (M * Real.exp (b * Real.sqrt ‖x‖)) :=
        mul_le_mul hNorm (hPower ‖x‖ (norm_nonneg _)) (by positivity) (by positivity)
      _ = B*M := by
        rw [show (B * Real.exp (-(b * Real.sqrt ‖x‖))) * (M * Real.exp (b * Real.sqrt ‖x‖)) =
          B*M * (Real.exp (-(b * Real.sqrt ‖x‖)) * Real.exp (b * Real.sqrt ‖x‖)) by ring,
          ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
  have hPow : 0 < (1+‖x‖)^d := by positivity
  have hErr : E/(1+T/2)^d ≤ E/(1+‖x‖)^d := by
    have hBase : (1 : ℝ)+‖x‖ ≤ 1+T/2 := add_le_add_right hx 1
    exact div_le_div_of_nonneg_left hE hPow
      (pow_le_pow_left₀ (show 0 ≤ 1+‖x‖ by positivity) hBase d)
  calc
    _ ≤ ‖packet7C3WardVacuumPosition P c T j z w x - Q‖ + ‖Q‖ := norm_le_norm_sub_add _ _
    _ ≤ E/(1+‖x‖)^d + B*M/(1+‖x‖)^d :=
      add_le_add ((hError T hT z hz w x hx).trans hErr) ((le_div_iff₀ hPow).mpr hQ)
    _ = _ := (add_div _ _ _).symm

/-- The tree factors and residual determinant converge together for a
fixed compatible history when its contracted matrix converges. Both
fermionic signs and the varying slow coefficient are retained. -/
theorem packet7C3OccupiedSignedFactors_tendsto
    {X V : Type*} [Fintype V] [LinearOrder V] {m t : ℕ} {l : Filter X}
    (A : GaussianOccurrenceFamily V (m+m+t)) (S : Finset (ForestPair V))
    (hS : S ∈ wickSpanningTrees) (H : ContractionHistory m S.toList.length)
    {C : X → Matrix (Fin m) (Fin m) ℂ} {C₀ : Matrix (Fin m) (Fin m) ℂ}
    {E : X → ℂ} {E₀ : ℂ} (hC : Tendsto C l (𝓝 C₀)) (hE : Tendsto E l (𝓝 E₀)) :
    let F Q := (A.wickSign * (contractionHistorySign H : ℂ)) *
      contractionCovarianceProduct Q H *
      ∫ p in Set.Icc (fun _ : S => (0 : ℝ)) (fun _ => 1),
        (wickResidualMatrix S A.blackVertex A.whiteVertex Q p H).det
    Tendsto (fun x => F (C x) * E x) l (𝓝 (F C₀ * E₀)) := by
  intro F
  have hF : Continuous F :=
    (continuous_const.mul (wardVacuumContractionProduct_continuous H)).mul
      (wardVacuumResidualIntegral_continuous S hS A.blackVertex A.whiteVertex H)
  have h := (hF.tendsto C₀).comp hC
  exact Tendsto.mul h hE

end TiltedIsing.Impl.Reference
