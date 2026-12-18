-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Dimers.TorusPressureLogConclusion
public import TiltedIsing.Impl.Dimers.TorusPressureParity
public import TiltedIsing.Impl.Dimers.TorusPressureBounds
import Mathlib.Tactic

/-! # Positive torus partition-function pressure

The logarithmic symbol integral at §5.1 [`sec:fat-determinant`] is the limit of the
positive matching pressure. The sole external premise is the honeycomb-parity input; the logarithmic quadrature and four-seam comparison
are imported unchanged.
-/

public section

open Classical Filter
open scoped Topology

namespace TiltedIsing.Impl.Dimers
open RG

/-- A nonvanishing sequence of actual seam determinants attains the pressure. -/
theorem squareTorusSeamDet_exists_nonzero_pressure_limit (w : LiquidHoneycombWeights) :
    ∃ τ : ℕ → Bool × Bool,
      (∀ n, Matrix.det (squareTorusTwistedKasteleynMatrix n w
        (squareTorusSeamSign (τ n).1) (squareTorusSeamSign (τ n).2)) ≠ 0) ∧
      Tendsto (fun n => (((n + 3 : ℕ) : ℝ) ^ 2)⁻¹ *
        Real.log ‖Matrix.det (squareTorusTwistedKasteleynMatrix n w
          (squareTorusSeamSign (τ n).1) (squareTorusSeamSign (τ n).2))‖)
        atTop (𝓝 (freeDimerPressure w)) := by
  choose b₁ hb₁ using fun n => pressureTaggedTwist_is_seam_of_halfOffset n
    (pressureGoodOffset w n) (pressureSeparatedOffset_cases _)
  choose b₂ hb₂ using fun n => pressureTaggedTwist_is_seam_of_halfOffset n 0 (Or.inl rfl)
  refine ⟨fun n => (b₁ n, b₂ n), ?_, ?_⟩
  · intro n
    rw [← hb₁, ← hb₂, squareTorusTwistedDet_eq_taggedProduct]
    obtain ⟨A, B, _, _, hrec⟩ := pressureTaggedGrid_reciprocalSymbolSum_le w
    have hnz := (hrec (n + 3) (by omega) (pressureGoodOffset w n) 0
      (pressureSeparatedOffset_mem _) (by norm_num) (Real.pi / 2) 1
      (by positivity) zero_lt_one
      (fun i _ j _ => (pressureGoodOffset_separated w n i j).1)
      (fun i _ j _ => (pressureGoodOffset_separated w n i j).2)).1
    apply Finset.prod_ne_zero_iff.mpr
    intro i _
    apply Finset.prod_ne_zero_iff.mpr
    intro j _
    exact hnz i i.is_lt j j.is_lt
  · have h := pressureGoodGrid_determinant_tendsto w
    simpa only [hb₁, hb₂] using h

/-- The positive square-torus pressure converges to the frozen logarithmic
symbol integral, conditional exactly on the honeycomb-parity input. -/
theorem squareTorusPressureTerm_tendsto_of_paritySignInput
    (w : LiquidHoneycombWeights) (hInput : HoneycombTorusParitySignInput) :
    Tendsto (fun n => squareTorusPressureTerm n w) atTop
      (𝓝 (freeDimerPressure w)) := by
  obtain ⟨τ, hnz, hlim⟩ := squareTorusSeamDet_exists_nonzero_pressure_limit w
  have hlower (n : ℕ) :
      (((n + 3 : ℕ) : ℝ) ^ 2)⁻¹ *
        Real.log ‖Matrix.det (squareTorusTwistedKasteleynMatrix n w
          (squareTorusSeamSign (τ n).1) (squareTorusSeamSign (τ n).2))‖ ≤
        squareTorusPressureTerm n w := by
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    exact Real.log_le_log (norm_pos_iff.mpr (hnz n))
      (squareTorusTwistedKasteleynMatrix_det_norm_le_partitionFunction n w _ _)
  have hinv : Tendsto (fun n : ℕ => (((n + 3 : ℕ) : ℝ) ^ 2)⁻¹) atTop (𝓝 0) := by
    apply tendsto_inv_atTop_zero.comp
    exact (tendsto_pow_atTop (by norm_num : (2 : ℕ) ≠ 0)).comp
      (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 3))
  have hsmall : Tendsto (fun n : ℕ => (((n + 3 : ℕ) : ℝ) ^ 2)⁻¹ * Real.log 2)
      atTop (𝓝 0) := by simpa using hinv.mul_const (Real.log 2)
  apply tendsto_order.mpr
  constructor
  · intro a ha
    filter_upwards [(tendsto_order.mp hlim).1 a ha] with n hn
    exact hn.trans_le (hlower n)
  · intro a ha
    let ε := (a - freeDimerPressure w) / 2
    have hε : 0 < ε := by dsimp [ε]; linarith
    filter_upwards [squareTorusSeamDet_eventually_le_pressure w ε hε,
      (tendsto_order.mp hsmall).2 ε hε] with n hn hs
    have hmax : (Finset.univ : Finset (Bool × Bool)).sup' Finset.univ_nonempty
        (fun τ => ‖Matrix.det (squareTorusTwistedKasteleynMatrix n w
          (squareTorusSeamSign τ.1) (squareTorusSeamSign τ.2))‖) ≤
        Real.exp ((((n + 3 : ℕ) : ℝ) ^ 2) * (freeDimerPressure w + ε)) := by
      exact Finset.sup'_le _ _ (fun b _ => hn b.1 b.2)
    have hZ := (squareTorusPartitionFunction_le_two_maxSeamDet n w hInput).trans
      (mul_le_mul_of_nonneg_left hmax (by norm_num : (0 : ℝ) ≤ 2))
    have hlog := Real.log_le_log (squareTorusPartitionFunction_pos n w) hZ
    rw [Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) (Real.exp_ne_zero _),
      Real.log_exp] at hlog
    have hm : (((n + 3 : ℕ) : ℝ) ^ 2) ≠ 0 := by positivity
    have hbound : squareTorusPressureTerm n w ≤
        (((n + 3 : ℕ) : ℝ) ^ 2)⁻¹ * Real.log 2 + freeDimerPressure w + ε := by
      have h := mul_le_mul_of_nonneg_left hlog
        (by positivity : 0 ≤ (((n + 3 : ℕ) : ℝ) ^ 2)⁻¹)
      dsimp [squareTorusPressureTerm]
      calc
        _ ≤ _ := h
        _ = _ := by field_simp; ring
    dsimp [ε] at hs hbound
    linarith

end TiltedIsing.Impl.Dimers
