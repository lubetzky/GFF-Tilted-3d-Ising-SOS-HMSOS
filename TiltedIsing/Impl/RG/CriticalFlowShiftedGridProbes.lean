-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CriticalFlowFiniteVolumeScalarReadout
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Tactic

/-! # Adjacent probes on the shifted square reciprocal grid

§5.4.1 [`sec:infrared-scales`]; the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]. The translate of the reciprocal
grid by the Fermi point and boundary twist can miss both axes.
Two adjacent grid points give an exact coordinate displacement.
-/

public section
open Filter
open scoped Topology
namespace TiltedIsing.Impl.RG

/-- The relative momentum in one coordinate on the shifted reciprocal grid. -/
@[expose] noncomputable def criticalShiftedGridProbe
    (x h : ℝ) : ℝ := x + h * (⌊-x / h⌋ : ℤ)

/-- The two relative sample vectors stay within one mesh spacing of
the Fermi point, with exact displacement along the first basis vector. -/
theorem criticalShiftedGridProbe_pair
    (x : ℝ × ℝ) {h : ℝ} (hh : 0 < h) :
    let r := (criticalShiftedGridProbe x.1 h, criticalShiftedGridProbe x.2 h)
    let q := (criticalShiftedGridProbe x.1 h + h, criticalShiftedGridProbe x.2 h)
    (∃ (m₁ m₂ : ℤ), r = (x.1 + h * m₁, x.2 + h * m₂) ∧
      q = (x.1 + h * (m₁ + 1 : ℤ), x.2 + h * m₂)) ∧
    ‖r‖ ≤ h ∧ ‖q‖ ≤ h ∧ q - r = h • jetMomentumBasis 0 := by
  intro r q
  have hlim (y : ℝ) : -h ≤ criticalShiftedGridProbe y h ∧ criticalShiftedGridProbe y h ≤ 0 := by
    have h₁ := (le_div_iff₀ hh).mp (Int.floor_le (-y / h))
    have h₂ := (div_lt_iff₀ hh).mp (Int.lt_floor_add_one (-y / h))
    unfold criticalShiftedGridProbe
    constructor <;> linarith [mul_comm h (⌊-y / h⌋ : ℝ)]
  refine ⟨⟨⌊-x.1 / h⌋, ⌊-x.2 / h⌋, rfl, ?_⟩, ?_, ?_, ?_⟩
  · apply Prod.ext
    · change criticalShiftedGridProbe x.1 h + h = x.1 + h * (↑(⌊-x.1 / h⌋ + 1) : ℝ)
      rw [Int.cast_add, Int.cast_one]
      unfold criticalShiftedGridProbe
      ring
    · rfl
  · rw [Prod.norm_def, max_le_iff]
    exact ⟨abs_le.mpr ⟨(hlim x.1).1, (hlim x.1).2.trans hh.le⟩,
      abs_le.mpr ⟨(hlim x.2).1, (hlim x.2).2.trans hh.le⟩⟩
  · rw [Prod.norm_def, max_le_iff]
    exact ⟨abs_le.mpr ⟨by dsimp [q]; linarith [(hlim x.1).1],
        by dsimp [q]; linarith [(hlim x.1).2]⟩,
      abs_le.mpr ⟨(hlim x.2).1, (hlim x.2).2.trans hh.le⟩⟩
  · apply Prod.ext <;> simp [q, r, jetMomentumBasis]

/-- Adjacent probes on grids of size N+1 approach the Fermi point and
have spacing exactly 2π/(N+1). The translates may vary with N. -/
theorem criticalShiftedGridProbes_tendsto
    (x : ℕ → ℝ × ℝ) :
    let h := fun N : ℕ => 2 * Real.pi / ((N : ℝ) + 1)
    let r := fun N => (criticalShiftedGridProbe (x N).1 (h N),
      criticalShiftedGridProbe (x N).2 (h N))
    let q := fun N => (criticalShiftedGridProbe (x N).1 (h N) + h N,
      criticalShiftedGridProbe (x N).2 (h N))
    Tendsto r atTop (𝓝 0) ∧ Tendsto q atTop (𝓝 0) ∧
      ∀ N, q N - r N = h N • jetMomentumBasis 0 := by
  intro h r q
  have hh (N : ℕ) : 0 < h N := div_pos (by positivity [Real.pi_pos]) (by positivity)
  have ht : Tendsto h atTop (𝓝 0) := by
    have hu : Tendsto (fun N : ℕ => ((N : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop)
    simpa only [h, div_eq_mul_inv, mul_zero] using hu.const_mul (2 * Real.pi)
  have H (N : ℕ) := (criticalShiftedGridProbe_pair (x N) (hh N)).2
  refine ⟨?_, ?_, fun N => (H N).2.2⟩
  · apply tendsto_iff_norm_sub_tendsto_zero.mpr
    simpa only [sub_zero] using squeeze_zero (fun N => norm_nonneg (r N)) (fun N => (H N).1) ht
  · apply tendsto_iff_norm_sub_tendsto_zero.mpr
    simpa only [sub_zero] using squeeze_zero (fun N => norm_nonneg (q N)) (fun N => (H N).2.1) ht

end TiltedIsing.Impl.RG
