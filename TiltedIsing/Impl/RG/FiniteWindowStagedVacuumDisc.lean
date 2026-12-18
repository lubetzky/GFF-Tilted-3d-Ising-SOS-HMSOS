-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import Mathlib.Analysis.Complex.Basic
import Mathlib.Topology.Compactness.Compact

/-! # Stability of a zero-free complex disc under perturbation -/

public section

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow

/-- A continuous family that is nonzero on the closed unit disc at zero
parameter remains nonzero on a strictly larger disc for small parameters. -/
theorem stagedVacuum_exists_larger_zeroFreeDisc_of_unitDisc
    (Z : ℂ × ℂ → ℂ) (hZ : Continuous Z)
    (hUnit : ∀ z : ℂ, ‖z‖ ≤ 1 → Z (z, 0) ≠ 0) :
    ∃ R ρ : ℝ, 1 < R ∧ 0 < ρ ∧
      ∀ z s : ℂ, ‖z‖ ≤ R → ‖s‖ < ρ → Z (z, s) ≠ 0 := by
  let K := Metric.closedBall (0 : ℂ) 1
  let f (x : ℂ × (ℝ × ℂ)) := Z (((1 + x.2.1 : ℝ) : ℂ) * x.1, x.2.2)
  have hf : Continuous f := hZ.comp (by fun_prop)
  let U : Set (ℂ × (ℝ × ℂ)) := {x | f x ≠ 0}
  have hU : IsOpen U := isClosed_singleton.isOpen_compl.preimage hf
  have hK : K ×ˢ ({(0, 0)} : Set (ℝ × ℂ)) ⊆ U := by
    rintro ⟨z, p⟩ ⟨hz, hp⟩
    have hp' : p = (0, 0) := hp
    subst p
    have hz' : ‖z‖ ≤ 1 := by simpa only [K, Metric.mem_closedBall, dist_zero_right] using hz
    simpa only [U, Set.mem_setOf_eq, f, add_zero, Complex.ofReal_one, one_mul] using hUnit z hz'
  obtain ⟨A, B, _, hB, hKA, hZero, hAB⟩ :=
    generalized_tube_lemma (isCompact_closedBall (0 : ℂ) 1) isCompact_singleton hU hK
  obtain ⟨δ, hδ, hBall⟩ :=
    Metric.mem_nhds_iff.mp (hB.mem_nhds (hZero (Set.mem_singleton (0, 0))))
  let R := 1 + δ / 2
  have hR : 1 < R := by dsimp only [R]; linarith
  have hR₀ : 0 < R := zero_lt_one.trans hR
  refine ⟨R, δ, hR, hδ, ?_⟩
  intro z s hz hs
  let y := z / (R : ℂ)
  have hy : y ∈ K := by
    change y ∈ Metric.closedBall (0 : ℂ) 1
    rw [Metric.mem_closedBall, dist_zero_right, show y = z / (R : ℂ) from rfl,
      norm_div, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos hR₀, div_le_one hR₀]
    exact hz
  have hPoint : (δ / 2, s) ∈ B := hBall (by
    rw [Metric.mem_ball, Prod.dist_eq, Real.dist_eq, sub_zero, abs_of_pos (half_pos hδ),
      dist_zero_right, max_lt_iff]
    exact ⟨half_lt_self hδ, hs⟩)
  have h := hAB (show (y, (δ / 2, s)) ∈ A ×ˢ B from ⟨hKA hy, hPoint⟩)
  change Z ((R : ℂ) * (z / (R : ℂ)), s) ≠ 0 at h
  rwa [mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr hR₀.ne')] at h

end TiltedIsing.Impl.RG.Weak51.FiniteWindow
