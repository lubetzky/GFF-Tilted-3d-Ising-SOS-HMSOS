-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.FiniteWindowFixedStopTail
import Mathlib.Tactic

/-! # Joint-stop reduction for the finite-window telescope 

A bound on the signed comparison-shell entries at the single joint stop `N = jointStop w`
(`FiniteWindowTelescopeStep.lean`), together with the slim regularity at `N`,
gives, by backward induction on `H ≤ N`, the regularity at every earlier stop `H` and the
terminal bound `‖terminal w u F H‖ ≤ C/(1-q) q^H`. The two theorems are the probe-accepted
block of (Lean block). -/

public section
open Filter TiltedIsing.Impl.Reference
namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow

/-- A bound on the signed entries at a single stop controls every earlier terminal. -/
theorem packet9_fixedStop_of_jointBound {w : Window} {u : ℝ} {m : ℕ} {F : Fourier m}
    {N H : ℕ} {C q : ℝ} (hC : 0 ≤ C) (hq : 0 ≤ q) (hq1 : q < 1)
    (hreg : Packet9TelescopeRegularity w u F N)
    (hb : ∀ j ≤ N, ‖comparisonShell w u F N j‖ ≤ C * q ^ j) (hH : H ≤ N) :
    Packet9TelescopeRegularity w u F H ∧
    ‖gmt20MixedDerivative (terminal w u F H)‖ ≤ C / (1 - q) * q ^ H := by
  have hd : 0 < 1 - q := sub_pos.mpr hq1
  have split (i : ℕ) :
      (∑ j ∈ Finset.range (i+1), comparisonShell w u F i j) =
      (∑ j ∈ Finset.range i, gmt20MixedDerivative (shell w u F j)) +
        gmt20MixedDerivative (terminal w u F i) := by
    rw [Finset.sum_range_succ]
    congr 1
    · exact Finset.sum_congr rfl fun j hj => ite_eq_left (Finset.mem_range.mp hj)
    · simp [comparisonShell]
  induction hH using Nat.decreasingInduction with
  | self =>
    refine ⟨hreg, le_trans ?_ (mul_le_mul_of_nonneg_right
      (show C ≤ C / (1-q) from (le_div_iff₀ hd).mpr (by nlinarith)) (pow_nonneg hq N))⟩
    simpa [comparisonShell] using hb N le_rfl
  | of_succ j hj ih =>
    have r : Packet9TelescopeRegularity w u F j := by
      refine ⟨fun i hi => hreg.vacuum i (hi.trans hj.le),
        fun i hi => hreg.rescale i (hi.trans hj), fun i hi => hreg.guard i (hi.trans hj), ?_⟩
      rw [packet9_terminalScalar_step w u F j 0 (hreg.vacuum j hj.le)
        (hreg.vacuum (j+1) hj) (hreg.rescale j hj) (hreg.guard j hj)
        (packet9_history_kineticEven w u F j 0)]
      exact mul_ne_zero (mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun i _ =>
        hreg.guard j hj i) (hreg.vacuum (j+1) hj)) ih.1.terminal
    have e := add_left_cancel
      ((packet9_finiteCumulant_telescope_of_telescopeRegularity w u F j r).symm.trans
        (packet9_finiteCumulant_telescope_of_telescopeRegularity w u F (j+1) ih.1))
    rw [split j, split (j+1), Finset.sum_range_succ, add_assoc] at e
    have hs : ‖gmt20MixedDerivative (shell w u F j)‖ ≤ C * q ^ j := by
      simpa only [comparisonShell, hj, ↓reduceIte] using hb j hj.le
    refine ⟨r, ?_⟩
    rw [add_left_cancel e]
    refine (norm_add_le _ _).trans ((add_le_add hs ih.2).trans_eq ?_)
    rw [pow_succ]
    field_simp
    ring

/-- The joint hypotheses need only hold eventually in volume and then in cutoff. -/
theorem packet9_eventualFixedStop_of_jointBound {D : AdaptedInfraredCutoffData} {u : ℝ}
    {m : ℕ} {F : Fourier m} {C q : ℝ} (hC : 0 ≤ C) (hq : 0 ≤ q) (hq1 : q < 1)
    (hb : ∀ᶠ L : ℝ in atTop, ∀ h : 0 < L, ∀ᶠ M : ℕ in atTop,
      let w : Window := ⟨D,L,h,M⟩
      Packet9TelescopeRegularity w u F (jointStop w) ∧
        ∀ j ≤ jointStop w, ‖comparisonShell w u F (jointStop w) j‖ ≤ C * q ^ j) :
    ∃ b : ℕ → ℝ, Summable b ∧ ∀ H : ℕ, ∀ᶠ L : ℝ in atTop, ∀ h : 0 < L,
      ∀ᶠ M : ℕ in atTop, Packet9TelescopeRegularity ⟨D,L,h,M⟩ u F H ∧
        ‖gmt20MixedDerivative (terminal ⟨D,L,h,M⟩ u F H)‖ ≤ b H := by
  refine ⟨fun H => C / (1 - q) * q ^ H,
    (summable_geometric_of_lt_one hq hq1).mul_left _, fun H => ?_⟩
  have hscale : 0 < infraredScale D.shell H := div_pos D.shell.dStar.property (by positivity)
  have hsize : Tendsto (fun L => packet9TorusSize D L H) atTop atTop :=
    (tendsto_id.atTop_mul_const hscale).atTop_div_const
      (Real.sqrt_pos.mpr (referenceLatticeOriented_det_pos D))
  filter_upwards [hb, hsize.eventually_ge_atTop 8, packet9TorusSize_eventually D] with L hL hH h0 h
  filter_upwards [hL h] with M hM
  exact packet9_fixedStop_of_jointBound hC hq hq1 hM.1 hM.2
    (packet9_le_jointStop_of_torusSize D L h M H h0 hH)

end TiltedIsing.Impl.RG.Weak51.FiniteWindow
