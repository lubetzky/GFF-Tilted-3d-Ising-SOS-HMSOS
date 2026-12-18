-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.FiniteWindowTwoSourceModeReadout
public import TiltedIsing.Impl.RG.FiniteWindowTwoVertexReferenceRow
import Mathlib.MeasureTheory.VectorMeasure.SetIntegral
import Mathlib.Data.Nat.Log

public section

open Filter MeasureTheory
open TiltedIsing.Impl.Reference TiltedIsing.Impl.Reference.GMT20Parameters
open TiltedIsing.Impl.Transfer
open scoped SchwartzMap

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow

/-- A fixed shell is preterminal for all sufficiently large real periods,
uniformly over the ultraviolet cutoff of the window. -/
theorem packet8_fixedShell_eventually_lt_jointStop (D : AdaptedInfraredCutoffData) (j : ℕ) :
    ∀ᶠ L : ℝ in atTop, ∀ hL : 0 < L, ∀ M : ℕ,
      j < jointStop ⟨D, L, hL, M⟩ := by
  have hs : 0 < infraredScale D.shell 0 := by
    rw [packet9_infraredScale_zero]
    exact D.shell.dStar.property
  have hd : 0 < Real.sqrt (referenceLatticeOrientedMatrix D).det :=
    Real.sqrt_pos.mpr (referenceLatticeOriented_det_pos D)
  let n := (2 : ℕ) ^ (j+1)
  filter_upwards [eventually_ge_atTop
    ((n : ℝ) * 8 * Real.sqrt (referenceLatticeOrientedMatrix D).det /
      infraredScale D.shell 0)] with L hbound hL M
  have hf : n ≤ ⌊packet9TorusSize D L 0 / 8⌋₊ := by
    apply Nat.le_floor
    unfold packet9TorusSize
    rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 8), le_div_iff₀ hd]
    exact (div_le_iff₀ hs).mp hbound
  have hn : 0 < n := by dsimp [n]; positivity
  change j + 1 ≤ Nat.log2 ⌊packet9TorusSize D L 0 / 8⌋₊
  exact (Nat.le_log2 (hn.trans_le hf).ne').mpr hf

/-- On a regular preterminal window, the full calibrated mixed shell
coefficient is the sum of the ordered one-block and exterior-pair rows.
The entry history includes the initial-density calibration in each slot. -/
theorem packet8_finiteWindowTwoSource_eq_exteriorRows_of_sameHistoryJets
    (w : Window) (g : ℝ) (J : Fin 2 → Bool → 𝓢(ReferenceSamplingPlane, ℂ))
    (j : ℕ) (hj : j < jointStop w)
    (hreg : ScalarHistoryRegularity w g
      (packet9BareProfileFourier J (packet9InitialDensity w.D g)) (jointStop w))
    (hjets : ∀ r : Fin 2 → PilotEntry w,
      Packet9SameHistoryTwoVertexJetFormula_of_scalarRegularity w g J r j hj.le) :
    gmt20MixedDerivative
      (shell w g (packet9BareProfileFourier J (packet9InitialDensity w.D g)) j) =
    ∑ r : Fin 2 → PilotEntry w, packet9TwoVertexExteriorRowContribution w g J r j := by
  rw [packet8_finiteWindowTwoSource_eq_entryShell_sum_of_regular w g J j hj hreg]
  exact Finset.sum_congr rfl fun r _ => entry_eq_exterior_of_jets w g J r j hj.le hreg (hjets r)

/-- Testing a displacement measure counts the zero-displacement atom exactly
once, with the test evaluated at zero. This applies to each signed row and
to its signed sum, including where the two ordered insertions coincide. -/
theorem packet8_testDisplacement_eq_contact_add_compl
    (μ : VectorMeasure ReferenceSamplingPlane ℂ) (F : ReferenceSamplingPlane → ℂ)
    (hF : μ.Integrable F) :
    (∫ᵛ x, F x ∂[ContinuousLinearMap.mul ℝ ℂ; μ]) =
      F 0 * μ {0} + ∫ᵛ x in ({0}ᶜ : Set ReferenceSamplingPlane),
        F x ∂[ContinuousLinearMap.mul ℝ ℂ; μ] := by
  rw [← VectorMeasure.setIntegral_add_compl (measurableSet_singleton 0) hF,
    VectorMeasure.integral_singleton]
  rfl

end TiltedIsing.Impl.RG.Weak51.FiniteWindow
