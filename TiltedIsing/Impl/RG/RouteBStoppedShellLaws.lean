-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.NativeLatticeTelescope
import TiltedIsing.Impl.RG.CoefficientRgSourceFunctionalSeries

/-! # Native lattice shell laws on the stopped Route B run -/

public section

namespace TiltedIsing.Impl.RG

variable {F : Weak51.Family} {β x y : ℝ}
  {hb : β ∈ (F.D.slice β).betaRange} {hx : (x, y) ∈ F.K}
  {w : LiquidHoneycombWeights} {d : ℝ}

/-- The shell Taylor contract gives analyticity at zero for the literal
shell increment used by the successor. -/
theorem Packet8NativeTrajectoryAt.SourceShellSummabilityByEdgeSet.shellAnalyticAt
    {T : Packet8NativeTrajectoryAt hb hx w d} (h : T.SourceShellSummabilityByEdgeSet)
    (j : ℕ) (E : Finset CoefficientRgEdge) :
    AnalyticAt ℂ (T.shellSource (E := E) j) 0 := by
  obtain ⟨C, c, hC, hc, W, _, _, _, hW0, _, hWb, _, _, _, hExp⟩ := h
  obtain ⟨r, hr, hOn⟩ := hExp E
  have hDamp : (2 : ℝ) ^ (-(3 : ℝ) * j / 4) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (by
      have hj : 0 ≤ (j : ℝ) := Nat.cast_nonneg j
      linarith)
  have hBound (m : ℕ) (e : Fin m → CoefficientRgEdge) : ‖W j m e‖ ≤ C ^ m := by
    exact (hWb j m e).trans ((mul_exp_neg_sqrt_le (by positivity) hc.le).trans
      (mul_le_of_le_one_right (by positivity) hDamp))
  let K : CoefficientRgSourceTaylorControl E (T.shellSource (E := E) j) (fun _ _ => 0) :=
    coefficientRgSourceTaylorControlOfKernels (fun _ _ _ => 0) (W j) C r hC hr
      (fun _ _ _ => by rw [norm_zero]; positivity) hBound
      (fun _ _ => rfl) (hW0 j) (fun A hA => ⟨fun _ => by simp [coefficientRgSourceTaylorSum],
        (hOn A hA).1 j⟩)
  have hK := K.hasFPowerSeriesOnBall.analyticAt
  have hLimit : coefficientRgSourceSeriesLimit (T.shellSource (E := E) j) (fun _ _ => 0) =
      T.shellSource (E := E) j := by
    funext A
    simp [coefficientRgSourceSeriesLimit]
  rwa [hLimit] at hK

namespace Weak51

/-- The selected native shell contract simultaneously gives the
lattice pointwise clause and the shell analyticity needed. -/
theorem packet8_routeB_shellLaws_on_stoppedTrace
    {F : Family} {hF : Admissible F} {P : Packet10SectorLawStoppedProducerInputsForP8On F hF}
    (h : Packet9SelectedNativeSourceShellByEdgeSetOn P) :
    Packet8AtomicEventuallyOn P (fun A _ =>
      A.trajectory.ShellPointwise ∧ ∀ j E, AnalyticAt ℂ (A.trajectory.shellSource (E := E) j) 0) := by
  filter_upwards [h] with β₀ hAt
  intro hbase β hβ hb x y hx
  have hShell := hAt hbase β hβ hb x y hx
  exact ⟨hShell.shellPointwise, hShell.shellAnalyticAt⟩

end Weak51

end TiltedIsing.Impl.RG
