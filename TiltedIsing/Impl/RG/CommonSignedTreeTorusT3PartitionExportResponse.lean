-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceUVTaylorRowsMember
public import TiltedIsing.Impl.RG.CriticalFlowNativeRunningVacuumSeries
import TiltedIsing.Impl.RG.CoefficientRgSourceRunningFixedMarkWordMajorants

public section

namespace TiltedIsing.Impl.RG.Packet8NativeTrajectoryAt

open Lozenge
open scoped ENNReal

local instance partitionResponseFieldOrder : LinearOrder FieldOccurrence :=
  inferInstanceAs (LinearOrder (Fin 4 ×ₗ (ℤ ×ₗ ℤ)))

variable {F : Weak51.Family} {β x y : ℝ} {hb : β ∈ (F.D.slice β).betaRange}
variable {hx : (x, y) ∈ F.K} {w : LiquidHoneycombWeights} {d : ℝ}

/-- Restrict the native shell's Taylor readout to the support of its labels. -/
theorem shellSource_taylorReadout_eq_tupleReadout_of_powerSeries
    (T : Packet8NativeTrajectoryAt hb hx w d) (j : ℕ) {E : Finset CoefficientRgEdge}
    {p : FormalMultilinearSeries ℂ (CoefficientRgFiniteSource E) ℂ} {r : ℝ≥0∞}
    (hp : HasFPowerSeriesOnBall (T.shellSource (E := E) j) p 0 r) {m : ℕ} (e : Fin m → E) :
    coefficientRgSourceTupleReadout (fun G => T.shellSource (E := G) j) (Subtype.val ∘ e) =
      coefficientRgSourceTaylorReadout (T.shellSource (E := E) j) e := by
  let G := coefficientRgSourceTupleSupport (Subtype.val ∘ e)
  have hGE : G ⊆ E := by
    intro v hv
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hv
    exact (e i).property
  let e₀ (i : Fin m) : G := ⟨(e i).val, Finset.mem_image_of_mem _ (Finset.mem_univ i)⟩
  exact coefficientRgSourceTaylorReadout_eq_of_extension
    (coefficientRgSourceExtendTo G E) Metric.isOpen_eball (Metric.mem_eball_self hp.r_pos)
    hp.analyticOnNhd.contDiffOn_of_completeSpace
    (Filter.Eventually.of_forall (fun A => (T.shellSource_extend hGE A j).symm))
    e₀ e (fun i => coefficientRgSourceExtendTo_single hGE (e₀ i))

/-- Join the UV and shell Taylor estimates in the analytic bulk response on
one disc, with the literal native ultraviolet term, shell terms and limit. -/
theorem sourceFunctional_of_nativeTaylorBounds
    (T : Packet8NativeTrajectoryAt hb hx w d) (E : Finset CoefficientRgEdge)
    {r C : ℝ} (hr : 0 < r) (hC : 0 < C)
    (hUV : ∃ p, HasFPowerSeriesOnBall (𝕜 := ℂ) (T.uvSource (E := E)) p 0 (ENNReal.ofReal r))
    (hShell : ∀ j, ∃ p, HasFPowerSeriesOnBall (𝕜 := ℂ) (T.shellSource (E := E) j) p 0 (ENNReal.ofReal r))
    (hUVBound : ∀ m (e : Fin m → CoefficientRgEdge),
      ‖coefficientRgSourceTupleReadout (fun G => T.uvSource (E := G)) e‖ ≤ C ^ m)
    (hShellBound : ∀ j m (e : Fin m → CoefficientRgEdge),
      ‖coefficientRgSourceTupleReadout (fun G => T.shellSource (E := G) j) e‖ ≤
        C ^ m * (2 : ℝ) ^ (-(3 : ℝ) * j / 4)) :
    ∃ B : CoefficientRgFiniteSourceFunctional E,
      B.ultraviolet = T.uvSource ∧ B.scaleTerm = T.shellSource ∧ B.limit = T.sourceLimit ∧
      B.smallerRadius = min r (1 / (2 * C * ((E.card : ℝ) + 1))) / 2 ∧
      B.tailConstant = 2 * (1 - coefficientRgSourceRatio)⁻¹ := by
  classical
  obtain ⟨pUV, hpUV⟩ := hUV
  choose p hp using hShell
  let control : CoefficientRgSourceTaylorControl E T.uvSource T.shellSource :=
    { kernel := fun j _ => coefficientRgSourceTaylorReadout (T.shellSource j)
      uvKernel := fun _ => coefficientRgSourceTaylorReadout T.uvSource
      C := C
      C_pos := hC
      r₀ := r
      r₀_pos := hr
      kernel_bound := fun j m e => by
        rw [← T.shellSource_taylorReadout_eq_tupleReadout_of_powerSeries j (hp j) e]
        exact hShellBound j m (Subtype.val ∘ e)
      uvKernel_bound := fun m e => by
        rw [← T.uvSource_taylorReadout_eq_tupleReadout_of_powerSeries hpUV e]
        exact hUVBound m (Subtype.val ∘ e)
      kernel_zero := fun j e => (coefficientRgSourceTaylorReadout_zero_order _ e).trans (T.shellSource_zero E j)
      uvKernel_zero := fun e => (coefficientRgSourceTaylorReadout_zero_order _ e).trans (T.uvSource_zero E)
      expansion := fun j A hA => coefficientRgSourceTaylor_hasSum_of_powerSeries (hp j) (by
        rwa [Metric.mem_eball, edist_lt_ofReal, dist_zero_right])
      uvExpansion := fun A hA => coefficientRgSourceTaylor_hasSum_of_powerSeries hpUV (by
        rwa [Metric.mem_eball, edist_lt_ofReal, dist_zero_right]) }
  exact ⟨control.functional, rfl, rfl, rfl, rfl, rfl⟩

end TiltedIsing.Impl.RG.Packet8NativeTrajectoryAt

end
