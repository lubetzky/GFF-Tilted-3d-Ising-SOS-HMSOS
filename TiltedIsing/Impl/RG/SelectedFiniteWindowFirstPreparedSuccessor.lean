-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.SelectedFiniteWindowScalarLogSum
public import TiltedIsing.Impl.Reference.SelectedCenteredProjectedInput
public import TiltedIsing.Impl.Reference.GMT17PureLocalCumulant
import TiltedIsing.Impl.Reference.GMT17PureLocalBeta
import TiltedIsing.Impl.RG.CommonSignedTreeLimitsAnalyticSeries

/-! # One-source coefficients of the prepared finite-window successor -/

public section

open Filter Metric
open scoped SchwartzMap Topology

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow

open TiltedIsing.Impl.Grassmann TiltedIsing.Impl.Reference Packet7R1 GMT20Parameters TwoBlock

/-- The one-source coordinate on the next receiving mask is the signed
sum of the field-divided first derivatives of the logarithmic orders.
The ordinary kinetic atom has zero derivative in the tested source. -/
theorem finiteWindowAmplitudeFirstPreparedCoord_hasSum_of_ballEnvelope
    (w : Window) (g : ℝ) {m : ℕ} (J : Fin m → Bool → 𝓢(ReferenceSamplingPlane, ℂ))
    (a : Fin m → PilotEntry w → ℂ) (j : ℕ) (v : Fin m → ℂ)
    (u : Finset (Fin (4*irDim (packet7InitialRadius w.D) w.L))) (hu : u.Nonempty)
    (R : ℝ) (hR : 0 < R) (E : ℕ → ℝ) (hE : Summable E) :
    let c := packet7InitialRadius w.D
    let P := packet7C3Parameters w.D
    let V (t : Fin m → ℂ) (k : ℕ) := packet9PilotAmplitudeHistory w g J
      (fun i e => t i * a i e) k
    let z := zAt w g j
    let z' := zAt w g (j+1)
    let C := P.shellCovariance c w.L j z
    let X (t : Fin m → ℂ) := substitute (gmt20NativeShellInput P c w.L z
      (logNormalized (V t j)))
    let Q := nativeReceivingLowModeProjection c w.L (j+1)
    let read := (basis _).coord u
    let F (r : ℕ) (t : Fin m → ℂ) := (1+z')⁻¹ ^ (u.card/2) *
      read (stepLogCoefficient C (X t) (r+1))
    (∀ A, read (Q A) = read A) →
    (∀ᶠ t : Fin m → ℂ in 𝓝 0, scalarPart (V t j) ≠ 0 ∧
      Summable (fun n => ‖scalarPart (stepLogCoefficient C (X t) n)‖)) →
    (∀ r, AnalyticOnNhd ℂ (F r) (ball 0 R)) →
    (∀ r t, t ∈ ball 0 R → ‖F r t‖ ≤ E r) →
    HasSum (fun r => fderiv ℂ (F r) 0 v) (fderiv ℂ (fun t =>
      read (Q (gmt20NativeShellInput P c w.L z' (logNormalized (V t (j+1)))))) 0 v) := by
  intro c P V z z' C X Q read F hMask hVac hAn hBound
  let K := localQuadratic c w.L (fun _ => 0) (fun ω =>
    (z' * Complex.I * P.sqrtDisc, -z' * ((ω : ℤ) : ℂ) * P.sqrtDisc))
  let D := (1+z')⁻¹ ^ (u.card/2)
  let k := D * read K
  let H (t : Fin m → ℂ) := ∑' r, F r t
  let G (t : Fin m → ℂ) := read (Q (gmt20NativeShellInput P c w.L z' (logNormalized (V t (j+1)))))
  have hG : G =ᶠ[𝓝 0] H - (fun _ => k) := by
    filter_upwards [hVac] with t ht
    obtain ⟨_, hCoeff⟩ := packet8_finiteWindowAmplitudeSuccessor_coord_hasSum_of_vacuumLog
      w g J (fun i e => t i * a i e) j ht.1 ht.2
    have hK : HasSum (fun r : ℕ => if r = 0 then k else 0) k := hasSum_ite_eq 0 _
    have h := (hCoeff u hu).add hK
    have hSum : HasSum (fun r => F r t) (G t + k) := by
      rw [show G t = read (gmt20NativeShellInput P c w.L z' (logNormalized (V t (j+1)))) from hMask _]
      refine h.congr_fun fun r => ?_
      change D * read (stepLogCoefficient C (X t) (r+1)) =
        D * (read (stepLogCoefficient C (X t) (r+1)) - if r = 0 then read K else 0) +
          if r = 0 then k else 0
      by_cases hr : r = 0 <;> simp only [hr, ite_true, ite_false, k, sub_zero, add_zero] <;> ring
    exact eq_sub_of_add_eq hSum.tsum_eq.symm
  have hSeries := Packet3.NormallyRepresents.of_wide_ball_envelope
    (show R/2 < R by linarith) hE hAn hBound
  have hZero : (0 : Fin m → ℂ) ∈ ball 0 (R/2) := mem_ball_self (by positivity)
  have hDeriv : fderiv ℂ G 0 = fderiv ℂ H 0 := by
    rw [hG.fderiv_eq]
    exact fderiv_sub_const k
  change HasSum (fun r => fderiv ℂ (F r) 0 v) (fderiv ℂ G 0 v)
  rw [hDeriv]
  exact ((hSeries.2.2.2.2.2.2 0 hZero).2).map
    (ContinuousLinearMap.apply ℂ ℂ v) (ContinuousLinearMap.continuous _)

end TiltedIsing.Impl.RG.Weak51.FiniteWindow
