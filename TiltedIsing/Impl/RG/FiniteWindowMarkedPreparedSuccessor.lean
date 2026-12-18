-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.SelectedFiniteWindowAmplitudeSuccessor
public import TiltedIsing.Impl.Reference.SelectedCenteredProjectedInput
import TiltedIsing.Impl.RG.FiniteWindowMarkedLogSummation
import TiltedIsing.Impl.RG.CommonSignedTreeLimitsAnalyticSeries

/-! # Ordered source jets on the next receiving mask -/

public section

open Filter Metric
open scoped SchwartzMap Topology

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow

open TiltedIsing.Impl.Grassmann TiltedIsing.Impl.Reference Packet7R1 GMT20Parameters TwoBlock

/-- At every positive source order, the mixed coefficient of the actual prepared successor is the signed
sum of the divided mixed logarithmic orders. Since the subtracted kinetic
jet is independent of the source amplitudes, it has zero mixed derivative. -/
theorem packet9MarkedPreparedCoord_hasSum_of_ballEnvelope
    (w : Window) (g : ℝ) {m : ℕ} (hm : 0 < m)
    (J : Fin m → Bool → 𝓢(ReferenceSamplingPlane, ℂ))
    (a : Fin m → PilotEntry w → ℂ) (j : ℕ)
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
    HasSum (fun r => gmt20MixedDerivative (F r)) (gmt20MixedDerivative (fun t =>
      read (Q (gmt20NativeShellInput P c w.L z' (logNormalized (V t (j+1))))))) := by
  intro c P V z z' C X Q read F hMask hVac hAn hBound
  let K := localQuadratic c w.L (fun _ => 0) (fun ω =>
    (z' * Complex.I * P.sqrtDisc, -z' * ((ω : ℤ) : ℂ) * P.sqrtDisc))
  let k := (1+z')⁻¹ ^ (u.card/2) * read K
  let H (t : Fin m → ℂ) := ∑' r, F r t
  let G (t : Fin m → ℂ) := read (Q (gmt20NativeShellInput P c w.L z' (logNormalized (V t (j+1)))))
  have hG : G =ᶠ[𝓝 0] H - (fun _ => k) := by
    filter_upwards [hVac] with t ht
    obtain ⟨_, hs⟩ := packet8_finiteWindowAmplitudeSuccessor_coord_hasSum_of_vacuumLog
      w g J (fun i e => t i * a i e) j ht.1 ht.2
    let D := (1+z')⁻¹ ^ (u.card/2)
    have htK : HasSum (fun r : ℕ => if r = 0 then k else 0) k := hasSum_ite_eq 0 _
    have h := (hs u hu).add htK
    have htSum : HasSum (fun r => F r t) (G t + k) := by
      rw [show G t = read (gmt20NativeShellInput P c w.L z' (logNormalized (V t (j+1)))) by
        exact hMask _]
      refine h.congr_fun fun r => ?_
      change D * read (stepLogCoefficient C (X t) (r+1)) =
        D * (read (stepLogCoefficient C (X t) (r+1)) - if r = 0 then read K else 0) +
          if r = 0 then k else 0
      by_cases hr : r = 0 <;> simp only [hr, ite_true, ite_false, k, D, sub_zero, add_zero] <;> ring
    exact eq_sub_of_add_eq htSum.tsum_eq.symm
  have hH : AnalyticAt ℂ H 0 := Packet3.analyticAt_tsum_of_ball_envelope hR hE hAn hBound
  have hEqual : gmt20MixedDerivative G = gmt20MixedDerivative H := by
    have hc : iteratedFDeriv ℂ m (fun _ : Fin m → ℂ => k) 0 = 0 := by
      rw [iteratedFDeriv_const_of_ne hm.ne' k, Pi.zero_apply]
    have hg := (Filter.EventuallyEq.iteratedFDeriv (𝕜 := ℂ) hG m).eq_of_nhds
    rw [iteratedFDeriv_sub_apply hH.contDiffAt contDiffAt_const, hc, sub_zero] at hg
    exact DFunLike.congr_fun hg _
  change HasSum (fun r => gmt20MixedDerivative (F r)) (gmt20MixedDerivative G)
  rw [hEqual]
  exact iteratedFDeriv_apply_hasSum_of_ballEnvelope hR hE hAn hBound (fun i => Pi.single i 1)

end TiltedIsing.Impl.RG.Weak51.FiniteWindow
