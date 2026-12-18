-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.FiniteWindowTestedJetTame
import all TiltedIsing.Impl.RG.FiniteWindowShellReadout

/-! # Stage-zero regularity from its own finite UV vacuum -/

public section

open Filter
open TiltedIsing.Impl.Reference GMT20Parameters TwoBlock
open TiltedIsing.Impl.Grassmann
open scoped SchwartzMap Topology

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow

/-- The finite UV vacuum suffices for analyticity of the prepared initial
action and for the absence of scalar and odd coordinates in its jets. -/
theorem packet9PreparedStageZero_regular_of_uvVacuum (w : Window) (g : ℝ) {m : ℕ}
    (J : Fin m → Bool → 𝓢(ReferenceSamplingPlane, ℂ)) (hStop : 0 < jointStop w)
    (hVac : scalarPart (gmt20NativeUVWeight (packet7C3Parameters w.D) packet7C3UVProfile
      (packet7InitialRadius w.D) packet7Gaussian g w.L w.M) ≠ 0) :
    let F := packet9BareProfileFourier J (packet9InitialDensity w.D g)
    let U := packet9PreparedShellCoordinates w g F 0
    AnalyticAt ℂ U 0 ∧ ∀ n v, iteratedFDeriv ℂ n U 0 v ∈ PreparedTame w := by
  intro F U
  let A : (Fin m → ℂ) →L[ℂ] (Fin m → PilotEntry w → ℂ) :=
    ContinuousLinearMap.pi fun i => ContinuousLinearMap.pi fun _ => ContinuousLinearMap.proj i
  have hA (t : Fin m → ℂ) : A t = fun i _ => t i := rfl
  have hcoords := packet9PilotUVModeWeight_algCoordsAnalytic w g J (fun e => e)
  have hWvac : scalarPart (W w g F 0 0) ≠ 0 := by
    simpa only [W, gmt20SignedUVWeight_zero] using hVac
  have hAmpVac := hWvac
  rw [← packet9PilotAmplitudeVacuum_eq_W w g J 0] at hAmpVac
  have hPrepared := packet9PilotAmplitudeShellInput_algCoordsAnalytic w g J 0 hcoords hAmpVac
  have hAnalytic : AnalyticAt ℂ U 0 := by
    apply AnalyticAt.pi
    intro S
    have h := (hPrepared S).comp_of_eq (A.analyticAt 0) A.map_zero
    simpa only [Function.comp_def, hA, packet9PilotAmplitudeHistory_allModes_eq_W,
      packet9PreparedShellCoordinates, ite_eq_left hStop, U, F] using h
  have hWAnalytic : AnalyticAt ℂ (fun t => scalarPart (W w g F 0 t)) 0 := by
    have h := (hcoords ∅).comp_of_eq (A.analyticAt 0) A.map_zero
    change AnalyticAt ℂ (fun t => (basis _).coord ∅ (W w g F 0 t)) 0
    change AnalyticAt ℂ (fun t => (basis _).coord ∅ (packet9PilotAmplitudeHistory w g J (A t) 0)) 0 at h
    simpa only [hA, packet9PilotAmplitudeHistory_allModes_eq_W, F] using h
  refine ⟨hAnalytic, fun n v S hS => ?_⟩
  have hz : (fun t => U t S) =ᶠ[𝓝 (0 : Fin m → ℂ)] fun _ => 0 := by
    rcases hS with rfl | hodd
    · filter_upwards [hWAnalytic.continuousAt.eventually_ne hWvac] with t ht
      simp only [U, packet9PreparedShellCoordinates, if_pos hStop]
      exact gmt20NativeShellInput_scalarPart_eq_zero_of_scalarPart_eq_zero _ _ _ _ _
        (scalarPart_logNormalized ht)
    · exact Eventually.of_forall fun t => packet9PreparedShellCoordinates_odd w g F 0 t S hodd
  let Q : PreparedCoords w →L[ℂ] ℂ := ContinuousLinearMap.proj S
  have hProj := congrArg (fun D => D v)
    (Q.iteratedFDeriv_comp_left (hAnalytic.contDiffAt (n := n)) le_rfl)
  have hZero := (hz.iteratedFDeriv ℂ n).eq_of_nhds
  change iteratedFDeriv ℂ n U 0 v S = 0
  rw [← show iteratedFDeriv ℂ n (fun t => U t S) 0 v = iteratedFDeriv ℂ n U 0 v S from hProj,
    hZero]
  by_cases hn : n = 0
  · subst n
    simp
  · rw [iteratedFDeriv_const_of_ne hn]
    rfl

end TiltedIsing.Impl.RG.Weak51.FiniteWindow
