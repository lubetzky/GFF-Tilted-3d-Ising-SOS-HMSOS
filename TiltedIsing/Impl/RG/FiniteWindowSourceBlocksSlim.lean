-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.FiniteWindowSourceBlocks
public import TiltedIsing.Impl.RG.FiniteWindowShellReadoutSlim
import all TiltedIsing.Impl.RG.FiniteWindowSourceBlocks
import all TiltedIsing.Impl.RG.FiniteWindowShellReadoutSlim
import all TiltedIsing.Impl.RG.FiniteWindowShellReadout
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Tactic

/-! # Source blocks of the joint-stop comparison shell under the slim regularity 

Sibling of `packet9_signedEntryShellSum_eq_sourceBlocks`
(`FiniteWindowSourceBlocks.lean`): the regularity hypothesis `ScalarHistoryRegularity` is
replaced by `Packet9TelescopeRegularity` at the joint stop, and the left-hand side is the
comparison shell `comparisonShell w g F (jointStop w) j` itself, not the sum of its entry shells.
The proof is the chain rule `iteratedFDeriv_comp` for the outer connected scalar logarithm `R` of
the prepared input coordinates `U`. -/

@[expose] public section

open TiltedIsing.Impl.Reference TiltedIsing.Impl.Reference.TwoBlock
open TiltedIsing.Impl.Reference.GMT20Parameters
open scoped SchwartzMap Topology

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow

noncomputable section

/-- Analyticity of the prepared input coordinates under the slim regularity. -/
theorem packet9PreparedShellCoordinates_analyticAt_slim (w : Window) (g : ℝ) {m : ℕ}
    (J : Fin m → Bool → 𝓢(ReferenceSamplingPlane, ℂ)) (j : ℕ) (hj : j ≤ jointStop w)
    (hreg : Packet9TelescopeRegularity w g
      (packet9BareProfileFourier J (packet9InitialDensity w.D g)) (jointStop w)) :
    AnalyticAt ℂ (packet9PreparedShellCoordinates w g
      (packet9BareProfileFourier J (packet9InitialDensity w.D g)) j) 0 := by
  let A : (Fin m → ℂ) →L[ℂ] (Fin m → PilotEntry w → ℂ) :=
    ContinuousLinearMap.pi fun i => ContinuousLinearMap.pi fun _ => ContinuousLinearMap.proj i
  have ha (t : Fin m → ℂ) : A t = fun i _ => t i := rfl
  have hcoords := packet9PilotAmplitudeHistory_algCoordsAnalytic_slim w g J hreg j hj
  have hvac := packet9PilotAmplitudeVacuum_ne_zero_slim w g J hreg j hj
  have hlog := packet9PilotCoordsLogNormalized hcoords hvac
  have hinput := packet9PilotAmplitudeShellInput_algCoordsAnalytic w g J j hcoords hvac
  apply AnalyticAt.pi
  intro S
  by_cases hr : j < jointStop w
  · have h := (hinput S).comp_of_eq (A.analyticAt 0) A.map_zero
    simpa only [Function.comp_def, ha, packet9PilotAmplitudeHistory_allModes_eq_W,
      packet9PreparedShellCoordinates, ite_eq_left hr] using h
  · have h := (hlog S).comp_of_eq (A.analyticAt 0) A.map_zero
    simpa only [Function.comp_def, ha, packet9PilotAmplitudeHistory_allModes_eq_W,
      packet9PreparedShellCoordinates, ite_eq_right hr] using h

/-- The base vacuum of the prepared root is nonzero under the slim regularity. -/
theorem packet9PreparedShellRoot_vacuum_ne_zero_slim (w : Window) (g : ℝ) {m : ℕ}
    (F : Fourier m) (j : ℕ) (hj : j ≤ jointStop w)
    (hreg : Packet9TelescopeRegularity w g F (jointStop w)) :
    scalarPart (integrate (packet9PreparedShellCovariance w g j)
      (packet9ShellOfCoordinates (packet9PreparedShellCoordinates w g F j 0))) ≠ 0 := by
  rcases lt_or_eq_of_le hj with hr | rfl
  · rw [packet9PreparedShellCovariance, ite_eq_left hr, preparedInput_regular w g F j 0 hr,
      ← w_succ_integrate]
    exact hreg.vacuum (j+1) hr
  · have hn := Nat.lt_irrefl (jointStop w)
    rw [packet9PreparedShellCovariance, ite_eq_right hn, preparedInput_terminal w g F _ 0 hn]
    exact hreg.terminal

/-- The comparison shell at the joint stop is the sum over source partitions of the derivatives of
the outer connected logarithm `R` of the prepared coordinates, each block applying its own mixed
incoming derivative of the prepared coordinates `U`. Slim sibling of
`packet9_signedEntryShellSum_eq_sourceBlocks`. -/
theorem packet9_comparisonShell_eq_sourceBlocks (w : Window) (g : ℝ) {m : ℕ}
    (J : Fin m → Bool → 𝓢(ReferenceSamplingPlane, ℂ)) (j : ℕ) (hj : j ≤ jointStop w)
    (hreg : Packet9TelescopeRegularity w g
      (packet9BareProfileFourier J (packet9InitialDensity w.D g)) (jointStop w)) :
    let U := packet9PreparedShellCoordinates w g
      (packet9BareProfileFourier J (packet9InitialDensity w.D g)) j
    let R := packet9PreparedShellRoot w g j (U 0)
    comparisonShell w g (packet9BareProfileFourier J (packet9InitialDensity w.D g))
        (jointStop w) j =
      ∑ p : OrderedFinpartition m, iteratedFDeriv ℂ p.length R (U 0) (fun b =>
        iteratedFDeriv ℂ (p.partSize b) U 0 (fun i => Pi.single (p.emb b i) 1)) := by
  classical
  let F := packet9BareProfileFourier J (packet9InitialDensity w.D g)
  let U := packet9PreparedShellCoordinates w g F j
  let R := packet9PreparedShellRoot w g j (U 0)
  have hread : comparisonShell w g F (jointStop w) j = gmt20MixedDerivative (R ∘ U) := by
    rcases lt_or_eq_of_le hj with hr | hje
    · rw [comparisonShell, ite_eq_left hr, show R ∘ U = shell w g F j from
        preparedRoot_regular w g F j hr]
    · have he : R ∘ U = terminal w g F (jointStop w) := by
        dsimp only [R, U]
        rw [hje]
        exact preparedRoot_terminal w g F
      rw [comparisonShell, ite_eq_right (not_lt.mpr hje.ge), ite_eq_left hje, he]
  have hU := packet9PreparedShellCoordinates_analyticAt_slim w g J j hj hreg
  have hR := preparedRoot_analytic w g j (U 0)
    (packet9PreparedShellRoot_vacuum_ne_zero_slim w g F j hj hreg)
  change comparisonShell w g F (jointStop w) j = _
  rw [hread]
  unfold gmt20MixedDerivative
  rw [iteratedFDeriv_comp hR.contDiffAt hU.contDiffAt (n := (m : WithTop ℕ∞)) le_rfl]
  simp only [FormalMultilinearSeries.taylorComp, sum_apply,
    FormalMultilinearSeries.compAlongOrderedFinpartition_apply,
    OrderedFinpartition.applyOrderedFinpartition_apply, ftaylorSeries, Function.comp_def, U, F]

end
end TiltedIsing.Impl.RG.Weak51.FiniteWindow
