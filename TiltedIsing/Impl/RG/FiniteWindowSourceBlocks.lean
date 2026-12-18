-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.FiniteWindowShellReadout
import all TiltedIsing.Impl.RG.FiniteWindowShellReadout
import TiltedIsing.Impl.RG.FiniteWindowTelescopeAlgebra
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Tactic

/-! # Finite source blocks at an evaluated reference shell -/

@[expose] public section

open TiltedIsing.Impl.Reference TiltedIsing.Impl.Reference.TwoBlock
open TiltedIsing.Impl.Reference.GMT20Parameters
open scoped SchwartzMap Topology

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow

noncomputable section

/-- Incoming coordinates prepared for the ordinary or terminal integration at the joint stop. -/
def packet9PreparedShellCoordinates (w : Window) (g : ℝ) {m : ℕ}
    (F : Fourier m) (j : ℕ) (t : Fin m → ℂ) :
    Finset (Fin (4 * irDim (packet7InitialRadius w.D) w.L)) → ℂ :=
  let P := packet7C3Parameters w.D
  let c := packet7InitialRadius w.D
  let V := logNormalized (W w g F j t)
  fun S => (basis _).coord S
    (if j < jointStop w then gmt20NativeShellInput P c w.L (zAt w g j) V else V)

/-- The covariance selected for the prepared finite-shell input. -/
def packet9PreparedShellCovariance (w : Window) (g : ℝ) (j : ℕ) :
    Fin (irDim (packet7InitialRadius w.D) w.L) → ℂ :=
  if j < jointStop w then
    (packet7C3Parameters w.D).shellCovariance (packet7InitialRadius w.D) w.L j (zAt w g j)
  else low w (jointStop w)

/-- Reconstruct a finite Grassmann element from its exterior coefficients. -/
def packet9ShellOfCoordinates {n : ℕ} (a : Finset (Fin (4 * n)) → ℂ) : Alg n :=
  (basis n).repr.symm (Finsupp.equivFunOnFinite.symm a)

private theorem ofCoordinates_coord {n : ℕ} (A : Alg n) :
    packet9ShellOfCoordinates ((basis n).coord · A) = A := by
  unfold packet9ShellOfCoordinates
  rw [show Finsupp.equivFunOnFinite.symm ((basis n).coord · A) = (basis n).repr A by
    ext S
    simp [Module.Basis.coord_apply]]
  exact (basis n).repr.symm_apply_apply A

/-- The outer connected scalar logarithm at fixed base vacuum in prepared coordinates.
At a regular shell the incoming scalar term is removed. -/
def packet9PreparedShellRoot (w : Window) (g : ℝ) (j : ℕ)
    (a₀ a : Finset (Fin (4 * irDim (packet7InitialRadius w.D) w.L)) → ℂ) : ℂ :=
  let A := packet9ShellOfCoordinates a
  let C := packet9PreparedShellCovariance w g j
  Complex.log (scalarPart (integrate C A) /
    scalarPart (integrate C (packet9ShellOfCoordinates a₀))) -
    (if j < jointStop w then scalarPart A else 0)

private theorem preparedCoordinates_analytic (w : Window) (g : ℝ) {m : ℕ}
    (J : Fin m → Bool → 𝓢(ReferenceSamplingPlane, ℂ)) (j : ℕ) (hj : j ≤ jointStop w)
    (hreg : ScalarHistoryRegularity w g
      (packet9BareProfileFourier J (packet9InitialDensity w.D g)) (jointStop w)) :
    AnalyticAt ℂ (packet9PreparedShellCoordinates w g
      (packet9BareProfileFourier J (packet9InitialDensity w.D g)) j) 0 := by
  let A : (Fin m → ℂ) →L[ℂ] (Fin m → PilotEntry w → ℂ) :=
    ContinuousLinearMap.pi fun i => ContinuousLinearMap.pi fun _ => ContinuousLinearMap.proj i
  have ha (t : Fin m → ℂ) : A t = fun i _ => t i := rfl
  have hcoords := packet9PilotAmplitudeHistory_algCoordsAnalytic w g J hreg j hj
  have hvac := packet9PilotAmplitudeVacuum_ne_zero w g J hreg j hj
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

private theorem preparedRoot_analytic (w : Window) (g : ℝ) (j : ℕ)
    (a₀ : Finset (Fin (4 * irDim (packet7InitialRadius w.D) w.L)) → ℂ)
    (h : scalarPart (integrate (packet9PreparedShellCovariance w g j) (packet9ShellOfCoordinates a₀)) ≠ 0) :
    AnalyticAt ℂ (packet9PreparedShellRoot w g j a₀) a₀ := by
  have ha : Packet9FiniteWindowAlgCoordsAnalytic packet9ShellOfCoordinates a₀ := by
    intro S
    have he (a : Finset (Fin (4 * irDim (packet7InitialRadius w.D) w.L)) → ℂ) :
        (basis _).coord S (packet9ShellOfCoordinates a) = a S := by
      classical
      simp [packet9ShellOfCoordinates, Module.Basis.coord_apply]
    simp only [he]
    let proj : (Finset (Fin (4 * irDim (packet7InitialRadius w.D) w.L)) → ℂ) →L[ℂ] ℂ :=
      ContinuousLinearMap.proj S
    exact proj.analyticAt a₀
  have hi := packet9PilotCoordsLinearMap (partialWick (packet9PreparedShellCovariance w g j))
    (packet9PilotCoordsExpTrunc (packet9PilotCoordsLinearMap substitute.toLinearMap ha))
  have hi' : Packet9FiniteWindowAlgCoordsAnalytic
      (fun a => integrate (packet9PreparedShellCovariance w g j) (packet9ShellOfCoordinates a)) a₀ := hi
  have hlog := packet9FiniteWindowLogRatio_analyticAt_of_coords
    (fun a => integrate (packet9PreparedShellCovariance w g j) (packet9ShellOfCoordinates a)) a₀ hi' h
  have hs : AnalyticAt ℂ (fun a => scalarPart (packet9ShellOfCoordinates a)) a₀ := ha ∅
  unfold packet9PreparedShellRoot
  by_cases hr : j < jointStop w
  · simpa only [ite_eq_left hr] using hlog.fun_sub hs
  · simpa only [ite_eq_right hr, sub_zero] using hlog

private theorem w_succ_integrate (w : Window) (g : ℝ) {m : ℕ}
    (F : Fourier m) (j : ℕ) (t : Fin m → ℂ) :
    W w g F (j+1) t =
      integrate ((packet7C3Parameters w.D).shellCovariance
        (packet7InitialRadius w.D) w.L j (zAt w g j))
        (gmt20NativeShellInput (packet7C3Parameters w.D) (packet7InitialRadius w.D)
          w.L (zAt w g j) (logNormalized (W w g F j t))) := rfl

private theorem preparedInput_regular (w : Window) (g : ℝ) {m : ℕ}
    (F : Fourier m) (j : ℕ) (t : Fin m → ℂ) (hr : j < jointStop w) :
    packet9ShellOfCoordinates (packet9PreparedShellCoordinates w g F j t) =
      gmt20NativeShellInput (packet7C3Parameters w.D) (packet7InitialRadius w.D)
        w.L (zAt w g j) (logNormalized (W w g F j t)) := by
  unfold packet9PreparedShellCoordinates
  exact (congrArg packet9ShellOfCoordinates (funext fun S => by rw [ite_eq_left hr])).trans
    (ofCoordinates_coord _)

private theorem preparedInput_terminal (w : Window) (g : ℝ) {m : ℕ}
    (F : Fourier m) (j : ℕ) (t : Fin m → ℂ) (hr : ¬ j < jointStop w) :
    packet9ShellOfCoordinates (packet9PreparedShellCoordinates w g F j t) =
      logNormalized (W w g F j t) := by
  unfold packet9PreparedShellCoordinates
  exact (congrArg packet9ShellOfCoordinates (funext fun S => by rw [ite_eq_right hr])).trans
    (ofCoordinates_coord _)

private theorem preparedRoot_regular (w : Window) (g : ℝ) {m : ℕ}
    (F : Fourier m) (j : ℕ) (hr : j < jointStop w) :
    packet9PreparedShellRoot w g j (packet9PreparedShellCoordinates w g F j 0) ∘
      packet9PreparedShellCoordinates w g F j = shell w g F j := by
  funext t
  simp only [Function.comp_apply, packet9PreparedShellRoot, packet9PreparedShellCovariance,
    ite_eq_left hr, preparedInput_regular w g F j t hr, preparedInput_regular w g F j 0 hr,
    ← w_succ_integrate, shell, logRatio]

private theorem preparedRoot_terminal (w : Window) (g : ℝ) {m : ℕ}
    (F : Fourier m) :
    packet9PreparedShellRoot w g (jointStop w)
        (packet9PreparedShellCoordinates w g F (jointStop w) 0) ∘
      packet9PreparedShellCoordinates w g F (jointStop w) = terminal w g F (jointStop w) := by
  funext t
  have hn := Nat.lt_irrefl (jointStop w)
  simp only [Function.comp_apply, packet9PreparedShellRoot, packet9PreparedShellCovariance,
    ite_eq_right hn, preparedInput_terminal w g F _ t hn, preparedInput_terminal w g F _ 0 hn,
    sub_zero, terminal, logRatio]

private theorem preparedRoot_vacuum (w : Window) (g : ℝ) {m : ℕ}
    (F : Fourier m) (j : ℕ) (hj : j ≤ jointStop w)
    (hreg : ScalarHistoryRegularity w g F (jointStop w)) :
    scalarPart (integrate (packet9PreparedShellCovariance w g j)
      (packet9ShellOfCoordinates (packet9PreparedShellCoordinates w g F j 0))) ≠ 0 := by
  obtain ⟨_, _, _, _, hstep, _, _, _, _, hterm, _, _, _, _⟩ := hreg
  rcases lt_or_eq_of_le hj with hr | rfl
  · rw [packet9PreparedShellCovariance, ite_eq_left hr, preparedInput_regular w g F j 0 hr,
      ← w_succ_integrate]
    exact hstep (j+1) hr
  · have hn := Nat.lt_irrefl (jointStop w)
    rw [packet9PreparedShellCovariance, ite_eq_right hn, preparedInput_terminal w g F _ 0 hn]
    exact hterm

/-- The signed finite mode sum is the sum over source partitions at the evaluated root.
Each block applies its own mixed incoming derivative and all blocks are evaluated against
the same interacting base at the given shell. The terminal case uses its joint covariance. -/
theorem packet9_signedEntryShellSum_eq_sourceBlocks (w : Window) (g : ℝ) {m : ℕ}
    (J : Fin m → Bool → 𝓢(ReferenceSamplingPlane, ℂ)) (j : ℕ) (hj : j ≤ jointStop w)
    (hreg : ScalarHistoryRegularity w g
      (packet9BareProfileFourier J (packet9InitialDensity w.D g)) (jointStop w)) :
    let U := packet9PreparedShellCoordinates w g
      (packet9BareProfileFourier J (packet9InitialDensity w.D g)) j
    let R := packet9PreparedShellRoot w g j (U 0)
    (∑ r : Fin m → PilotEntry w, gmt20MixedDerivative (entryShell w g J r j)) =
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
  have hU := preparedCoordinates_analytic w g J j hj hreg
  have hR := preparedRoot_analytic w g j (U 0) (preparedRoot_vacuum w g F j hj hreg)
  rw [← (packet9EntryShellReadout_of_scalarRegularity w g J j hreg).2.2, hread]
  unfold gmt20MixedDerivative
  rw [iteratedFDeriv_comp hR.contDiffAt hU.contDiffAt (n := (m : WithTop ℕ∞)) le_rfl]
  simp only [FormalMultilinearSeries.taylorComp, sum_apply,
    FormalMultilinearSeries.compAlongOrderedFinpartition_apply,
    OrderedFinpartition.applyOrderedFinpartition_apply, ftaylorSeries, Function.comp_def, U, F]

/-- Every incoming source block, including the vacuum value, has zero scalar coordinate.
The scalar contributed at an earlier scale has already been removed from the input. -/
theorem packet9_preparedShellJet_scalar_zero (w : Window) (g : ℝ) {m : ℕ}
    (J : Fin m → Bool → 𝓢(ReferenceSamplingPlane, ℂ)) (j : ℕ) (hj : j ≤ jointStop w)
    (hreg : ScalarHistoryRegularity w g
      (packet9BareProfileFourier J (packet9InitialDensity w.D g)) (jointStop w))
    (n : ℕ) (v : Fin n → Fin m → ℂ) :
    iteratedFDeriv ℂ n (packet9PreparedShellCoordinates w g
      (packet9BareProfileFourier J (packet9InitialDensity w.D g)) j) 0 v ∅ = 0 := by
  let F := packet9BareProfileFourier J (packet9InitialDensity w.D g)
  let U := packet9PreparedShellCoordinates w g F j
  let X := fun t : Fin m → ℂ => scalarPart (W w g F j t)
  let A : (Fin m → ℂ) →L[ℂ] (Fin m → PilotEntry w → ℂ) :=
    ContinuousLinearMap.pi fun i => ContinuousLinearMap.pi fun _ => ContinuousLinearMap.proj i
  have ha (t : Fin m → ℂ) : A t = fun i _ => t i := rfl
  have hcoords := packet9PilotAmplitudeHistory_algCoordsAnalytic w g J hreg j hj
  have hX : ContinuousAt X 0 := by
    have h := (hcoords ∅).comp_of_eq (A.analyticAt 0) A.map_zero
    have hx : X = (fun a => scalarPart (packet9PilotAmplitudeHistory w g J a j)) ∘ A := by
      funext t
      simp only [X, Function.comp_apply, ha, packet9PilotAmplitudeHistory_allModes_eq_W, F]
    exact hx.symm ▸ h.continuousAt
  have hne : ∀ᶠ t in 𝓝 (0 : Fin m → ℂ), X t ≠ 0 :=
    hX.eventually_ne (hreg.2.2.2.2.1 j hj)
  have hz : (fun t => U t ∅) =ᶠ[𝓝 (0 : Fin m → ℂ)] fun _ => 0 := by
    filter_upwards [hne] with t ht
    have hV := scalarPart_logNormalized ht
    by_cases hr : j < jointStop w
    · change scalarPart (if j < jointStop w then _ else logNormalized (W w g F j t)) = 0
      rw [ite_eq_left hr]
      exact gmt20NativeShellInput_scalarPart_eq_zero_of_scalarPart_eq_zero _ _ _ _ _ hV
    · change scalarPart (if j < jointStop w then _ else logNormalized (W w g F j t)) = 0
      rw [ite_eq_right hr]
      exact hV
  let Q : (Finset (Fin (4 * irDim (packet7InitialRadius w.D) w.L)) → ℂ) →L[ℂ] ℂ :=
    ContinuousLinearMap.proj ∅
  have hU : ContDiffAt ℂ n U 0 := (preparedCoordinates_analytic w g J j hj hreg).contDiffAt
  have hproj := congrArg (fun D => D v) (Q.iteratedFDeriv_comp_left hU le_rfl)
  have hzero := (hz.iteratedFDeriv ℂ n).eq_of_nhds
  change iteratedFDeriv ℂ n U 0 v ∅ = 0
  rw [← show iteratedFDeriv ℂ n (fun t => U t ∅) 0 v = iteratedFDeriv ℂ n U 0 v ∅ from hproj,
    hzero]
  by_cases hn : n = 0
  · subst n
    simp
  · rw [iteratedFDeriv_const_of_ne hn]
    rfl

end
end TiltedIsing.Impl.RG.Weak51.FiniteWindow
