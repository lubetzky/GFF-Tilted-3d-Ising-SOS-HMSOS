-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.FiniteWindowHistoryMarks
public import TiltedIsing.Impl.RG.FiniteWindowTwoVertexJetProof
public import TiltedIsing.Impl.RG.FiniteWindowTwoVertexHistoryParity
public import TiltedIsing.Impl.RG.FiniteWindowTelescopeAlgebra
import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumBasedReadout
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Tactic

/-! # Same-history two-source marks from the sourced finite run

The history-specific chain rule combines the center-valued exponential calculation with the
actual recursive shell input and the terminal integration. The source rows retain both ordered
slots, including repetitions (§5.7.1 [`sec:sharp-source-flow`]). -/

@[expose] public section

open Filter TiltedIsing.Impl.Reference TiltedIsing.Impl.Reference.TwoBlock
open TiltedIsing.Impl.Reference.GMT20Parameters
open TiltedIsing.Impl.RG
open scoped SchwartzMap Topology

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow

noncomputable section

private theorem packet9SourceDirectionalTwo_eq_mixed {f : (Fin 2 → ℂ) → ℂ}
    (hf : AnalyticAt ℂ f 0) :
    TiltedIsing.Impl.RG.sourceDirectionalDerivative
        [Pi.single 0 (1 : ℂ), Pi.single 1 (1 : ℂ)] f 0 = gmt20MixedDerivative f := by
  let v : Fin 2 → (Fin 2 → ℂ) := fun i => Pi.single i (1 : ℂ)
  let eval : ((Fin 2 → ℂ) →L[ℂ] ℂ) →L[ℂ] ℂ := ContinuousLinearMap.apply ℂ ℂ (v 1)
  have hf2 : ContDiffAt ℂ 2 f 0 := hf.contDiffAt
  have hderiv : ContDiffAt ℂ 1 (fderiv ℂ f) 0 :=
    hf2.fderiv_right (m := 1) (by norm_num)
  have heval : HasFDerivAt eval eval (fderiv ℂ f 0) := eval.hasFDerivAt
  have hcomp := HasFDerivAt.comp 0 heval
    (hderiv.differentiableAt (by norm_num)).hasFDerivAt
  change fderiv ℂ (fun x => fderiv ℂ f x (v 1)) 0 (v 0) =
    iteratedFDeriv ℂ 2 f 0 v
  simpa [eval, v, Function.comp_def, iteratedFDeriv_two_apply] using
    congrArg (fun L : (Fin 2 → ℂ) →L[ℂ] ℂ => L (v 0)) hcomp.fderiv

private theorem packet9CenteredLog_mixedDerivative {f : (Fin 2 → ℂ) → ℂ}
    (hf : AnalyticAt ℂ f 0)
    (hlog : AnalyticAt ℂ (fun t => Complex.log (f t / f 0)) 0) (h0 : f 0 ≠ 0) :
    gmt20MixedDerivative (fun t => Complex.log (f t / f 0)) =
      gmt20MixedDerivative f / f 0 -
        (fderiv ℂ f 0 (Pi.single 0 1) * fderiv ℂ f 0 (Pi.single 1 1)) / (f 0) ^ 2 := by
  let v : Fin 2 → (Fin 2 → ℂ) := fun i => Pi.single i (1 : ℂ)
  have hdirLog := packet9SourceDirectionalTwo_eq_mixed
    (f := fun t => Complex.log (f t / f 0)) hlog
  have hdirF := packet9SourceDirectionalTwo_eq_mixed (f := f) hf
  have hformula := TiltedIsing.Impl.RG.Packet3.vacuumPlanar_basedLog_directional_two_of_analyticAt
    hf h0 (v 0) (v 1)
  calc
    gmt20MixedDerivative (fun t => Complex.log (f t / f 0)) =
        TiltedIsing.Impl.RG.sourceDirectionalDerivative
          [v 0, v 1] (fun t => Complex.log (f t / f 0)) 0 := hdirLog.symm
    _ = TiltedIsing.Impl.RG.sourceDirectionalDerivative [v 0, v 1] f 0 / f 0 -
          (TiltedIsing.Impl.RG.sourceDirectionalDerivative [v 0] f 0 *
            TiltedIsing.Impl.RG.sourceDirectionalDerivative [v 1] f 0) / (f 0) ^ 2 := hformula
    _ = gmt20MixedDerivative f / f 0 -
          (fderiv ℂ f 0 (Pi.single 0 1) * fderiv ℂ f 0 (Pi.single 1 1)) / (f 0) ^ 2 := by
        dsimp [v]
        rw [← hdirF]
        simp [TiltedIsing.Impl.RG.sourceDirectionalDerivative]

/-- The selected two-entry row satisfies the complete integrated jet identity on the same finite
regularity domain used by the scalar telescope. -/
theorem packet9HistoryMarks_of_regular (w : Window) (g : ℝ)
    (J : Fin 2 → Bool → 𝓢(ReferenceSamplingPlane, ℂ))
    (r : Fin 2 → PilotEntry w) (j : ℕ) (hj : j ≤ jointStop w) :
    Packet9SameHistoryTwoVertexJetFormula_of_scalarRegularity w g J r j hj := by
  classical
  let P := packet7C3Parameters w.D
  let c := packet7InitialRadius w.D
  let H := jointStop w
  let z := zAt w g j
  let A := entryHistory w g J r
  let U := fun t => if j < H then gmt20NativeShellInput P c w.L z
      (logNormalized (A t j)) else logNormalized (A t j)
  let C := if j < H then P.shellCovariance c w.L j z else low w H
  let Y := fun t => if j < H then A t (j + 1) else integrate C (U t)
  let b := basis (irDim c w.L)
  let u := fun s t => b.coord s (U t)
  let D := fun i : Fin 2 =>
    ∑ s, (fderiv ℂ (u s) 0 (Pi.single i 1)) • b s
  let M := ∑ s, gmt20MixedDerivative (u s) • b s
  let V := packet7C3IntegrateMarks C (U 0) (D 0, D 1, M)
  change ScalarHistoryRegularity w g
      (packet9BareProfileFourier J (packet9InitialDensity w.D g)) H →
    (∀ s, gmt20MixedDerivative (fun t => b.coord s (Y t)) = b.coord s V.mixed) ∧
      gmt20MixedDerivative (entryShell w g J r j) =
        scalarPart V.mixedLog - (if j < H then scalarPart M else 0)
  intro hreg
  have hAanalytic := packet9EntryHistory_algCoordsAnalytic_of_regular
    w g J r j hreg hj
  have hA0 : A 0 j = W w g
      (packet9BareProfileFourier J (packet9InitialDensity w.D g)) j 0 := by
    have hentry := packet9PilotAmplitudeHistory_onehot_eq_entryHistory w g J r
      (fun _ => 0) j
    have hzero : (fun i : Fin 2 => fun e : PilotEntry w =>
        if e = r i then (0 : ℂ) else 0) = (fun i e => (0 : ℂ)) := by
      funext i e
      simp
    rw [hzero] at hentry
    have hall := packet9PilotAmplitudeHistory_allModes_eq_W w g J j
      (fun _ : Fin 2 => (0 : ℂ))
    have hzero' : (fun _ : Fin 2 => (0 : ℂ)) = (0 : Fin 2 → ℂ) := by
      funext i
      simp
    calc
      A 0 j = packet9PilotAmplitudeHistory w g J (fun i e => (0 : ℂ)) j := hentry.symm
      _ = packet9PilotAmplitudeHistory w g J (fun i _ => (0 : ℂ)) j := rfl
      _ = W w g (packet9BareProfileFourier J (packet9InitialDensity w.D g)) j 0 := by
        simpa [hzero'] using hall
  have hA0ne : scalarPart (A 0 j) ≠ 0 := by
    rw [hA0]
    exact hreg.2.2.2.2.1 j hj
  have hAnear : ∀ᶠ t : Fin 2 → ℂ in 𝓝 0, scalarPart (A t j) ≠ 0 := by
    have hs : AnalyticAt ℂ (fun t : Fin 2 → ℂ => scalarPart (A t j)) 0 := by
      change AnalyticAt ℂ (fun t => b.coord ∅ (A t j)) 0
      exact hAanalytic ∅
    exact hs.continuousAt.eventually_ne hA0ne
  have hlogFree : ∀ᶠ t : Fin 2 → ℂ in 𝓝 0,
      scalarPart (logNormalized (A t j)) = 0 := by
    filter_upwards [hAnear] with t ht
    exact scalarPart_logNormalized ht
  have hUanalytic : Packet9FiniteWindowAlgCoordsAnalytic U 0 := by
    by_cases hlt : j < H
    · have h := packet9EntryHistoryShellInput_algCoordsAnalytic_of_regular
        w g J r j hreg hj
      simpa [U, P, c, H, z, A, hlt] using h
    · have h := packet9EntryHistoryLogNormalized_algCoordsAnalytic_of_regular
        w g J r j hreg hj
      simpa [U, P, c, H, z, A, hlt] using h
  have hUeven : ∀ t : Fin 2 → ℂ, Packet9ReferenceEven (U t) := by
    intro t
    by_cases hlt : j < H
    · have hprev := packet9EntryHistory_even w g J r t j
      have hlog : Packet9ReferenceEven (logNormalized (A t j)) := by
        have hprev' : Packet9ReferenceEven (A t j) := by simpa [A] using hprev
        unfold Packet9ReferenceEven at hprev' ⊢
        simp only [logNormalized, map_sum, map_smul, map_pow, map_sub, map_one, hprev']
      simpa [U, P, c, H, z, A, hlt] using
        packet9ReferenceShellInput_even w.D w.L z hlog
    · have hprev := packet9EntryHistory_even w g J r t j
      have hlog : Packet9ReferenceEven (logNormalized (A t j)) := by
        have hprev' : Packet9ReferenceEven (A t j) := by simpa [A] using hprev
        unfold Packet9ReferenceEven at hprev' ⊢
        simp only [logNormalized, map_sum, map_smul, map_pow, map_sub, map_one, hprev']
      simpa [U, P, c, H, z, A, hlt] using hlog
  have hUcenter : ∀ t, U t ∈ Subalgebra.center ℂ (Alg (irDim c w.L)) := by
    intro t
    rw [Subalgebra.mem_center_iff]
    intro X
    exact (hUeven t).commute X |>.eq.symm
  have hUscalarFree : ∀ᶠ t : Fin 2 → ℂ in 𝓝 0, scalarPart (U t) = 0 := by
    by_cases hlt : j < H
    · filter_upwards [hlogFree] with t ht
      simpa [U, P, c, H, z, A, hlt] using
        gmt20NativeShellInput_scalarPart_eq_zero_of_scalarPart_eq_zero
          P c w.L z (logNormalized (A t j)) ht
    · filter_upwards [hlogFree] with t ht
      simpa [U, P, c, H, z, A, hlt] using ht
  have hIntegrated : packet9FiniteWindowJets C U (fun t => integrate C (U t)) :=
    packet9FiniteWindowJets_of_center C U hUanalytic hUcenter hUscalarFree
  have hY : Y = fun t => integrate C (U t) :=
    packet9HistoryOutput_eq_integrate w g J r j hj
  have hhistoryJets := packet9HistoryMarks_of_integratedJets
    w g J r j hj hIntegrated
  change packet9FiniteWindowJets C U Y at hhistoryJets
  dsimp [packet9FiniteWindowJets] at hhistoryJets
  have hYanalytic : Packet9FiniteWindowAlgCoordsAnalytic Y 0 := by
    rw [hY]
    exact packet9FiniteWindowIntegrate_algCoordsAnalytic C U hUanalytic
  let f : (Fin 2 → ℂ) → ℂ := fun t => scalarPart (Y t)
  have hf : AnalyticAt ℂ f 0 := by
    change AnalyticAt ℂ (fun t => b.coord ∅ (Y t)) 0
    exact hYanalytic ∅
  have hZ : scalarPart V.ordinary ≠ 0 := by
    simpa [P, c, H, z, A, U, C, b, u, D, M, V, packet7C3IntegrateMarks] using
      packet9TwoVertexIntegratedMarks_ordinary_ne_zero_of_regular w g J r j hj hreg
  have hf0 : f 0 = scalarPart V.ordinary := by
    change scalarPart (Y 0) = scalarPart V.ordinary
    rw [hY]
    rfl
  have hf0ne : f 0 ≠ 0 := by rw [hf0]; exact hZ
  have hlogAnalytic : AnalyticAt ℂ (logRatio Y) 0 := by
    change AnalyticAt ℂ (fun t => Complex.log (scalarPart (Y t) / scalarPart (Y 0))) 0
    exact packet9FiniteWindowLogRatio_analyticAt_of_coords Y 0 hYanalytic hf0ne
  have hUscalarAnalytic : AnalyticAt ℂ (fun t => scalarPart (U t)) 0 := by
    change AnalyticAt ℂ (fun t => b.coord ∅ (U t)) 0
    exact hUanalytic ∅
  have hsubDerivative :
      gmt20MixedDerivative (fun t => logRatio Y t - scalarPart (U t)) =
        gmt20MixedDerivative (logRatio Y) -
          gmt20MixedDerivative (fun t => scalarPart (U t)) := by
    unfold gmt20MixedDerivative
    change iteratedFDeriv ℂ 2 (logRatio Y - (fun t => scalarPart (U t))) 0
        (fun i : Fin 2 => Pi.single i (1 : ℂ)) = _
    rw [iteratedFDeriv_sub_apply hlogAnalytic.contDiffAt hUscalarAnalytic.contDiffAt]
    rfl
  have hlogDerivative :
      gmt20MixedDerivative (logRatio Y) =
        gmt20MixedDerivative f / f 0 -
          (fderiv ℂ f 0 (Pi.single 0 1) * fderiv ℂ f 0 (Pi.single 1 1)) / (f 0) ^ 2 := by
    change gmt20MixedDerivative (fun t => Complex.log (f t / f 0)) = _
    exact packet9CenteredLog_mixedDerivative hf hlogAnalytic hf0ne
  have hfirst0 : fderiv ℂ f 0 (Pi.single 0 1) = scalarPart V.left := by
    change fderiv ℂ (fun t => b.coord ∅ (Y t)) 0 (Pi.single 0 1) = b.coord ∅ V.left
    simpa [b, u, D, M, V] using (hhistoryJets ∅).1
  have hfirst1 : fderiv ℂ f 0 (Pi.single 1 1) = scalarPart V.right := by
    change fderiv ℂ (fun t => b.coord ∅ (Y t)) 0 (Pi.single 1 1) = b.coord ∅ V.right
    simpa [b, u, D, M, V] using (hhistoryJets ∅).2.1
  have hmixed : gmt20MixedDerivative f = scalarPart V.mixed := by
    change gmt20MixedDerivative (fun t => b.coord ∅ (Y t)) = b.coord ∅ V.mixed
    simpa [b, u, D, M, V] using (hhistoryJets ∅).2.2
  have hlogV : gmt20MixedDerivative (logRatio Y) = scalarPart V.mixedLog := by
    have hformula := hlogDerivative
    rw [hmixed, hfirst0, hfirst1, hf0] at hformula
    have hmarked := Packet7C3MarkedWeight.scalarPart_mixedLog V hZ
    calc
      gmt20MixedDerivative (logRatio Y) =
          scalarPart V.mixed / scalarPart V.ordinary -
            (scalarPart V.left * scalarPart V.right) / (scalarPart V.ordinary) ^ 2 := hformula
      _ = scalarPart V.mixedLog := by
        rw [hmarked]
        field_simp [hZ]
  have hMscalar : gmt20MixedDerivative (fun t => scalarPart (U t)) = scalarPart M := by
    have h := (packet9TwoVertexJetData_coordinate U).2 ∅
    simpa [scalarPart, b, u, M] using h.symm
  by_cases hlt : j < H
  · have hYstep : Y = fun t => A t (j + 1) := by
      funext t
      simp [Y, hlt]
    have hentry : entryShell w g J r j = fun t => logRatio Y t - scalarPart (U t) := by
      funext t
      simp [entryShell, hlt, hYstep, U, P, c, H, z, A, logRatio]
    constructor
    · intro s
      simpa [b, u, D, M, V] using (hhistoryJets s).2.2
    · have hderiv := congrArg gmt20MixedDerivative hentry
      rw [hsubDerivative] at hderiv
      calc
        gmt20MixedDerivative (entryShell w g J r j) =
            gmt20MixedDerivative (logRatio Y) -
              gmt20MixedDerivative (fun t => scalarPart (U t)) := hderiv
        _ = scalarPart V.mixedLog - (if j < H then scalarPart M else 0) := by
          rw [hlogV, hMscalar]
          simp [hlt]
  · have hjeq : j = H := by omega
    have hentry : entryShell w g J r j = logRatio Y := by
      funext t
      simp [entryShell, hjeq, Y, U, C, H, A, c, logRatio]
    constructor
    · intro s
      simpa [b, u, D, M, V] using (hhistoryJets s).2.2
    · have hderiv := congrArg gmt20MixedDerivative hentry
      rw [hlogV] at hderiv
      simpa [hlt] using hderiv

end
end TiltedIsing.Impl.RG.Weak51.FiniteWindow
