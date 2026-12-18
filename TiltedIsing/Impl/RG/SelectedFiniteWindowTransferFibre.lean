-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.FiniteWindowTwoSourceSignedDictionary
public import TiltedIsing.Impl.RG.FiniteWindowTwoRunFiniteReference
import TiltedIsing.Impl.RG.FiniteWindowHistoryMarksProof
import Mathlib.Analysis.Analytic.IteratedFDeriv
import Mathlib.Tactic

/-! # The signed finite-window exterior sum at one ordered transfer -/

public section

open scoped SchwartzMap

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun

open TiltedIsing.Impl.Reference TiltedIsing.Impl.Reference.GMT20Parameters

private theorem mixedDerivative_scaleSlots {m : ℕ} (f : (Fin m → ℂ) → ℂ)
    (a : Fin m → ℂ) (hf : AnalyticAt ℂ f 0) :
    gmt20MixedDerivative (fun t => f (fun i => t i * a i)) =
      (∏ i, a i) * gmt20MixedDerivative f := by
  classical
  let L : (Fin m → ℂ) →L[ℂ] (Fin m → ℂ) :=
    ContinuousLinearMap.pi fun i => a i • ContinuousLinearMap.proj i
  have hL (i : Fin m) : L (Pi.single i 1) = a i • (Pi.single i 1 : Fin m → ℂ) := by
    ext k
    by_cases h : k = i
    · subst k
      simp [L]
    · simp [L, Pi.single_eq_of_ne h]
  have hcomp : (fun t => f (fun i => t i * a i)) = f ∘ L := by
    funext t
    congr 1
    funext i
    simp [L, mul_comm]
  obtain ⟨p, hp⟩ := hf
  have hp' : HasFPowerSeriesAt f p (L 0) := by simpa only [map_zero] using hp
  obtain ⟨_, hc⟩ := hp'.compContinuousLinearMap
  obtain ⟨_, hb⟩ := hp
  rw [hcomp, gmt20MixedDerivative, hc.iteratedFDeriv_eq_sum_of_completeSpace]
  rw [gmt20MixedDerivative, hb.iteratedFDeriv_eq_sum_of_completeSpace, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro σ _
  change (p m) (fun i => L (Pi.single (σ i) 1)) = _
  simp_rw [hL]
  have hs := (p m).toMultilinearMap.map_smul_univ (fun i => a (σ i))
    (fun i => Pi.single (σ i) (1 : ℂ))
  rw [show (∏ i, a (σ i)) = ∏ i, a i from Equiv.prod_comp σ a, smul_eq_mul] at hs
  exact hs

/-- Selecting a transfer in the second source's mode amplitudes extracts
exactly its signed finite exterior fibre. This uses the same history for
both calibrated sources, including the one-block subtraction. -/
theorem packet8_finiteWindowTwoSource_transferFibre_of_regular
    (w : Window) (g : ℝ) (J : Fin 2 → Bool → 𝓢(ReferenceSamplingPlane, ℂ))
    (j : ℕ) (hj : j < jointStop w) (q : ℤ × ℤ)
    (hreg : ScalarHistoryRegularity w g
      (packet9BareProfileFourier J (packet9InitialDensity w.D g)) (jointStop w)) :
    let transfer (e : PilotEntry w) : ℤ × ℤ := e.2.1.val - e.1.val
    let a (i : Fin 2) (e : PilotEntry w) : ℂ := if i = 0 ∨ transfer e = q then 1 else 0
    gmt20MixedDerivative (fun t => packet9PilotAmplitudeShell w g J j (fun i e => t i * a i e)) =
      ∑ r ∈ Finset.univ.filter (fun r : Fin 2 → PilotEntry w => transfer (r 1) = q),
        ∑ e, finiteExteriorTerm w g J r j e := by
  classical
  intro transfer a
  have hsum := gmt20MixedDerivative_modeAmplitude_sum (packet9PilotAmplitudeShell w g J j) a
    (packet9PilotAmplitudeShell_analyticAt_of_regular w g J hreg j)
  rw [hsum, Finset.sum_filter]
  refine Finset.sum_congr rfl fun r _ => ?_
  have hrow : (fun t : Fin 2 → ℂ =>
      packet9PilotAmplitudeShell w g J j (fun i e => if e = r i then t i * a i e else 0)) =
      fun t => entryShell w g J r j (fun i => t i * a i (r i)) := by
    funext t
    rw [← packet9PilotAmplitudeShell_onehot_eq_entryShell w g J r _ j]
    congr 1
    funext i e
    by_cases he : e = r i <;> simp [he]
  rw [hrow, mixedDerivative_scaleSlots _ _ ((packet9EntryShellReadout_of_scalarRegularity
    w g J j hreg).2.1 r), Fin.prod_univ_two]
  have hExterior : (∑ e, finiteExteriorTerm w g J r j e) =
      gmt20MixedDerivative (entryShell w g J r j) := by
    simpa only [tsum_fintype, finitePairValue] using
      (finiteExterior_hasSum_of_jets w g J r j hj.le hreg
        (packet9HistoryMarks_of_regular w g J r j hj.le)).tsum_eq
  rw [hExterior]
  by_cases hq : transfer (r 1) = q <;> simp [a, hq]

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun
