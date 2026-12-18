-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.SelectedFiniteWindowTransferFibre
import all TiltedIsing.Impl.RG.SelectedFiniteWindowTransferFibre
import TiltedIsing.Impl.RG.FiniteWindowHistoryMarksProof

/-! # Signed exterior amplitudes with transfer weights -/

public section

open scoped SchwartzMap

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun

open TiltedIsing.Impl.Reference TiltedIsing.Impl.Reference.GMT20Parameters

/-- Independent amplitude weights at the two labelled sources multiply
the actual signed exterior summands before any transfer restriction. -/
theorem packet8_finiteWindowTwoSource_weightedExterior_of_regular
    (w : Window) (g : ℝ) (J : Fin 2 → Bool → 𝓢(ReferenceSamplingPlane, ℂ))
    (j : ℕ) (hj : j < jointStop w)
    (hreg : ScalarHistoryRegularity w g
      (packet9BareProfileFourier J (packet9InitialDensity w.D g)) (jointStop w))
    (a : Fin 2 → PilotEntry w → ℂ) :
    gmt20MixedDerivative (fun t => packet9PilotAmplitudeShell w g J j (fun i e => t i * a i e)) =
      ∑ r : Fin 2 → PilotEntry w, (a 0 (r 0) * a 1 (r 1)) *
        ∑ e, finiteExteriorTerm w g J r j e := by
  classical
  have hsum := gmt20MixedDerivative_modeAmplitude_sum (packet9PilotAmplitudeShell w g J j) a
    (packet9PilotAmplitudeShell_analyticAt_of_regular w g J hreg j)
  rw [hsum]
  refine Finset.sum_congr rfl fun r _ => ?_
  have hrow :
      (fun t : Fin 2 → ℂ =>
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

/-- A finite transfer weight in the second amplitude gives a weighted
sum of signed exterior fibres of a single calibrated history. -/
theorem packet8_finiteWindowTwoSource_weightedTransferFibre_of_regular
    (w : Window) (g : ℝ) (J : Fin 2 → Bool → 𝓢(ReferenceSamplingPlane, ℂ))
    (j : ℕ) (hj : j < jointStop w)
    (hreg : ScalarHistoryRegularity w g
      (packet9BareProfileFourier J (packet9InitialDensity w.D g)) (jointStop w))
    (S : Finset (ℤ × ℤ)) (weight : ℤ × ℤ → ℂ) :
    let tr (e : PilotEntry w) : ℤ × ℤ := e.2.1.val - e.1.val
    let a (i : Fin 2) (e : PilotEntry w) : ℂ :=
      if i = 0 then 1 else ∑ q ∈ S, if tr e = -q then weight q else 0
    gmt20MixedDerivative (fun t => packet9PilotAmplitudeShell w g J j (fun i e => t i * a i e)) =
      ∑ q ∈ S, weight q *
        ∑ r ∈ Finset.univ.filter (fun r : Fin 2 → PilotEntry w => tr (r 1) = -q),
          ∑ e, finiteExteriorTerm w g J r j e := by
  classical
  intro tr a
  rw [packet8_finiteWindowTwoSource_weightedExterior_of_regular w g J j hj hreg a]
  let F (r : Fin 2 → PilotEntry w) := ∑ e, finiteExteriorTerm w g J r j e
  change ∑ r : Fin 2 → PilotEntry w, (a 0 (r 0) * a 1 (r 1)) * F r =
    ∑ q ∈ S, weight q * ∑ r ∈ Finset.univ.filter (fun r => tr (r 1) = -q), F r
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  simp only [a, ite_true, h10, ite_false, one_mul, Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro q _
  rw [Finset.sum_filter, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro r _
  split <;> simp_all

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun
