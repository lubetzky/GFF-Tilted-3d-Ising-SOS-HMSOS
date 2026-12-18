-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.FiniteWindowShellReadout
public import TiltedIsing.Impl.RG.FiniteWindowTelescopeStep
import all TiltedIsing.Impl.RG.FiniteWindowShellReadout
import Mathlib.Tactic

/-! # Finite-window shell readout under the slim telescope regularity

Sibling of `packet9EntryShellReadout_of_scalarRegularity`
(`FiniteWindowShellReadout.lean`): the proofs there read only the vacuum clause
(`hreg.2.2.2.2.1`) and the terminal clause, both fields of `Packet9TelescopeRegularity`
(`FiniteWindowTelescopeStep.lean`). The proofs below are those proofs with the
regularity hypothesis replaced. -/

@[expose] public section

open TiltedIsing.Impl.Reference TiltedIsing.Impl.Reference.TwoBlock
open TiltedIsing.Impl.Transfer TiltedIsing.Impl.Reference.GMT20Parameters
open scoped SchwartzMap

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow

noncomputable section

variable (w : Window) (g : ℝ) {m : ℕ}
  (J : Fin m → Bool → 𝓢(ReferenceSamplingPlane, ℂ))

private theorem packet9PilotAmplitudeVacuum_ne_zero_slim
    (hreg : Packet9TelescopeRegularity w g
      (packet9BareProfileFourier J (packet9InitialDensity w.D g)) (jointStop w))
    (j : ℕ) (hj : j ≤ jointStop w) :
    scalarPart (packet9PilotAmplitudeHistory w g J
      (0 : Fin m → PilotEntry w → ℂ) j) ≠ 0 := by
  rw [packet9PilotAmplitudeVacuum_eq_W w g J j]
  exact hreg.vacuum j hj

private theorem packet9PilotAmplitudeHistory_algCoordsAnalytic_slim
    (hreg : Packet9TelescopeRegularity w g
      (packet9BareProfileFourier J (packet9InitialDensity w.D g)) (jointStop w))
    (j : ℕ) (hj : j ≤ jointStop w) :
    Packet9FiniteWindowAlgCoordsAnalytic
      (fun A : Fin m → PilotEntry w → ℂ => packet9PilotAmplitudeHistory w g J A j) 0 := by
  induction j with
  | zero =>
      exact packet9PilotUVModeWeight_algCoordsAnalytic w g J (fun e => e)
  | succ j ih =>
      have hcoords := ih (by omega)
      have hvac := packet9PilotAmplitudeVacuum_ne_zero_slim w g J hreg j (by omega)
      have hlog := packet9PilotCoordsLogNormalized hcoords hvac
      let P := packet7C3Parameters w.D
      let c := packet7InitialRadius w.D
      let K := localQuadratic c w.L (fun _ => 0) (fun χ =>
        (zAt w g j * Complex.I * P.sqrtDisc,
          -zAt w g j * ((χ : ℤ) : ℂ) * P.sqrtDisc))
      have hsub := packet9PilotCoordsAdd hlog
        (packet9PilotCoordsConst (-K) (0 : Fin m → PilotEntry w → ℂ))
      have hinput := packet9PilotCoordsLinearMap
        (rescaleEven (1 + zAt w g j)⁻¹) hsub
      have hshellInput : Packet9FiniteWindowAlgCoordsAnalytic
          (fun A : Fin m → PilotEntry w → ℂ =>
            gmt20NativeShellInput P c w.L (zAt w g j)
              (logNormalized (packet9PilotAmplitudeHistory w g J A j))) 0 := by
        simpa [gmt20NativeShellInput, K, P, c, map_sub, sub_eq_add_neg] using hinput
      have hsubstitute := packet9PilotCoordsLinearMap
        (substitute.toLinearMap) hshellInput
      have hexp := packet9PilotCoordsExpTrunc hsubstitute
      have hwick := packet9PilotCoordsLinearMap
        (partialWick (P.shellCovariance c w.L j (zAt w g j))) hexp
      simpa [packet9PilotAmplitudeHistory, step, integrate, P, c] using hwick

private theorem packet9PilotAmplitudeTerminal_algCoordsAnalytic_slim
    (hreg : Packet9TelescopeRegularity w g
      (packet9BareProfileFourier J (packet9InitialDensity w.D g)) (jointStop w)) :
    Packet9FiniteWindowAlgCoordsAnalytic
      (fun A : Fin m → PilotEntry w → ℂ =>
        integrate (low w (jointStop w))
          (logNormalized (packet9PilotAmplitudeHistory w g J A (jointStop w)))) 0 := by
  have hcoords := packet9PilotAmplitudeHistory_algCoordsAnalytic_slim w g J hreg (jointStop w)
    (Nat.le_refl (jointStop w))
  have hvac := packet9PilotAmplitudeVacuum_ne_zero_slim w g J hreg (jointStop w)
    (Nat.le_refl (jointStop w))
  have hlog := packet9PilotCoordsLogNormalized hcoords hvac
  have hsub := packet9PilotCoordsLinearMap (substitute.toLinearMap) hlog
  have hexp := packet9PilotCoordsExpTrunc hsub
  exact packet9PilotCoordsLinearMap (partialWick (low w (jointStop w))) hexp



/-- Every labelled-mode shell has a joint analytic germ on the same vacuum domain as the 
history. The proof carries coordinate analyticity through the absorbed step and the terminal
integration, using the scalar vacuum guards from `Packet9TelescopeRegularity`. -/
theorem packet9PilotAmplitudeShell_analyticAt_of_regular_slim
    (hreg : Packet9TelescopeRegularity w g
      (packet9BareProfileFourier J (packet9InitialDensity w.D g)) (jointStop w))
    (j : ℕ) : AnalyticAt ℂ (packet9PilotAmplitudeShell w g J j) 0 := by
  classical
  by_cases hj : j < jointStop w
  · have hcoordsNext := packet9PilotAmplitudeHistory_algCoordsAnalytic_slim
      w g J hreg (j + 1) (by omega)
    have hvacNext := packet9PilotAmplitudeVacuum_ne_zero_slim w g J hreg (j + 1) (by omega)
    have hratio := packet9FiniteWindowLogRatio_analyticAt_of_coords
      (fun A : Fin m → PilotEntry w → ℂ => packet9PilotAmplitudeHistory w g J A (j + 1))
      (0 : Fin m → PilotEntry w → ℂ) hcoordsNext hvacNext
    have hcoordsPrev := packet9PilotAmplitudeHistory_algCoordsAnalytic_slim
      w g J hreg j (by omega)
    have hvacPrev := packet9PilotAmplitudeVacuum_ne_zero_slim w g J hreg j (by omega)
    have hinput := packet9PilotAmplitudeShellInput_algCoordsAnalytic w g J j
      hcoordsPrev hvacPrev
    have hscalar : AnalyticAt ℂ (fun A : Fin m → PilotEntry w → ℂ =>
        scalarPart (gmt20NativeShellInput (packet7C3Parameters w.D)
          (packet7InitialRadius w.D) w.L (zAt w g j)
          (logNormalized (packet9PilotAmplitudeHistory w g J A j)))) 0 := by
      change AnalyticAt ℂ (fun A => (basis (irDim (packet7InitialRadius w.D) w.L)).coord ∅
        (gmt20NativeShellInput (packet7C3Parameters w.D) (packet7InitialRadius w.D) w.L
          (zAt w g j) (logNormalized (packet9PilotAmplitudeHistory w g J A j)))) 0
      exact hinput ∅
    unfold packet9PilotAmplitudeShell
    simp only [if_pos hj]
    exact hratio.sub hscalar
  · by_cases hje : j = jointStop w
    ·
      have hcoords := packet9PilotAmplitudeTerminal_algCoordsAnalytic_slim w g J hreg
      have hterminalVac : scalarPart
          (integrate (low w (jointStop w))
            (logNormalized (packet9PilotAmplitudeHistory w g J
              (0 : Fin m → PilotEntry w → ℂ) (jointStop w)))) ≠ 0 := by
        rw [packet9PilotAmplitudeVacuum_eq_W w g J (jointStop w)]
        exact hreg.terminal
      have hratio := packet9FiniteWindowLogRatio_analyticAt_of_coords
        (fun A : Fin m → PilotEntry w → ℂ =>
          integrate (low w (jointStop w))
            (logNormalized (packet9PilotAmplitudeHistory w g J A (jointStop w))))
        (0 : Fin m → PilotEntry w → ℂ) hcoords hterminalVac
      unfold packet9PilotAmplitudeShell
      simp only [if_neg hj, if_pos hje]
      simpa only [hje] using hratio
    · unfold packet9PilotAmplitudeShell
      simp only [if_neg hj, if_neg hje]
      exact (analyticAt_const : AnalyticAt ℂ (fun _ : Fin m → PilotEntry w → ℂ => (0 : ℂ)) 0)


private theorem packet9PilotEntryShell_analyticAt_of_regular_slim
    (hreg : Packet9TelescopeRegularity w g
      (packet9BareProfileFourier J (packet9InitialDensity w.D g)) (jointStop w))
    (r : Fin m → PilotEntry w) (j : ℕ) :
    AnalyticAt ℂ (entryShell w g J r j) 0 := by
  let L := packet9PilotOnehotAmplitudeMap w r
  have hzero : L 0 = 0 := by
    ext i e
    by_cases h : e = r i <;> simp [L, packet9PilotOnehotAmplitudeMap, h]
  have hcomp : AnalyticAt ℂ
      (fun t : Fin m → ℂ => packet9PilotAmplitudeShell w g J j (L t)) 0 := by
    exact (packet9PilotAmplitudeShell_analyticAt_of_regular_slim w g J hreg j).comp_of_eq
      (L.analyticAt 0) (by simpa [hzero])
  have heq : (fun t : Fin m → ℂ =>
      packet9PilotAmplitudeShell w g J j
        (fun i e => if e = r i then t i else 0)) = entryShell w g J r j := by
    funext t
    exact packet9PilotAmplitudeShell_onehot_eq_entryShell w g J r t j
  rw [← heq]
  exact hcomp

/-- The exact shell equality at the rowwise readout boundary. The all-mode sum agrees with the
calibrated shell through every absorbed step and the terminal integration; joint analyticity
then licenses the finite multilinear decomposition into one-hot rows. -/
theorem packet9EntryShell_analyticAndSum_of_telescopeRegularity (j : ℕ)
    (hreg : Packet9TelescopeRegularity w g
      (packet9BareProfileFourier J (packet9InitialDensity w.D g)) (jointStop w)) :
    (∀ r : Fin m → PilotEntry w, AnalyticAt ℂ (entryShell w g J r j) 0) ∧
    comparisonShell w g (packet9BareProfileFourier J (packet9InitialDensity w.D g))
      (jointStop w) j =
      ∑ r : Fin m → PilotEntry w, gmt20MixedDerivative (entryShell w g J r j) := by
  classical
  refine ⟨?_, ?_⟩
  · intro r
    exact packet9PilotEntryShell_analyticAt_of_regular_slim w g J hreg r j
  · have hAmp := packet9PilotAmplitudeShell_analyticAt_of_regular_slim w g J hreg j
    have hsum := packet9PilotAmplitudeShell_mixedDerivative_eq_entryShell_sum
      w g J j hAmp
    by_cases hj : j < jointStop w
    · have hfun : (fun t : Fin m → ℂ =>
          packet9PilotAmplitudeShell w g J j (fun i _ => t i)) =
        shell w g (packet9BareProfileFourier J (packet9InitialDensity w.D g)) j := by
        funext t
        simpa [hj] using packet9PilotAmplitudeShell_allModes_eq_piecewise w g J j t
      have hderiv := congrArg gmt20MixedDerivative hfun
      calc
        comparisonShell w g (packet9BareProfileFourier J (packet9InitialDensity w.D g))
            (jointStop w) j =
          gmt20MixedDerivative
            (shell w g (packet9BareProfileFourier J (packet9InitialDensity w.D g)) j) := by
              simp [comparisonShell, hj]
        _ = ∑ r : Fin m → PilotEntry w,
            gmt20MixedDerivative (entryShell w g J r j) := by
              rw [← hderiv]
              exact hsum
    · by_cases hje : j = jointStop w
      · have hfun : (fun t : Fin m → ℂ =>
            packet9PilotAmplitudeShell w g J j (fun i _ => t i)) =
          terminal w g (packet9BareProfileFourier J (packet9InitialDensity w.D g))
            (jointStop w) := by
          funext t
          simpa [hj, hje] using packet9PilotAmplitudeShell_allModes_eq_piecewise w g J j t
        have hderiv := congrArg gmt20MixedDerivative hfun
        calc
          comparisonShell w g (packet9BareProfileFourier J (packet9InitialDensity w.D g))
              (jointStop w) j =
            gmt20MixedDerivative
              (terminal w g (packet9BareProfileFourier J (packet9InitialDensity w.D g))
                (jointStop w)) := by
                  simp [comparisonShell, hj, hje]
          _ = ∑ r : Fin m → PilotEntry w,
              gmt20MixedDerivative (entryShell w g J r j) := by
                rw [← hderiv]
                exact hsum
      · have hfun : (fun t : Fin m → ℂ =>
            packet9PilotAmplitudeShell w g J j (fun i _ => t i)) =
          (fun _ : Fin m → ℂ => (0 : ℂ)) := by
          funext t
          simpa [hj, hje] using packet9PilotAmplitudeShell_allModes_eq_piecewise w g J j t
        have hderiv := congrArg gmt20MixedDerivative hfun
        have hzero : ∑ r : Fin m → PilotEntry w,
            gmt20MixedDerivative (entryShell w g J r j) = 0 := by
          rw [← hsum, hderiv]
          simp [gmt20MixedDerivative]
        simp [comparisonShell, hj, hje, hzero]


end
end TiltedIsing.Impl.RG.Weak51.FiniteWindow

end
