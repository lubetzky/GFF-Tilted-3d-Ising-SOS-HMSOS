-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.FiniteWindowMarkedModeBlocks
public import TiltedIsing.Impl.RG.WardInputs
public import TiltedIsing.Impl.Reference.C3WardLabelledWeight
import all TiltedIsing.Impl.RG.FiniteWindowMarkedModeBlocks
import all TiltedIsing.Impl.RG.FiniteWindowModeSum
import all TiltedIsing.Impl.RG.FiniteWindowShellReadout
import TiltedIsing.Impl.RG.SelectedFiniteWindowCalibratedExteriorProbe
import TiltedIsing.Impl.RG.ReferenceTerminalTailAdapted
import TiltedIsing.Impl.RG.ReferenceRunFourSource

/-! # Calibrating each ordered transfer block against a flat probe -/

public section

open scoped SchwartzMap BigOperators

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun

open TiltedIsing.Impl.Reference Packet7R1 GMT20Parameters TwoBlock

/-- Each ordered source slot contributes its own normalized periodized Fourier coefficient.
The flat probe carries one period through the profile and one through the amplitude, as in
the signed sector reads. The transfer and chirality cuts apply to the same UV entries. -/
theorem packet9MarkedModeBlock_mixedDerivative_eq_flatProbe
    (w : Window) (g : ℝ) {m : ℕ} (J : Fin m → Bool → 𝓢(ReferenceSamplingPlane, ℂ))
    (B : 𝓢(ReferenceSamplingPlane, ℂ)) (j : ℕ) (χ : Fin m → Bool) (q : Fin m → ℤ × ℤ)
    (hB : ∀ e : PilotEntry w, packet8ProfileFourier B ((packet7C3Parameters w.D).chart
      (packet7C3WardPeriodicMode w.L (e.2.1.val - e.1.val))) = 1) :
    let K : Fin m → Bool → 𝓢(ReferenceSamplingPlane, ℂ) := fun _ _ => (w.L : ℂ) • B
    let cut (i : Fin m) (e : PilotEntry w) :=
      decide (e.2.2 = 1) = χ i ∧ e.2.1.val - e.1.val = q i
    let F (i : Fin m) := packet7C3WardPeriodizedFourier w.D w.L (packet8ProfileFourier (J i (χ i))) (q i)
    ScalarHistoryRegularity w g (packet9BareProfileFourier K
      (packet9InitialDensity w.D g)) (jointStop w) →
    gmt20MixedDerivative (fun t => packet9PilotAmplitudeShell w g J j
      (fun i e => if cut i e then t i else 0)) =
      (∏ i, F i) * gmt20MixedDerivative (fun t => packet9PilotAmplitudeShell w g K j
        (fun i e => if cut i e then t i * (w.L : ℂ) else 0)) := by
  classical
  intro K cut F hreg
  let P := packet7C3Parameters w.D
  let p (k : ℤ × ℤ) := P.chart (packet7C3WardPeriodicMode w.L k)
  let tr (e : PilotEntry w) := e.2.1.val - e.1.val
  let a (i : Fin m) (e : PilotEntry w) :=
    (w.L : ℂ)⁻¹ * packet8ProfileFourier (J i (decide (e.2.2 = 1))) (p (tr e))
  have hL : (w.L : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr w.pos.ne'
  have hSamples (i : Fin m) (e : PilotEntry w) :
      packet9AdaptedSpatialFourierAt w.D w.L J i e.2.2 e.1.val e.2.1.val =
        a i e * packet9AdaptedSpatialFourierAt w.D w.L K i e.2.2 e.1.val e.2.1.val := by
    have hMom : P.modeMomentum w.L e.2.1.val - P.modeMomentum w.L e.1.val = p (tr e) := by
      rw [packet9_modeMomentum_sub]
      rfl
    rw [packet9AdaptedSpatialFourierAt_eq_bare w.D w.pos,
      packet9AdaptedSpatialFourierAt_eq_bare w.D w.pos, hMom]
    change packet8ProfileBase (J i _) (fun _ => 1) e.2.2 (p (tr e)) =
      a i e * packet8ProfileBase ((w.L : ℂ) • B) (fun _ => 1) e.2.2 (p (tr e))
    rw [packet8ProfileBase_smul]
    have hFlat : packet8ProfileBase B (fun _ => 1) e.2.2 (p (tr e)) = 1 := by
      simpa only [packet8ProfileBase, packet8ProfileFourier, inv_one, one_mul] using hB e
    rw [hFlat, mul_one]
    simp only [a, packet8ProfileBase, packet8ProfileFourier, inv_one, one_mul]
    field_simp
  let b (i : Fin m) (e : PilotEntry w) : ℂ := if cut i e then (w.L : ℂ) else 0
  let L := modeAmplitudeAllLinearMap b
  let L' := modeAmplitudeAllLinearMap (fun i e => F i * b i e)
  let f := packet9PilotAmplitudeShell w g K j
  have hEq (t : Fin m → ℂ) (i : Fin m) (e : PilotEntry w) :
      (if cut i e then t i else 0) * a i e = L' t i e := by
    by_cases he : cut i e
    · change decide (e.2.2 = 1) = χ i ∧ tr e = q i at he
      change (if cut i e then t i else 0) * a i e = t i * (F i * b i e)
      simp only [show cut i e from he, ite_true, a, b, he.1, he.2, F, packet7C3WardPeriodizedFourier, p, P]
      field_simp
    · simp [L', modeAmplitudeAllLinearMap, b, he]
  have hBlock : (fun t => packet9PilotAmplitudeShell w g J j
      (fun i e => if cut i e then t i else 0)) = fun t => f (L' t) := by
    funext t
    have hz : (fun i e => (0 : Fin m → PilotEntry w → ℂ) i e * a i e) = 0 := by
      funext i e
      exact zero_mul _
    simp only [f, packet9PilotAmplitudeShell,
      packet9PilotAmplitudeHistory_eq_of_profileSamples w g J K a _ hSamples, hEq, hz]
  have hProbe : (fun t => packet9PilotAmplitudeShell w g K j
      (fun i e => if cut i e then t i * (w.L : ℂ) else 0)) = fun t => f (L t) := by
    funext t
    congr 1
    funext i e
    change (if cut i e then t i * (w.L : ℂ) else 0) = t i * b i e
    simp only [b, mul_ite, mul_zero]
  have hVec (i : Fin m) : L' (Pi.single i 1) = F i • L (Pi.single i 1) := by
    ext l e
    by_cases h : l = i
    · subst l
      simp [L, L', modeAmplitudeAllLinearMap]
    · simp [L, L', modeAmplitudeAllLinearMap, Pi.single_eq_of_ne h]
  have hf : AnalyticAt ℂ f 0 := packet9PilotAmplitudeShell_analyticAt_of_regular w g K hreg j
  rw [hBlock, hProbe, markedMixedDerivative_comp_linear L' f hf,
    markedMixedDerivative_comp_linear L f hf]
  simp only [hVec, ContinuousMultilinearMap.map_smul_univ, smul_eq_mul]

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun
