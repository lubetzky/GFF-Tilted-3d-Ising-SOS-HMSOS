-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.FiniteWindowMarkedTestedShellRead
public import TiltedIsing.Impl.RG.FiniteWindowMarkedLogSummation
import all TiltedIsing.Impl.RG.ReferenceUVTorusBareFourier
import TiltedIsing.Impl.RG.FiniteWindowMarkedOccurrenceOrderSum
import TiltedIsing.Impl.RG.FiniteWindowMarkedVacuumLogSum
import TiltedIsing.Impl.RG.ReferenceUVTorusLiftQuotient
import TiltedIsing.Impl.RG.UVRemovedReferenceTorusInitialMarkAction

/-! # The ordered profile read from the individual connected orders -/

public section

open MeasureTheory Set TiltedIsing.Impl.Reference
open Packet7R1 GMT20Parameters TwoBlock
open scoped SchwartzMap ENNReal

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract

/-- A signed read at each connected order suffices for the full tested scalar shell
when the occurrence variations have a summable price and the ordinary vacuum logarithm
is absolutely summable. The same price justifies regrouping each conserving Fourier block. -/
theorem packet9MarkedWindowShell_read_hasSum_of_connectedOrderReads
    (w : Window) (g : ℝ) {m : ℕ} (hm : 0 < m)
    (J : Fin m → Bool → 𝓢(ReferenceSamplingPlane, ℂ)) (anchor : Fin m)
    (j : ℕ) (hj : j < jointStop w) (B : 𝓢(ReferenceSamplingPlane, ℂ))
    (hB : ∀ e : PilotEntry w, packet8ProfileFourier B ((packet7C3Parameters w.D).chart
      (packet7C3WardPeriodicMode w.L (e.2.1.val - e.1.val))) = 1)
    (hreg : ScalarHistoryRegularity w g
      (packet9BareProfileFourier J (packet9InitialDensity w.D g)) (jointStop w))
    (hModes : irModes (packet7InitialRadius w.D) w.L ⊆ irModes (gmt20NativeUVRadius w.M) w.L)
    (U : (Fin m → Bool) → SelectedPlaneWords) (S : Finset (ℤ × ℤ))
    (price : Packet9MarkedOccurrence m → ℝ≥0∞) (hPrice : (∑' o, price o) ≠ ⊤) :
    let c := packet7InitialRadius w.D
    let P := packet7C3Parameters w.D
    let z := zAt w g j
    let T := c / 2 * w.L
    let K : Fin m → Bool → 𝓢(ReferenceSamplingPlane, ℂ) := fun _ _ => (w.L : ℂ) • B
    let X₀ := substitute (gmt20NativeShellInput P c w.L z
      (logNormalized (packet9PilotAmplitudeHistory w g
        (Fin.elim0 : Fin 0 → Bool → 𝓢(ReferenceSamplingPlane, ℂ)) 0 j)))
    let row (o : Packet9MarkedOccurrence m) :=
      packet9MarkedPeriodOccurrence w.D anchor j (fun _ => z) w.L (U o.1) o
    let a (χ : Fin m → Bool) (q : Fin m → ℤ × ℤ) (i : Fin m) (e : PilotEntry w) :=
      if decide (e.2.2 = 1) = χ i ∧ e.2.1.val - e.1.val = q i then (w.L : ℂ) else 0
    let phase (q : Fin m → ℤ × ℤ) (x : Pos 0 m) :=
      ∏ i, referenceUV_densityPhase T (-q i)
        (referenceUV_relativeTorusPositions T (.inr anchor) x (.inr i))
    ScalarHistoryRegularity w g (packet9BareProfileFourier K
      (packet9InitialDensity w.D g)) (jointStop w) →
    (∀ e : PilotEntry w, e.2.1.val - e.1.val ∈ S) →
    (∀ i χ q, q ∉ S → packet7C3WardPeriodizedFourier w.D w.L (packet8ProfileFourier (J i χ)) q = 0) →
    (∀ o, (row o).variation univ ≤ price o) →
    Summable (fun n => ‖scalarPart (stepLogCoefficient (P.shellCovariance c w.L j z) X₀ n)‖) →
    (∀ (χ : Fin m → Bool) (q : Fin m → ℤ × ℤ), (∀ i, q i ∈ S) → ∑ i, q i = 0 → ∀ r : ℕ,
      HasSum (fun o : {o : Packet9MarkedOccurrence m // o.2.2.1.r = r} =>
        if o.val.1 = χ ∧ o.val.2.1 = packet9MarkedChiralityColour ∘ o.val.1 then
          (T : ℂ)^2 * ∫ᵛ x, phase q x ∂[ContinuousLinearMap.mul ℝ ℂ; row o.val]
        else 0) (gmt20MixedDerivative (packet9MarkedScalarLogOrder w g K (a χ q) j (r + 1)))) →
    HasSum (fun o => ∫ᵛ x, packet9MarkedOccurrenceTest w.D anchor J w.L o x
      ∂[ContinuousLinearMap.mul ℝ ℂ; row o])
      (gmt20MixedDerivative (shell w g (packet9BareProfileFourier J (packet9InitialDensity w.D g)) j)) := by
  classical
  intro c P z T K X₀ row a phase hProbe hTransfers hSupport hRows hVac hOrder
  have hFin (o : Packet9MarkedOccurrence m) : IsFiniteMeasure (row o).variation :=
    ⟨(hRows o).trans_lt (lt_of_le_of_lt (ENNReal.le_tsum o) hPrice.lt_top)⟩
  apply packet9MarkedWindowShell_read_hasSum_of_flatReads w g J anchor j hj B hB hreg hModes U S
    hProbe hTransfers hSupport hFin
  intro χ q hq hConserving
  let F (o : Packet9MarkedOccurrence m) (x : Pos 0 m) :=
    if o.1 = χ ∧ o.2.1 = packet9MarkedChiralityColour ∘ o.1 then (T : ℂ)^2 * phase q x else 0
  have hPhaseMeas : Measurable (phase q) := by
    refine Finset.measurable_prod _ fun i _ => (continuous_densityPhase T (-q i)).measurable.comp ?_
    exact (measurable_pi_apply (.inr i : Fin 0 ⊕ Fin m)).comp
      (referenceUV_relativeTorusPositions_measurable T (Sum.inr anchor : Fin 0 ⊕ Fin m))
  have hTest (o : Packet9MarkedOccurrence m) :
      Measurable (F o) ∧ ∀ x, ‖F o x‖ ≤ ‖(T : ℂ)^2‖ := by
    by_cases h : o.1 = χ ∧ o.2.1 = packet9MarkedChiralityColour ∘ o.1
    · refine ⟨by simpa only [F, ite_eq_left h] using hPhaseMeas.const_mul ((T : ℂ)^2), ?_⟩
      intro x
      simp [F, h, phase, norm_prod, referenceUV_densityPhase]
    · exact ⟨by simpa only [F, ite_eq_right h] using measurable_const (a := (0 : ℂ)),
        fun x => by simp only [F, ite_eq_right h, norm_zero, norm_nonneg]⟩
  have hIntegral (o : Packet9MarkedOccurrence m) :
      (∫ᵛ x, F o x ∂[ContinuousLinearMap.mul ℝ ℂ; row o]) =
        if o.1 = χ ∧ o.2.1 = packet9MarkedChiralityColour ∘ o.1 then
          (T : ℂ)^2 * ∫ᵛ x, phase q x ∂[ContinuousLinearMap.mul ℝ ℂ; row o] else 0 := by
    by_cases h : o.1 = χ ∧ o.2.1 = packet9MarkedChiralityColour ∘ o.1
    · simp only [F, ite_eq_left h, referenceTorus_vectorIntegral_const_mul]
    · simp only [F, ite_eq_right h, VectorMeasure.integral_zero]
  have hLog := packet9MarkedScalarLog_mixedDerivative_hasSum_of_zeroVacuumSummable
    w g hm K (a χ q) j hj hProbe hVac
  have hSum := packet9MarkedPeriodOccurrence_hasSum_of_connectedOrders w.D anchor j (fun _ => z)
    w.L U F _ (norm_nonneg _) hTest price hPrice _ _ hLog hRows
    (fun r => (hOrder χ q hq hConserving r).congr_fun fun o => hIntegral o.val)
  simpa only [a, mul_ite, mul_zero] using hSum.congr_fun (fun o => (hIntegral o).symm)

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract
