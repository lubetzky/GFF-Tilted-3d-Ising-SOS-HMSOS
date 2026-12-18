-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.FiniteWindowMarkedSectorSeed
public import TiltedIsing.Impl.RG.FiniteWindowMarkedShellFromSectors
import TiltedIsing.Impl.RG.SelectedFiniteWindowTestedExterior
import all TiltedIsing.Impl.RG.FiniteWindowShellReadout

/-! # The chirality-selected finite-window shell read -/

public section

open MeasureTheory Set TiltedIsing.Impl.Reference
open Packet7R1 GMT20Parameters TwoBlock
open scoped SchwartzMap ENNReal

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract

/-- The prepared colour table uses the indicator of the original source chirality.
Thus all chirality blocks of the tested shell can read one and the same word table. -/
theorem packet9MarkedWindowShell_read_hasSum_of_flatPreparedJets
    (w : Window) (g : ℝ) {m : ℕ} (hm : 0 < m)
    (J : Fin m → Bool → 𝓢(ReferenceSamplingPlane, ℂ)) (anchor : Fin m)
    (j : ℕ) (hj : j < jointStop w) (B : 𝓢(ReferenceSamplingPlane, ℂ))
    (hreg : ScalarHistoryRegularity w g
      (packet9BareProfileFourier J (packet9InitialDensity w.D g)) (jointStop w))
    (hModes : irModes (packet7InitialRadius w.D) w.L ⊆ irModes (gmt20NativeUVRadius w.M) w.L)
    (U : SelectedPlaneWords) (S : Finset (ℤ × ℤ))
    (hB : ∀ q ∈ S, packet8ProfileFourier B ((packet7C3Parameters w.D).chart
      (packet7C3WardPeriodicMode w.L q)) = 1)
    (price : Packet9MarkedOccurrence m → ℝ≥0∞) (hPrice : (∑' o, price o) ≠ ⊤) :
    let c := packet7InitialRadius w.D
    let P := packet7C3Parameters w.D
    let z := zAt w g j
    let X₀ := substitute (gmt20NativeShellInput P c w.L z
      (logNormalized (packet9PilotAmplitudeHistory w g
        (Fin.elim0 : Fin 0 → Bool → 𝓢(ReferenceSamplingPlane, ℂ)) 0 j)))
    let row (o : Packet9MarkedOccurrence m) :=
      packet9MarkedPeriodOccurrence w.D anchor j (fun _ => z) w.L U o
    (∀ F : Fin m → Bool → 𝓢(ReferenceSamplingPlane, ℂ),
      ScalarHistoryRegularity w g (packet9BareProfileFourier F
        (packet9InitialDensity w.D g)) (jointStop w)) →
    (∀ e : PilotEntry w, e.2.1.val - e.1.val ∈ S) →
    (∀ i χ q, q ∉ S → packet7C3WardPeriodizedFourier w.D w.L (packet8ProfileFourier (J i χ)) q = 0) →
    (∀ o, (row o).variation univ ≤ price o) →
    Summable (fun n => ‖scalarPart (stepLogCoefficient (P.shellCovariance c w.L j z) X₀ n)‖) →
    (∀ f n legs col, Even f → 0 < f → n ≤ m → IsFiniteMeasure (U f n legs col).variation) →
    P267FlatPreparedJetsUpTo w g j m U
      (fun col χ => if col = packet9MarkedChiralityColour χ then 1 else 0) →
    HasSum (fun o => ∫ᵛ x, packet9MarkedOccurrenceTest w.D anchor J w.L o x
      ∂[ContinuousLinearMap.mul ℝ ℂ; row o])
      (gmt20MixedDerivative (shell w g (packet9BareProfileFourier J (packet9InitialDensity w.D g)) j)) := by
  classical
  intro c P z X₀ row hReg hTransfers hSupport hRows hVac hFin hJets
  refine packet9MarkedWindowShell_read_hasSum_of_conservingSectorJets w g hm J anchor j hj B
    (fun e => hB _ (hTransfers e)) hreg hModes (fun _ => U) S price hPrice
    (hReg _) hTransfers hSupport hRows hVac (fun _ => hFin) ?_
  intro χ q hq _ Q b X
  let K' (i : Fin m) (η : Bool) := (if χ i = η then (1 : ℂ) else 0) • ((w.L : ℂ) • B)
  let K (i : Fin m) (_ : Bool) := (w.L : ℂ) • B
  let a (i : Fin m) (e : PilotEntry w) :=
    if χ i = decide (e.2.2 = 1) then (1 : ℂ) else 0
  let A (i : Fin m) (e : PilotEntry w) := if e.2.1.val - e.1.val = q i then (w.L : ℂ) else 0
  have hInj : Function.Injective packet9MarkedChiralityColour := by
    intro b₁ b₂ h
    cases b₁ <;> cases b₂ <;> simp [packet9MarkedChiralityColour] at h ⊢
  have hSamples (i : Fin m) (e : PilotEntry w) :
      packet9AdaptedSpatialFourierAt w.D w.L K' i e.2.2 e.1.val e.2.1.val =
        a i e * packet9AdaptedSpatialFourierAt w.D w.L K i e.2.2 e.1.val e.2.1.val := by
    rw [packet9AdaptedSpatialFourierAt_eq_bare w.D w.pos,
      packet9AdaptedSpatialFourierAt_eq_bare w.D w.pos]
    let k := P.modeMomentum w.L e.2.1.val - P.modeMomentum w.L e.1.val
    change packet8ProfileBase (a i e • ((w.L : ℂ) • B)) (fun _ => 1) e.2.2 k =
      a i e * packet8ProfileBase ((w.L : ℂ) • B) (fun _ => 1) e.2.2 k
    exact packet8ProfileBase_smul _ _ _ _ _
  have hHistory (t : Fin m → ℂ) :
      packet9PilotAmplitudeHistory w g K' (fun i e => t i * A i e) j =
        packet9PilotAmplitudeHistory w g K (fun i e =>
          t i * if decide (e.2.2 = 1) = χ i ∧ e.2.1.val - e.1.val = q i then (w.L : ℂ) else 0) j := by
    rw [packet9PilotAmplitudeHistory_eq_of_profileSamples w g K' K a _ hSamples]
    congr 1
    funext i e
    have hχiff : χ i = decide (e.2.2 = 1) ↔ decide (e.2.2 = 1) = χ i := eq_comm
    by_cases hχ : decide (e.2.2 = 1) = χ i <;>
      by_cases hq : e.2.1.val - e.1.val = q i <;> simp [a, A, hχiff, hχ, hq]
  have hK' : (fun (i : Fin m) (η : Bool) =>
      (if packet9MarkedChiralityColour (χ i) = packet9MarkedChiralityColour η then (1 : ℂ) else 0) •
        ((w.L : ℂ) • B)) = K' := by
    funext i η
    simp only [hInj.eq_iff, K']
  have hSteel := hJets.hasSum_restricted hj.le le_rfl B (packet9MarkedChiralityColour ∘ χ) q
    (fun i => hB _ (hq i))
  dsimp only [Function.comp_def] at hSteel
  simp_rw [hK'] at hSteel
  have hX (t : Fin m → ℂ) : gmt20NativeShellInput P c w.L z
      (logNormalized (packet9PilotAmplitudeHistory w g K' (fun i e => t i * A i e) j)) = X t := by
    rw [hHistory]
  intro n σ hσ u hu he hp hQ hTransfer
  have hRead := hSteel (hReg K') n σ hσ u hu he hp hQ hTransfer
  simp_rw [← hX]
  exact hRead

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract
