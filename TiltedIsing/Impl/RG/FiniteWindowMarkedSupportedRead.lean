-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.FiniteWindowMarkedChiralityRead
public import TiltedIsing.Impl.RG.UVSupportedProfileTransfers
import TiltedIsing.Impl.RG.ReferenceDensityShellConvolution

/-! # Finite transfer calibration for compactly supported Fourier tests -/

public section

open Filter MeasureTheory Set TiltedIsing.Impl.Reference
open Packet7R1 GMT20Parameters TwoBlock
open scoped NNReal ENNReal SchwartzMap FourierTransform

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract

private theorem packet9Marked_exists_flatProbe_on_profileTransfers
    (w : Window) {m : ℕ} {r : ℝ} {J : Fin m → Bool → 𝓢(ReferenceSamplingPlane, ℂ)}
    (hJ : Packet9FourierSupportedIn r J) :
    ∃ (S : Finset (ℤ × ℤ)) (B : 𝓢(ReferenceSamplingPlane, ℂ)),
      (∀ q ∈ S, packet8ProfileFourier B ((packet7C3Parameters w.D).chart
        (packet7C3WardPeriodicMode w.L q)) = 1) ∧
      (∀ e : PilotEntry w, e.2.1.val - e.1.val ∈ S) ∧
      ∀ i χ q, q ∉ S → packet7C3WardPeriodizedFourier w.D w.L (packet8ProfileFourier (J i χ)) q = 0 := by
  classical
  obtain ⟨A,hA⟩ := packet9UV_exists_finiteTransfers_of_fourierSupported w.D w.pos hJ
  let tr (e : PilotEntry w) := e.2.1.val - e.1.val
  let S := A ∪ Finset.univ.image tr
  let p (q : ℤ × ℤ) := (packet7C3Parameters w.D).chart (packet7C3WardPeriodicMode w.L q)
  have hAll : ∀ᶠ n : ℕ in atTop, ∀ q : S, referenceDensityPlanarCumulativeCutoff (n : ℤ) (p q) = 1 :=
    eventually_all.mpr fun q => referenceDensityPlanarCumulativeCutoff_eventually_one (p q)
  obtain ⟨n,hn⟩ := hAll.exists
  refine ⟨S,referenceDensityPlanarCutoffSchwartz (n : ℤ),?_,?_,?_⟩
  · intro q hq
    change packet8ProfileFourier (referenceDensityPlanarCutoffSchwartz (n : ℤ)) (p q) = 1
    rw [packet8ProfileFourier, ← SchwartzMap.fourier_coe, referenceDensityPlanarCutoffSchwartz_fourier]
    rw [smul_smul, mul_inv_cancel₀ (by positivity : 2 * Real.pi ≠ 0), one_smul]
    change (referenceDensityPlanarCumulativeCutoff (n : ℤ) (p q) : ℂ) = 1
    exact_mod_cast hn ⟨q,hq⟩
  · intro e
    exact Finset.mem_union_right A (Finset.mem_image.mpr ⟨e,Finset.mem_univ _,rfl⟩)
  · intro i χ q hq
    let η : ℤˣ := if χ then 1 else -1
    have hη : decide (η = 1) = χ := by cases χ <;> simp [η]
    have hn : q ∉ A := fun h => hq (Finset.mem_union_left _ h)
    have h := hA (fun _ => 1) i η q hn
    unfold packet9BareProfileFourier at h
    rw [hη,inv_one,one_mul] at h
    unfold packet7C3WardPeriodizedFourier packet8ProfileFourier
    change _ * 𝓕 (J i χ : ReferenceSamplingPlane → ℂ)
      ((2 * Real.pi)⁻¹ • (WithLp.toLp 2 ![(p q).1,(p q).2] : ReferenceSamplingPlane)) = 0
    rw [show p q = packet8UVTransfer w.D w.L q by rfl,h,mul_zero]

/-- A Fourier-supported ordered profile list tests the prepared word table
without a supplied transfer finset or flat probe. -/
theorem packet9MarkedWindowShell_read_hasSum_of_supportedPreparedJets
    (w : Window) (g : ℝ) {m : ℕ} (hm : 0 < m)
    (J : Fin m → Bool → 𝓢(ReferenceSamplingPlane, ℂ)) (anchor : Fin m)
    (j : ℕ) (hj : j < jointStop w) {r : ℝ} (hJ : Packet9FourierSupportedIn r J)
    (hreg : ScalarHistoryRegularity w g
      (packet9BareProfileFourier J (packet9InitialDensity w.D g)) (jointStop w))
    (hModes : irModes (packet7InitialRadius w.D) w.L ⊆ irModes (gmt20NativeUVRadius w.M) w.L)
    (U : SelectedPlaneWords)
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
    (∀ o, (row o).variation univ ≤ price o) →
    Summable (fun n => ‖scalarPart (stepLogCoefficient (P.shellCovariance c w.L j z) X₀ n)‖) →
    (∀ f n legs col, Even f → 0 < f → n ≤ m → IsFiniteMeasure (U f n legs col).variation) →
    P267FlatPreparedJetsUpTo w g j m U
      (fun col χ => if col = packet9MarkedChiralityColour χ then 1 else 0) →
    HasSum (fun o => ∫ᵛ x, packet9MarkedOccurrenceTest w.D anchor J w.L o x
      ∂[ContinuousLinearMap.mul ℝ ℂ; row o])
      (gmt20MixedDerivative (shell w g (packet9BareProfileFourier J (packet9InitialDensity w.D g)) j)) := by
  intro c P z X₀ row hReg hRows hVac hFin hJets
  obtain ⟨S,B,hB,hTransfers,hSupport⟩ := packet9Marked_exists_flatProbe_on_profileTransfers w hJ
  exact packet9MarkedWindowShell_read_hasSum_of_flatPreparedJets w g hm J anchor j hj B
    hreg hModes U S hB price hPrice hReg hTransfers hSupport hRows hVac hFin hJets

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract
