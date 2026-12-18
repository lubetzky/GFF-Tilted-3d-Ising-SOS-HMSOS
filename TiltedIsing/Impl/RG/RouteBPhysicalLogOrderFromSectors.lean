-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBPhysicalLogOrderProfileExit
public import TiltedIsing.Impl.RG.FiniteWindowMarkedScalarBalance
public import TiltedIsing.Impl.RG.FiniteWindowMarkedSectorSeed
public import TiltedIsing.Impl.RG.SelectedFiniteWindowTransferCovariance
import TiltedIsing.Impl.RG.FiniteWindowMarkedScalarShapeSum
import all TiltedIsing.Impl.RG.FiniteWindowMarkedSupportedRead
import TiltedIsing.Impl.RG.SelectedFiniteWindowTestedExterior
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! # The tested scalar shell from conserving prepared jets -/

public section

open MeasureTheory Set TiltedIsing.Impl.Reference
open Packet7R1 GMT20Parameters TwoBlock
open scoped SchwartzMap ENNReal

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract

/-- The conserving coordinate jets give the signed occurrence read on each
physical logarithmic order at a finite window. -/
theorem routeB_windowLogOrder_hasSum_of_conservingSectorJets
    (w : Window) (g : ℝ) {m : ℕ}
    (J : Fin m → Bool → 𝓢(ReferenceSamplingPlane, ℂ)) (anchor : Fin m)
    (j r : ℕ) (hj : j < jointStop w) (B : 𝓢(ReferenceSamplingPlane, ℂ))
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
    let row (o : Packet9MarkedOccurrence m) :=
      packet9MarkedPeriodOccurrence w.D anchor j (fun _ => z) w.L (U o.1) o
    let a (χ : Fin m → Bool) (q : Fin m → ℤ × ℤ) (i : Fin m) (e : PilotEntry w) :=
      if decide (e.2.2 = 1) = χ i ∧ e.2.1.val - e.1.val = q i then (w.L : ℂ) else 0
    ScalarHistoryRegularity w g (packet9BareProfileFourier K
      (packet9InitialDensity w.D g)) (jointStop w) →
    (∀ e : PilotEntry w, e.2.1.val - e.1.val ∈ S) →
    (∀ i χ q, q ∉ S → packet7C3WardPeriodizedFourier w.D w.L (packet8ProfileFourier (J i χ)) q = 0) →
    (∀ o, (row o).variation univ ≤ price o) →
    (∀ χ f n legs col, Even f → 0 < f → n ≤ m → IsFiniteMeasure (U χ f n legs col).variation) →
    (∀ (χ : Fin m → Bool) (q : Fin m → ℤ × ℤ), (∀ i, q i ∈ S) → ∑ i, q i = 0 →
      let Q := nativeReceivingLowModeProjection c w.L j
      let b := basis (irDim c w.L)
      let X (t : Fin m → ℂ) := gmt20NativeShellInput P c w.L z
        (logNormalized (packet9PilotAmplitudeHistory w g K (fun i e => t i * a χ q i e) j))
      ∀ (n : ℕ) (σ : Fin n → Fin m), StrictMono σ →
        ∀ u, u.Nonempty → Even u.card → (∀ l ∈ u, InPhiBlock l) →
        (∀ Z, b.coord u (Q Z) = b.coord u Z) →
        (∀ x, (∏ l ∈ u, nativeCenteredRetainedTranslation c w.L T x l) =
          ∏ l, finiteWindowTransferCharacter T x (q (σ l))) →
        HasSum (fun p : SelectedScalarInputWord => b.coord u
          (finiteWindowTransferWord w (Prod.fst ∘ p.2) (selectedPlaneDirections ∘ p.2)
            (q ∘ σ) (U χ p.1.val n p.2 (packet9MarkedChiralityColour ∘ χ ∘ σ))))
          (iteratedFDeriv ℂ n (fun t => b.coord u (Q (X t))) 0 (fun l => Pi.single (σ l) 1))) →
    HasSum (fun o : {o : Packet9MarkedOccurrence m // o.2.2.1.r = r} =>
      ∫ᵛ x, packet9MarkedOccurrenceTest w.D anchor J w.L o.val x
        ∂[ContinuousLinearMap.mul ℝ ℂ; row o.val])
      (gmt20MixedDerivative (routeBWindowShellLogOrder w g
        (packet9BareProfileFourier J (packet9InitialDensity w.D g)) j (r+1))) := by
  classical
  intro c P z T K row a hProbe hTransfers hSupport hRows hFin hSectors
  have hRowFinite (o : Packet9MarkedOccurrence m) : IsFiniteMeasure (row o).variation :=
    ⟨(hRows o).trans_lt ((ENNReal.le_tsum o).trans_lt hPrice.lt_top)⟩
  refine routeB_windowLogOrder_hasSum_of_markedModeReads w g J anchor j r hj
    B hB hreg hModes row hRowFinite S hTransfers hSupport hProbe ?_
  intro χ q hq hCons
  let col := packet9MarkedChiralityColour ∘ χ
  have hCut (i : Fin m) (e : PilotEntry w) :
      (if e.2.1.val - e.1.val = q i then a χ q i e else 0) = a χ q i e := by
    by_cases he : e.2.1.val - e.1.val = q i <;> simp [a, he]
  have hV (n : ℕ) (σ : Fin n → Fin m) (hσ : StrictMono σ) (p : SelectedScalarInputWord) :
      IsFiniteMeasure (U χ p.1.val n p.2 (col ∘ σ)).variation :=
    hFin _ _ _ _ _ p.1.property.1 p.1.property.2 (by
      simpa only [Fintype.card_fin] using Fintype.card_le_of_injective σ hσ.injective)
  have hAlloc := packet9MarkedScalarOrder_hasSum_of_conservingSectorJets w g j r hj.le
    (U χ) col q K (a χ q) hProbe hModes hV (by
      dsimp only [col, Function.comp_def]
      simp only [hCut]
      have h := hSectors χ q hq hCons
      dsimp only [c, T, P, z, Function.comp_def] at h
      exact h)
  let O := {o : Packet9MarkedOccurrence m // o.2.2.1.r = r}
  let phase (x : Pos 0 m) := ∏ i, referenceUV_densityPhase T (-q i)
    (referenceUV_relativeTorusPositions T (.inr anchor) x (.inr i))
  let read (o : O) := if o.val.1 = χ ∧ o.val.2.1 = packet9MarkedChiralityColour ∘ o.val.1 then
      (T : ℂ)^2 * ∫ᵛ x, phase x ∂[ContinuousLinearMap.mul ℝ ℂ; row o.val] else 0
  have hNorm (x : Pos 0 m) : ‖phase x‖ ≤ 1 := by
    simp [phase, norm_prod, referenceUV_densityPhase]
  have hSum : Summable read := by
    let μ := ContinuousLinearMap.mul ℝ ℂ
    apply ((ENNReal.summable_toReal hPrice).comp_injective
      (Subtype.coe_injective : Function.Injective (Subtype.val : O → Packet9MarkedOccurrence m))
      |>.mul_left (‖(T : ℂ)^2‖ * ‖μ‖)).of_norm_bounded
    intro o
    have h₁ : price o.val ≠ ⊤ := ne_top_of_le_ne_top hPrice (ENNReal.le_tsum o.val)
    let : IsFiniteMeasure (row o.val).variation := ⟨(hRows o.val).trans_lt h₁.lt_top⟩
    by_cases ho : o.val.1 = χ ∧ o.val.2.1 = packet9MarkedChiralityColour ∘ o.val.1
    · simp only [read, ite_eq_left ho, norm_mul]
      have hInt := VectorMeasure.norm_integral_le_of_norm_le_const (μ := row o.val)
        (B := μ) (f := phase) (C := 1) (ae_of_all _ hNorm)
      simpa only [one_mul, mul_assoc, Function.comp_apply] using
        mul_le_mul_of_nonneg_left (hInt.trans (by
          rw [one_mul]
          exact mul_le_mul_of_nonneg_left (ENNReal.toReal_mono h₁ (hRows o.val)) (norm_nonneg _)))
          (norm_nonneg ((T : ℂ)^2))
    · simp only [read, ite_eq_right ho, norm_zero]
      exact mul_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _)) ENNReal.toReal_nonneg
  let : Fact (0 < packet7InitialRadius w.D / 2 * w.L) :=
    ⟨mul_pos (packet7InitialRadius_half_pos w.D) w.pos⟩
  refine packet9MarkedScalarOccurrenceOrder_hasSum_of_allocated w g j r anchor U χ q hCons
    _ (hFin χ) hSum ?_
  change HasSum _ (gmt20MixedDerivative (packet9MarkedScalarLogOrder w g K (a χ q) j (r + 1)))
  unfold packet9MarkedScalarLogOrder
  dsimp only [col, Function.comp_def] at hAlloc ⊢
  simpa only [hCut] using hAlloc

/-- The prepared colour table uses the indicator of the original source chirality.
Every chirality block reads the same prepared words at the selected order. -/
theorem routeB_windowLogOrder_hasSum_of_flatPreparedJets
    (w : Window) (g : ℝ) {m : ℕ}
    (J : Fin m → Bool → 𝓢(ReferenceSamplingPlane, ℂ)) (anchor : Fin m)
    (j r : ℕ) (hj : j < jointStop w) (B : 𝓢(ReferenceSamplingPlane, ℂ))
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
    let row (o : Packet9MarkedOccurrence m) :=
      packet9MarkedPeriodOccurrence w.D anchor j (fun _ => z) w.L U o
    (∀ F : Fin m → Bool → 𝓢(ReferenceSamplingPlane, ℂ),
      ScalarHistoryRegularity w g (packet9BareProfileFourier F
        (packet9InitialDensity w.D g)) (jointStop w)) →
    (∀ e : PilotEntry w, e.2.1.val - e.1.val ∈ S) →
    (∀ i χ q, q ∉ S → packet7C3WardPeriodizedFourier w.D w.L (packet8ProfileFourier (J i χ)) q = 0) →
    (∀ o, (row o).variation univ ≤ price o) →
    (∀ f n legs col, Even f → 0 < f → n ≤ m → IsFiniteMeasure (U f n legs col).variation) →
    P267FlatPreparedJetsUpTo w g j m U
      (fun col χ => if col = packet9MarkedChiralityColour χ then 1 else 0) →
    HasSum (fun o : {o : Packet9MarkedOccurrence m // o.2.2.1.r = r} =>
      ∫ᵛ x, packet9MarkedOccurrenceTest w.D anchor J w.L o.val x
        ∂[ContinuousLinearMap.mul ℝ ℂ; row o.val])
      (gmt20MixedDerivative (routeBWindowShellLogOrder w g
        (packet9BareProfileFourier J (packet9InitialDensity w.D g)) j (r+1))) := by
  classical
  intro c P z row hReg hTransfers hSupport hRows hFin hJets
  refine routeB_windowLogOrder_hasSum_of_conservingSectorJets w g J anchor j r hj B
    (fun e => hB _ (hTransfers e)) hreg hModes (fun _ => U) S price hPrice
    (hReg _) hTransfers hSupport hRows (fun _ => hFin) ?_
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

/-- A Fourier-supported ordered profile list tests the prepared word table
without a supplied transfer finset or flat probe. -/
theorem routeB_windowLogOrder_hasSum_of_supportedPreparedJets
    (w : Window) (g : ℝ) {m : ℕ}
    (J : Fin m → Bool → 𝓢(ReferenceSamplingPlane, ℂ)) (anchor : Fin m)
    (j r : ℕ) (hj : j < jointStop w) {band : ℝ} (hJ : Packet9FourierSupportedIn band J)
    (hreg : ScalarHistoryRegularity w g
      (packet9BareProfileFourier J (packet9InitialDensity w.D g)) (jointStop w))
    (hModes : irModes (packet7InitialRadius w.D) w.L ⊆ irModes (gmt20NativeUVRadius w.M) w.L)
    (U : SelectedPlaneWords)
    (price : Packet9MarkedOccurrence m → ℝ≥0∞) (hPrice : (∑' o, price o) ≠ ⊤) :
    let c := packet7InitialRadius w.D
    let P := packet7C3Parameters w.D
    let z := zAt w g j
    let row (o : Packet9MarkedOccurrence m) :=
      packet9MarkedPeriodOccurrence w.D anchor j (fun _ => z) w.L U o
    (∀ F : Fin m → Bool → 𝓢(ReferenceSamplingPlane, ℂ),
      ScalarHistoryRegularity w g (packet9BareProfileFourier F
        (packet9InitialDensity w.D g)) (jointStop w)) →
    (∀ o, (row o).variation univ ≤ price o) →
    (∀ f n legs col, Even f → 0 < f → n ≤ m → IsFiniteMeasure (U f n legs col).variation) →
    P267FlatPreparedJetsUpTo w g j m U
      (fun col χ => if col = packet9MarkedChiralityColour χ then 1 else 0) →
    HasSum (fun o : {o : Packet9MarkedOccurrence m // o.2.2.1.r = r} =>
      ∫ᵛ x, packet9MarkedOccurrenceTest w.D anchor J w.L o.val x
        ∂[ContinuousLinearMap.mul ℝ ℂ; row o.val])
      (gmt20MixedDerivative (routeBWindowShellLogOrder w g
        (packet9BareProfileFourier J (packet9InitialDensity w.D g)) j (r+1))) := by
  intro c P z row hReg hRows hFin hJets
  obtain ⟨S,B,hB,hTransfers,hSupport⟩ := packet9Marked_exists_flatProbe_on_profileTransfers w hJ
  exact routeB_windowLogOrder_hasSum_of_flatPreparedJets w g J anchor j r hj B
    hreg hModes U S hB price hPrice hReg hTransfers hSupport hRows hFin hJets

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract
