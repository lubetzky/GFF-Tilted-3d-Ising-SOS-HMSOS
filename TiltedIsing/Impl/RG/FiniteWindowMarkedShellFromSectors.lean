-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.FiniteWindowMarkedShellFromOrders
public import TiltedIsing.Impl.RG.FiniteWindowMarkedScalarBalance
public import TiltedIsing.Impl.RG.SelectedFiniteWindowTransferCovariance
import TiltedIsing.Impl.RG.FiniteWindowMarkedScalarShapeSum
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! # The tested scalar shell from conserving prepared jets -/

public section

open MeasureTheory Set TiltedIsing.Impl.Reference
open Packet7R1 GMT20Parameters TwoBlock
open scoped SchwartzMap ENNReal

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract

/-- The conserving coordinate jets of the prepared words give the full signed shell
read on a finite window. The occurrence price controls the regrouping over shapes,
conserving transfers and connected orders. -/
theorem packet9MarkedWindowShell_read_hasSum_of_conservingSectorJets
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
    ScalarHistoryRegularity w g (packet9BareProfileFourier K
      (packet9InitialDensity w.D g)) (jointStop w) →
    (∀ e : PilotEntry w, e.2.1.val - e.1.val ∈ S) →
    (∀ i χ q, q ∉ S → packet7C3WardPeriodizedFourier w.D w.L (packet8ProfileFourier (J i χ)) q = 0) →
    (∀ o, (row o).variation univ ≤ price o) →
    Summable (fun n => ‖scalarPart (stepLogCoefficient (P.shellCovariance c w.L j z) X₀ n)‖) →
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
    HasSum (fun o => ∫ᵛ x, packet9MarkedOccurrenceTest w.D anchor J w.L o x
      ∂[ContinuousLinearMap.mul ℝ ℂ; row o])
      (gmt20MixedDerivative (shell w g (packet9BareProfileFourier J (packet9InitialDensity w.D g)) j)) := by
  classical
  intro c P z T K X₀ row a hProbe hTransfers hSupport hRows hVac hFin hSectors
  refine packet9MarkedWindowShell_read_hasSum_of_connectedOrderReads w g hm J anchor j hj
    B hB hreg hModes U S price hPrice hProbe hTransfers hSupport hRows hVac ?_
  intro χ q hq hCons r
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

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract
