-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBPhysicalLogOrderCalibration
public import TiltedIsing.Impl.RG.RouteBPhysicalLogOrderProfileReads
import all TiltedIsing.Impl.RG.FiniteWindowShellReadout
import TiltedIsing.Impl.RG.FiniteWindowMarkedModeBlocks

/-! # Signed profile read of a fixed physical logarithmic order -/

public section

open MeasureTheory
open scoped SchwartzMap

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract

open TiltedIsing.Impl.Reference Packet7R1 GMT20Parameters TwoBlock

/-- The flat block reads reconstruct the mixed derivative of the same
logarithmic order with the full profiles at a finite window. -/
theorem routeB_windowLogOrder_hasSum_of_markedModeReads
    (w : Window) (g : ℝ) {m : ℕ} (J : Fin m → Bool → 𝓢(ReferenceSamplingPlane, ℂ))
    (anchor : Fin m) (j r : ℕ) (hj : j < jointStop w)
    (B : 𝓢(ReferenceSamplingPlane, ℂ))
    (hB : ∀ e : PilotEntry w, packet8ProfileFourier B ((packet7C3Parameters w.D).chart
      (packet7C3WardPeriodicMode w.L (e.2.1.val - e.1.val))) = 1)
    (hreg : ScalarHistoryRegularity w g
      (packet9BareProfileFourier J (packet9InitialDensity w.D g)) (jointStop w))
    (hModes : irModes (packet7InitialRadius w.D) w.L ⊆ irModes (gmt20NativeUVRadius w.M) w.L)
    (A : Packet9MarkedOccurrence m → VM 0 m) (hA : ∀ o, IsFiniteMeasure (A o).variation)
    (S : Finset (ℤ × ℤ))
    (hTransfers : ∀ e : PilotEntry w, e.2.1.val - e.1.val ∈ S)
    (hSupport : ∀ i χ q, q ∉ S →
      packet7C3WardPeriodizedFourier w.D w.L (packet8ProfileFourier (J i χ)) q = 0) :
    let K : Fin m → Bool → 𝓢(ReferenceSamplingPlane, ℂ) := fun _ _ => (w.L : ℂ) • B
    let T := packet7InitialRadius w.D / 2 * w.L
    let amp (χ : Fin m → Bool) (q : Fin m → ℤ × ℤ) (i : Fin m) (e : PilotEntry w) :=
      if decide (e.2.2 = 1) = χ i ∧ e.2.1.val - e.1.val = q i then (w.L : ℂ) else 0
    let phase (q : Fin m → ℤ × ℤ) (x : Pos 0 m) :=
      ∏ i, referenceUV_densityPhase T (-q i)
        (referenceUV_relativeTorusPositions T (.inr anchor) x (.inr i))
    let Fibre := {o : Packet9MarkedOccurrence m // o.2.2.1.r = r}
    ScalarHistoryRegularity w g (packet9BareProfileFourier K
      (packet9InitialDensity w.D g)) (jointStop w) →
    (∀ χ q, (∀ i, q i ∈ S) → ∑ i, q i = 0 →
      HasSum (fun o : Fibre =>
        if o.val.1 = χ ∧ o.val.2.1 = packet9MarkedChiralityColour ∘ o.val.1 then
          (T : ℂ)^2 * ∫ᵛ x, phase q x ∂[ContinuousLinearMap.mul ℝ ℂ; A o.val]
        else 0) (gmt20MixedDerivative (packet9MarkedScalarLogOrder w g K (amp χ q) j (r+1)))) →
    HasSum (fun o : Fibre => ∫ᵛ x, packet9MarkedOccurrenceTest w.D anchor J w.L o.val x
      ∂[ContinuousLinearMap.mul ℝ ℂ; A o.val])
      (gmt20MixedDerivative (routeBWindowShellLogOrder w g
        (packet9BareProfileFourier J (packet9InitialDensity w.D g)) j (r+1))) := by
  classical
  intro K T amp phase Fibre hProbe hRead
  let I := (Fintype.piFinset (fun _ : Fin m => S)).filter (fun q => ∑ i, q i = 0)
  let label (e : PilotEntry w) := (decide (e.2.2 = 1), e.2.1.val - e.1.val)
  let labels : Finset (Bool × (ℤ × ℤ)) := Finset.univ.product S
  let Q := Fintype.piFinset (fun _ : Fin m => labels)
  let C (χ : Fin m → Bool) (i : Fin m) (q : ℤ × ℤ) :=
    packet7C3WardPeriodizedFourier w.D w.L (packet8ProfileFourier (J i (χ i))) q
  let v (χ : Fin m → Bool) (q : Fin m → ℤ × ℤ) :=
    gmt20MixedDerivative (packet9MarkedScalarLogOrder w g K (amp χ q) j (r+1))
  have hTest := routeB_markedOccurrenceOrder_hasSum_of_modeReads w.D anchor J w.L w.pos r A hA
    (fun _ _ => S) v (fun χ i q hq => hSupport i (χ i) q hq)
    (fun χ q hq => hRead χ q (Fintype.mem_piFinset.mp (Finset.mem_filter.mp hq).1)
      (Finset.mem_filter.mp hq).2)
  let f := routeBPhysicalScalarLogOrder w g J j (r+1)
  let read (x : Fin m → Bool × (ℤ × ℤ)) :=
    gmt20MixedDerivative (fun t => f (fun i e => if label e = x i then t i else 0))
  have hPhysical :
      routeBWindowShellLogOrder w g (packet9BareProfileFourier J (packet9InitialDensity w.D g))
        j (r+1) = fun t => f (fun i _ => t i) := by
    funext t
    simp only [f, routeBWindowShellLogOrder, routeBPhysicalScalarLogOrder,
      packet9PilotAmplitudeHistory_allModes_eq_W]
  have hLabels (i : Fin m) (e : PilotEntry w) : label e ∉ labels → (1 : ℂ) = 0 :=
    fun he => (he (Finset.mem_product.mpr ⟨Finset.mem_univ _, hTransfers e⟩)).elim
  have hSum : gmt20MixedDerivative (fun t => f (fun i _ => t i)) = ∑ x ∈ Q, read x := by
    simpa only [read, Q, mul_ite, mul_one, mul_zero] using
      packet9MixedDerivative_amplitudeBlocks_sum f (fun _ _ => 1) (fun _ => label)
        (fun _ => labels) hLabels (routeBPhysicalScalarLogOrder_analyticAt w g J j (r+1) hj hreg)
  have hNeutral (x : Fin m → Bool × (ℤ × ℤ)) (hx : ∑ i, (x i).2 ≠ 0) : read x = 0 := by
    have hCut (i : Fin m) (e : PilotEntry w) : label e = x i ↔
        decide (e.2.2 = 1) = (x i).1 ∧ e.2.1.val - e.1.val = (x i).2 := Prod.ext_iff
    have h := routeBPhysicalLogOrder_mixedDerivative_eq_zero_of_nonconserving
      w g J j (r+1) hj hreg hModes (fun i => (x i).2) hx (fun i => (x i).1)
    change gmt20MixedDerivative (fun t => f (fun i e =>
      t i * if decide (e.2.2 = 1) = (x i).1 ∧ e.2.1.val - e.1.val = (x i).2 then 1 else 0)) = 0 at h
    change gmt20MixedDerivative (fun t => f (fun i e => if label e = x i then t i else 0)) = 0
    simpa only [hCut, mul_ite, mul_one, mul_zero] using h
  have hFilter : ∑ x ∈ Q, read x =
      ∑ x ∈ Q.filter (fun x => ∑ i, (x i).2 = 0), read x := by
    rw [Finset.sum_filter]
    exact Finset.sum_congr rfl fun x _ => by
      split
      · rfl
      · exact hNeutral x ‹_›
  let e : (Fin m → Bool × (ℤ × ℤ)) ≃ (Fin m → Bool) × (Fin m → ℤ × ℤ) :=
    { toFun := fun x => (fun i => (x i).1, fun i => (x i).2)
      invFun := fun x i => (x.1 i, x.2 i)
      left_inv := fun x => funext fun i => Prod.eta _
      right_inv := fun _ => rfl }
  have hIndex : (Q.filter fun x => ∑ i, (x i).2 = 0).map e.toEmbedding =
      Finset.univ.product I := by
    ext y
    constructor
    · intro hy
      obtain ⟨x, hx, rfl⟩ := Finset.mem_map.mp hy
      have h := Finset.mem_filter.mp hx
      exact Finset.mem_product.mpr ⟨Finset.mem_univ _,
        Finset.mem_filter.mpr ⟨Fintype.mem_piFinset.mpr (fun i =>
          (Finset.mem_product.mp (Fintype.mem_piFinset.mp h.1 i)).2), h.2⟩⟩
    · intro hy
      have h := Finset.mem_filter.mp (Finset.mem_product.mp hy).2
      refine Finset.mem_map.mpr ⟨e.symm y, Finset.mem_filter.mpr ⟨?_, h.2⟩, e.apply_symm_apply y⟩
      exact Fintype.mem_piFinset.mpr (fun i =>
        Finset.mem_product.mpr ⟨Finset.mem_univ _, Fintype.mem_piFinset.mp h.1 i⟩)
  have hCal (y : (Fin m → Bool) × (Fin m → ℤ × ℤ)) :
      read (e.symm y) = (∏ i, C y.1 i (y.2 i)) * v y.1 y.2 := by
    have hCut (i : Fin m) (p : PilotEntry w) : label p = e.symm y i ↔
        decide (p.2.2 = 1) = y.1 i ∧ p.2.1.val - p.1.val = y.2 i := Prod.ext_iff
    have h := routeBPhysicalLogOrder_modeBlock_eq_flatProbe w g J B j (r+1) y.1 y.2 hB hj hProbe
    change gmt20MixedDerivative (fun t => f (fun i e =>
      if decide (e.2.2 = 1) = y.1 i ∧ e.2.1.val - e.1.val = y.2 i then t i else 0)) =
      (∏ i, C y.1 i (y.2 i)) * gmt20MixedDerivative (fun t =>
        routeBPhysicalScalarLogOrder w g K j (r+1) (fun i e =>
          if decide (e.2.2 = 1) = y.1 i ∧ e.2.1.val - e.1.val = y.2 i then t i * (w.L : ℂ) else 0)) at h
    change gmt20MixedDerivative (fun t => f (fun i p => if label p = e.symm y i then t i else 0)) =
      (∏ i, C y.1 i (y.2 i)) * gmt20MixedDerivative (fun t =>
        routeBPhysicalScalarLogOrder w g K j (r+1) (fun i e => t i * amp y.1 y.2 i e))
    simpa only [hCut, amp, mul_ite, mul_zero] using h
  rw [hPhysical, hSum, hFilter]
  have hWeighted : (∑ x ∈ Q.filter (fun x => ∑ i, (x i).2 = 0), read x) =
      ∑ χ, ∑ q ∈ I, (∏ i, C χ i (q i)) * v χ q := by
    calc
      _ = ∑ y ∈ (Q.filter (fun x => ∑ i, (x i).2 = 0)).map e.toEmbedding, read (e.symm y) := by
        rw [Finset.sum_map]
        simp only [Equiv.toEmbedding_apply, Equiv.symm_apply_apply]
      _ = ∑ y ∈ Finset.univ.product I, (∏ i, C y.1 i (y.2 i)) * v y.1 y.2 :=
        by rw [hIndex]; exact Finset.sum_congr rfl (fun y _ => hCal y)
      _ = _ := Finset.sum_product Finset.univ I (fun y => (∏ i, C y.1 i (y.2 i)) * v y.1 y.2)
  rw [hWeighted]
  exact hTest

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract
