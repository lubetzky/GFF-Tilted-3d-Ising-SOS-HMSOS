-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.FiniteWindowMarkedModeCalibration
public import TiltedIsing.Impl.RG.FiniteWindowMarkedOccurrenceRows
public import TiltedIsing.Impl.RG.ReferenceUVTorusBareFourier
import all TiltedIsing.Impl.RG.FiniteWindowMarkedModeBlocks
import all TiltedIsing.Impl.RG.FiniteWindowModeSum
import all TiltedIsing.Impl.RG.FiniteWindowShellReadout
import TiltedIsing.Impl.RG.FiniteWindowMarkedModeConservation
import TiltedIsing.Impl.RG.FiniteWindowMarkedProfileRead
import TiltedIsing.Impl.RG.SelectedFiniteWindowTestedExterior

/-! # The product test of the marked finite-window shell -/

public section

open MeasureTheory
open scoped SchwartzMap BigOperators

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract

open TiltedIsing.Impl.Reference Packet7R1 GMT20Parameters

private theorem mixedDerivative_eq_zero_of_absent_label
    {m : ℕ} {E Q : Type*} [Fintype E] [DecidableEq Q]
    (f : (Fin m → E → ℂ) → ℂ) (hf : AnalyticAt ℂ f 0)
    (label : E → Q) (q : Fin m → Q) (i : Fin m) (hi : ∀ x, label x ≠ q i) :
    gmt20MixedDerivative (fun t => f (fun l x => if label x = q l then t l else 0)) = 0 := by
  classical
  let b (l : Fin m) (x : E) : ℂ := if label x = q l then 1 else 0
  let L := modeAmplitudeAllLinearMap b
  have hDir : L (Pi.single i 1) = 0 := by
    ext l x
    change (Pi.single i 1 : Fin m → ℂ) l * b l x = 0
    by_cases hli : l = i
    · subst l
      simp [b, hi x]
    · rw [Pi.single_eq_of_ne hli, zero_mul]
  have hEq : (fun t l x => if label x = q l then t l else 0) = fun t => L t := by
    funext t l x
    change _ = t l * b l x
    simp only [b, mul_ite, mul_one, mul_zero]
  change gmt20MixedDerivative (f ∘ _) = 0
  rw [hEq]
  have h := markedMixedDerivative_comp_linear L f hf
  change gmt20MixedDerivative (f ∘ L) = _ at h
  rw [h]
  exact ContinuousMultilinearMap.map_coord_zero _ i hDir

/-- The flat reads on the original cutoff occurrences give the scalar shell tested
against the ordered Schwartz list. The conserved transfers are summed with one Fourier
coefficient for each original source label. -/
theorem packet9MarkedWindowShell_read_hasSum_of_flatReads
    (w : Window) (g : ℝ) {m : ℕ} (J : Fin m → Bool → 𝓢(ReferenceSamplingPlane, ℂ)) (anchor : Fin m)
    (j : ℕ) (hj : j < jointStop w) (B : 𝓢(ReferenceSamplingPlane, ℂ))
    (hB : ∀ e : PilotEntry w, packet8ProfileFourier B ((packet7C3Parameters w.D).chart
      (packet7C3WardPeriodicMode w.L (e.2.1.val - e.1.val))) = 1)
    (hreg : ScalarHistoryRegularity w g
      (packet9BareProfileFourier J (packet9InitialDensity w.D g)) (jointStop w))
    (hModes : irModes (packet7InitialRadius w.D) w.L ⊆ irModes (gmt20NativeUVRadius w.M) w.L)
    (U : (Fin m → Bool) → SelectedPlaneWords) (S : Finset (ℤ × ℤ)) :
    let K : Fin m → Bool → 𝓢(ReferenceSamplingPlane, ℂ) := fun _ _ => (w.L : ℂ) • B
    let T := packet7InitialRadius w.D / 2 * w.L
    let row (o : Packet9MarkedOccurrence m) :=
      packet9MarkedPeriodOccurrence w.D anchor j (fun _ => zAt w g j) w.L (U o.1) o
    let amp (χ : Fin m → Bool) (q : Fin m → ℤ × ℤ) (t : Fin m → ℂ) (i : Fin m) (e : PilotEntry w) :=
      if decide (e.2.2 = 1) = χ i ∧ e.2.1.val - e.1.val = q i then t i * (w.L : ℂ) else 0
    let phase (q : Fin m → ℤ × ℤ) (x : Pos 0 m) :=
      ∏ i, referenceUV_densityPhase T (-q i)
        (referenceUV_relativeTorusPositions T (.inr anchor) x (.inr i))
    ScalarHistoryRegularity w g (packet9BareProfileFourier K
      (packet9InitialDensity w.D g)) (jointStop w) →
    (∀ e : PilotEntry w, e.2.1.val - e.1.val ∈ S) →
    (∀ i χ q, q ∉ S → packet7C3WardPeriodizedFourier w.D w.L (packet8ProfileFourier (J i χ)) q = 0) →
    (∀ o, IsFiniteMeasure (row o).variation) →
    (∀ (χ : Fin m → Bool) (q : Fin m → ℤ × ℤ), (∀ i, q i ∈ S) → ∑ i, q i = 0 →
      HasSum (fun o =>
        if o.1 = χ ∧ o.2.1 = packet9MarkedChiralityColour ∘ o.1 then
          (T : ℂ)^2 * ∫ᵛ x, phase q x ∂[ContinuousLinearMap.mul ℝ ℂ; row o]
        else 0)
        (gmt20MixedDerivative (fun t => packet9PilotAmplitudeShell w g K j (amp χ q t)))) →
    HasSum (fun o => ∫ᵛ x, packet9MarkedOccurrenceTest w.D anchor J w.L o x
      ∂[ContinuousLinearMap.mul ℝ ℂ; row o])
      (gmt20MixedDerivative (shell w g (packet9BareProfileFourier J (packet9InitialDensity w.D g)) j)) := by
  classical
  intro K T row amp phase hProbe hTransfers hSupport hFin hRead
  let I := (Fintype.piFinset (fun _ : Fin m => S)).filter (fun q => ∑ i, q i = 0)
  let label (e : PilotEntry w) := (decide (e.2.2 = 1), e.2.1.val - e.1.val)
  let A := Finset.univ.image label
  let Q := (Fintype.piFinset (fun _ : Fin m => A)).filter (fun q => ∑ i, (q i).2 = 0)
  let C (χ : Fin m → Bool) (i : Fin m) (q : ℤ × ℤ) :=
    packet7C3WardPeriodizedFourier w.D w.L (packet8ProfileFourier (J i (χ i))) q
  let v (χ : Fin m → Bool) (q : Fin m → ℤ × ℤ) :=
    gmt20MixedDerivative (fun t => packet9PilotAmplitudeShell w g K j (amp χ q t))
  have hTest := packet9MarkedOccurrenceTest_hasSum_of_modeReads w.D anchor J w.L w.pos row hFin
    (fun _ _ => S) v (fun χ i q hq => hSupport i (χ i) q hq)
    (fun χ q hq => hRead χ q (Fintype.mem_piFinset.mp (Finset.mem_filter.mp hq).1)
      (Finset.mem_filter.mp hq).2)
  have hPhysical := packet9WindowShell_mixedDerivative_eq_conservingBlocks w g J j hj hreg hModes
  let physical (x : Fin m → Bool × (ℤ × ℤ)) :=
    gmt20MixedDerivative (fun t => packet9PilotAmplitudeShell w g J j
      (fun i e => if label e = x i then t i else 0))
  change _ = ∑ x ∈ Q, physical x at hPhysical
  let e : (Fin m → Bool × (ℤ × ℤ)) ≃ (Fin m → Bool) × (Fin m → ℤ × ℤ) :=
    { toFun := fun x => (fun i => (x i).1, fun i => (x i).2)
      invFun := fun x i => (x.1 i, x.2 i)
      left_inv := fun x => funext fun i => Prod.eta _
      right_inv := fun _ => rfl }
  let P := (Finset.univ : Finset (Fin m → Bool)).product I
  have hsub : Q.map e.toEmbedding ⊆ P := by
    intro y hy
    obtain ⟨x, hx, rfl⟩ := Finset.mem_map.mp hy
    refine Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_filter.mpr ⟨?_, (Finset.mem_filter.mp hx).2⟩⟩
    apply Fintype.mem_piFinset.mpr
    intro i
    obtain ⟨p, _, hp⟩ := Finset.mem_image.mp (Fintype.mem_piFinset.mp (Finset.mem_filter.mp hx).1 i)
    change (x i).2 ∈ S
    rw [← hp]
    exact hTransfers p
  have hOut (y : (Fin m → Bool) × (Fin m → ℤ × ℤ))
      (hy : y ∈ P) (hn : y ∉ Q.map e.toEmbedding) : physical (e.symm y) = 0 := by
    have hx : e.symm y ∉ Q := fun h => hn (Finset.mem_map.mpr ⟨e.symm y, h, e.apply_symm_apply y⟩)
    have hNonempty : ¬ ∀ i, e.symm y i ∈ A := by
      intro h
      exact hx (Finset.mem_filter.mpr ⟨Fintype.mem_piFinset.mpr h,
        (Finset.mem_filter.mp (Finset.mem_product.mp hy).2).2⟩)
    obtain ⟨i, hi⟩ := not_forall.mp hNonempty
    have hF := packet9PilotAmplitudeShell_analyticAt_of_regular w g J hreg j
    exact mixedDerivative_eq_zero_of_absent_label _ hF label (e.symm y) i
      (fun p h => hi (Finset.mem_image.mpr ⟨p, Finset.mem_univ _, h⟩))
  have hCal (y : (Fin m → Bool) × (Fin m → ℤ × ℤ)) :
      physical (e.symm y) = (∏ i, C y.1 i (y.2 i)) * v y.1 y.2 := by
    have hCut (i : Fin m) (p : PilotEntry w) : label p = e.symm y i ↔
        decide (p.2.2 = 1) = y.1 i ∧ p.2.1.val - p.1.val = y.2 i := Prod.ext_iff
    simpa only [physical, hCut, C, v, amp] using
      packet9MarkedModeBlock_mixedDerivative_eq_flatProbe w g J B j y.1 y.2 hB hProbe
  rw [hPhysical]
  have hValue : (∑ x ∈ Q, physical x) = ∑ χ, ∑ q ∈ I, (∏ i, C χ i (q i)) * v χ q := by
    calc
      _ = ∑ y ∈ Q.map e.toEmbedding, physical (e.symm y) := by
        rw [Finset.sum_map]
        simp only [Equiv.toEmbedding_apply, Equiv.symm_apply_apply]
      _ = ∑ y ∈ P, physical (e.symm y) := Finset.sum_subset hsub hOut
      _ = ∑ y ∈ P, (∏ i, C y.1 i (y.2 i)) * v y.1 y.2 :=
        Finset.sum_congr rfl fun y _ => hCal y
      _ = _ := Finset.sum_product Finset.univ I (fun y => (∏ i, C y.1 i (y.2 i)) * v y.1 y.2)
  rw [hValue]
  exact hTest

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract
