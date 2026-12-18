-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBSelectedUVFirstOrderAllocation
public import TiltedIsing.Impl.RG.RouteBReferenceSelectedReceiverCertificate
public import TiltedIsing.Impl.RG.RouteBSelectedMatchingRead
public import TiltedIsing.Impl.RG.RouteBSelectedScalarProfileRegroup
import TiltedIsing.Impl.RG.RouteBSelectedPhysicalAllocationRead
import TiltedIsing.Impl.RG.RouteBPhysicalPlaneProfileTransport
import all TiltedIsing.Impl.RG.RouteBReferencePlaneProfileProduct
import TiltedIsing.Impl.RG.RouteBSelectedRestoredProfileMatching
import all TiltedIsing.Impl.RG.RouteBSelectedScalarShapeCoupledRead

/-! # Integrating the jet-summed comparison in the UV-first orders -/

public section

open MeasureTheory TiltedIsing.Impl.Height TiltedIsing.Impl.Reference Packet7R1 GMT20Parameters
open scoped BigOperators FourierTransform SchwartzMap

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract

/-- Integrate the signed matching sums over the entire fixed allocation and then
restrict the two tested reads to a common logarithmic order. -/
theorem routeB_testedScalarOrderAllocation_eq_of_signedProfileAllocation
    (D : AdaptedInfraredCutoffData) (g : ℝ) (j n : ℕ)
    (hz : ‖nativeStepRatio D g j‖ ≤ 1 / 2) {m : ℕ} (pin : Fin (m+1))
    (Y R : SelectedPlaneWords) (c : Fin 3 → Fin 2 → ℂ)
    (a : Fin (m+1) → EdgeSourceProfiles) (k : ℕ+)
    (key : Σ r : ℕ, (Fin (r+1) → ℕ) × (Fin (m+1) → Fin (r+1))) :
    let C := packet9ChiralityTransport D c
    let Shape := SelectedPlaneShape (m := m+1) (Fin.elim0 : Fin 0 → SelectedPlaneLeg)
    let S := {d : Shape // routeBMarkedScalarAllocation d = key}
    let X := routeBScalarCoupledWords Y C
    let U : SelectedPlaneWords := fun _ _ β col => routeB_projectedReceivingWord R β col
    let J := fun l ω => packet9TransportedSourceR C (a l) k ω
    let read := routeBMarkedTestedPlaneHistory D g pin J j Y
    let tested := routeBTestedPlaneOccurrence D g j U a k
    let η (p : Fin m → ReferenceSamplingPlane) := Fin.cons (-∑ i, p i) p
    let μ (p : Fin m → ReferenceSamplingPlane) :=
      Sum.elim (Fin.elim0 : Fin 0 → ReferenceSamplingPlane) (η p)
    let Q (col : Fin (m+1) → Fin 3) (p : Fin m → ReferenceSamplingPlane) :=
      ∏ i, (𝓕⁻ (packet9TransportedSourceR (fun r _ => if r = col i then 1 else 0) (a i) k true) :
        𝓢(ReferenceSamplingPlane, ℂ)) (η p i)
    let row (V : SelectedPlaneWords) (d : S) (col : Fin (m+1) → Fin 3)
        (p : Fin m → ReferenceSamplingPlane) :=
      ∑ σ, routeBScalarProfileMatchingRow D g j d.val (μ p) (Q col p)
        (selectedPlaneVertexInput d.val V col) σ
    let O := {o : {o : Packet9MarkedOccurrence (m+1) // o.2.2.1.r + 1 = n} //
      routeBMarkedScalarAllocation o.val.2.2.1 = key}
    let T := {o : {o : (Fin (m+1) → Fin 3) × Shape // o.2.r + 1 = n} //
      routeBMarkedScalarAllocation o.val.2 = key}
    Summable read →
    (∀ (d : S) ω, routeBReceiverHistoryIntegrable D g j Y d.val
      (packet9MarkedChiralityColour ∘ ω)) →
    (∀ (d : S) col, routeBReceiverHistoryIntegrable D g j U d.val col) →
    (hrow : ∀ col p, (∑' d : S, row X d col p) = (-1 : ℂ)^(m+1) *
      ∑' d : S, row U d col p) →
    (∑' o : O, read o.val.val) = ∑' o : T, tested o.val.val := by
  classical
  intro C Shape S X U J read tested η μ Q row O T hSum hHist hReceiver hrow
  apply routeB_orderScalarAllocation_eq_of_fullAllocation read (fun o => tested o) n key
  intro _
  let : Finite S := routeB_markedScalarAllocation_finite key
  let : Fintype S := Fintype.ofFinite S
  let Color := Fin (m+1) → Fin 3
  let area := ((packet7InitialRadius D / 2 : ℝ) : ℂ)^2
  let term (V : SelectedPlaneWords) (d : S) (col : Color) (p : Fin m → ReferenceSamplingPlane) :=
    Q col p * ∑ σ,
      (area * selectedPlaneOccurrenceFactor d.val *
        (selectedPlaneOccurrenceFamily d.val).wickSign) *
      planeRoutedReadoutTerm D g j (selectedPlaneOccurrenceFamily d.val) d.val.pick 0
        (selectedPlaneBlackColour d.val) (selectedPlaneWhiteColour d.val)
        (fun v => selectedPlaneDirections ∘ d.val.legs v) d.val.sourceSlots
        (selectedPlaneVertexInput d.val V col) (μ p) σ
  have hTerm (V : SelectedPlaneWords) (d : S) (col : Color) (p : Fin m → ReferenceSamplingPlane) :
      row V d col p = term V d col p := by
    simp only [row, term, routeBScalarProfileMatchingRow, Finset.mul_sum, mul_assoc, area]
  have hNeutral (p : Fin m → ReferenceSamplingPlane) : ∑ i, μ p i = 0 := by
    simp [μ, η, Fintype.sum_sum_type, Fin.sum_univ_succ]
  have hR (d : S) (col : Color) :
      tested (col,d.val) = (-1 : ℂ)^(m+1) * ∫ p, row U d col p := by
    simp_rw [hTerm]
    exact routeB_testedPlaneOccurrence_eq_profileMatchingIntegral_of_historyIntegrability
      D g j hz d.val U col a k pin (hReceiver d col)
  have hU (d : S) (col : Color) : Integrable (row U d col) := by
    let Scol (i : Fin (m+1)) :=
      (𝓕⁻ (packet9TransportedSourceR (fun r _ => if r = col i then 1 else 0) (a i) k true) :
        𝓢(ReferenceSamplingPlane, ℂ))
    let ν := selectedPlaneOccurrenceRow d.val D g j U col (.inr pin)
    let : IsFiniteMeasure ν.variation := complexMeasure_isFiniteMeasure_variation _
    let (v : Fin (d.val.r+1)) : IsFiniteMeasure
        (selectedPlaneVertexInput d.val U col v).variation :=
      complexMeasure_isFiniteMeasure_variation _
    refine ((scalarProfileSpectrum_integrable D Scol ν).const_mul area).congr
      (Filter.Eventually.of_forall fun p => ?_)
    have hFourier := packet9ReferenceOccurrenceFourier_of_historyIntegrability D g j hz
      d.val U col (.inr pin) (μ p) (hNeutral p) (hReceiver d col)
    change planeLeafReadout (r := 0) (f := fun _ => 0) (src := fun _ => m+1) (v := 0)
      (packet7C3Parameters D) (planeHalf_pos D) ν (μ p) = _ at hFourier
    change area * (Q col p * _) = _
    rw [hTerm, hFourier]
    simp only [term, Finset.mul_sum, mul_assoc]
    ac_rfl
  let left (d : S) (p : Fin m → ReferenceSamplingPlane) := ∑ col : Color, row X d col p
  have hLeft (d : S) : Integrable (left d) := by
    let ν (ω : Fin (m+1) → Bool) := selectedPlaneOccurrenceRow d.val D g j Y
      (packet9MarkedChiralityColour ∘ ω) (.inr pin)
    let Sω (ω : Fin (m+1) → Bool) (i : Fin (m+1)) :=
      (𝓕⁻ (J i (ω i)) : 𝓢(ReferenceSamplingPlane, ℂ))
    let W (ω : Fin (m+1) → Bool) (p : Fin m → ReferenceSamplingPlane) :=
      ∏ i, Sω ω i (η p i)
    let spec (ω : Fin (m+1) → Bool) (p : Fin m → ReferenceSamplingPlane) :=
      area * (W ω p * planeLeafReadout (r := 0) (f := fun _ => 0)
        (src := fun _ => m+1) (v := 0) (packet7C3Parameters D) (planeHalf_pos D) (ν ω) (μ p))
    have hSpec (ω : Fin (m+1) → Bool) : Integrable (spec ω) := by
      let : IsFiniteMeasure (ν ω).variation := complexMeasure_isFiniteMeasure_variation _
      exact (scalarProfileSpectrum_integrable D (Sω ω) (ν ω)).const_mul area
    refine (integrable_finsetSum Finset.univ (fun ω _ => hSpec ω)).congr
      (Filter.Eventually.of_forall fun p => ?_)
    have hEval (ω : Fin (m+1) → Bool) :
        spec ω p = W ω p * ∑ σ,
          (area * selectedPlaneOccurrenceFactor d.val *
            (selectedPlaneOccurrenceFamily d.val).wickSign) *
          planeRoutedReadoutTerm D g j (selectedPlaneOccurrenceFamily d.val) d.val.pick 0
            (selectedPlaneBlackColour d.val) (selectedPlaneWhiteColour d.val)
            (fun v => selectedPlaneDirections ∘ d.val.legs v) d.val.sourceSlots
            (selectedPlaneVertexInput d.val Y (packet9MarkedChiralityColour ∘ ω)) (μ p) σ := by
      let (v : Fin (d.val.r+1)) : IsFiniteMeasure
          (selectedPlaneVertexInput d.val Y (packet9MarkedChiralityColour ∘ ω) v).variation :=
        complexMeasure_isFiniteMeasure_variation _
      have hRead := packet9ReferenceOccurrenceFourier_of_historyIntegrability D g j hz d.val Y
        (packet9MarkedChiralityColour ∘ ω) (.inr pin) (μ p) (hNeutral p) (hHist d ω)
      change planeLeafReadout (r := 0) (f := fun _ => 0) (src := fun _ => m+1) (v := 0)
        (packet7C3Parameters D) (planeHalf_pos D) (ν ω) (μ p) = _ at hRead
      dsimp only [spec]
      rw [hRead]
      simp only [Finset.mul_sum, mul_assoc]
      ac_rfl
    simp only [left, hTerm, term, hEval, Finset.mul_sum]
    rw [Finset.sum_comm]
    calc
      _ = ∑ σ, ∑ col : Color, Q col p *
          ((area * selectedPlaneOccurrenceFactor d.val *
            (selectedPlaneOccurrenceFamily d.val).wickSign) *
            planeRoutedReadoutTerm D g j (selectedPlaneOccurrenceFamily d.val) d.val.pick 0
              (selectedPlaneBlackColour d.val) (selectedPlaneWhiteColour d.val)
              (fun v => selectedPlaneDirections ∘ d.val.legs v) d.val.sourceSlots
              (selectedPlaneVertexInput d.val X col) (μ p) σ) :=
        Finset.sum_congr rfl fun σ _ =>
          routeB_physicalScalarProfileMatching_eq_coupledWords D g j hz d.val Y c a k (μ p) σ
      _ = _ := Finset.sum_comm
  have hP : (∑' o : {o : Packet9MarkedOccurrence (m+1) //
      routeBMarkedScalarAllocation o.2.2.1 = key}, read o.val) = ∑ d : S, ∫ p, left d p := by
    have hRead : (∑' o : {o : Packet9MarkedOccurrence (m+1) //
        routeBMarkedScalarAllocation o.2.2.1 = key}, read o.val) =
        ∑' d : S, area * ∑ χ : Fin (m+1) → Bool,
          ∫ᵛ x, (∫ z : Plane, ∏ i, J i (χ i) (z + physical D (x (.inr i))))
            ∂[ContinuousLinearMap.mul ℝ ℂ; selectedPlaneOccurrenceRow d.val D g j Y
              (packet9MarkedChiralityColour ∘ χ) (.inr pin)] :=
      routeB_physicalScalarAllocation_eq_of_profileTransport D g pin J j Y
      {d | routeBMarkedScalarAllocation d = key}
      (routeB_markedPlaneTest_eq_physicalProfileProduct D pin J) (fun χ => by
        have hCont : Continuous (fun p : Pos 0 (m+1) × Plane =>
            ∏ i, J i (χ i) (p.2 + physical D (p.1 (.inr i)))) :=
          continuous_finsetProd _ fun i _ => (J i (χ i)).continuous.comp
            (continuous_snd.add ((physical D).continuous.comp ((continuous_apply _).comp continuous_fst)))
        obtain ⟨B,_,hBound⟩ := packet9PlaneProfileProduct_uniform (fun i => J i (χ i)) pin
        exact ⟨hCont.stronglyMeasurable.integral_prod_right'.measurable, B, fun x =>
          (norm_integral_le_integral_norm _).trans (hBound (fun i => physical D (x (.inr i)))).2⟩)
      hSum
    rw [hRead, tsum_fintype]
    apply Finset.sum_congr rfl
    intro d _
    rw [Finset.mul_sum]
    simp_rw [left, hTerm]
    exact routeB_physicalScalarShape_eq_coupledMatchingIntegral_of_historyIntegrability
      D g j hz pin d.val Y c a k (hHist d)
  let e : S × Color ≃ {o : Color × Shape // routeBMarkedScalarAllocation o.2 = key} :=
    { toFun := fun x => ⟨(x.2,x.1.val),x.1.property⟩
      invFun := fun o => (⟨o.val.2,o.property⟩,o.val.1)
      left_inv := by rintro ⟨⟨d, hk⟩, col⟩; rfl
      right_inv := by rintro ⟨⟨col, d⟩, hk⟩; rfl }
  rw [hP, ← e.tsum_eq (fun o => tested o.val), tsum_fintype, Fintype.sum_prod_type]
  change (∑ d : S, ∫ p, left d p) = ∑ d : S, ∑ col : Color, tested (col,d.val)
  simp_rw [hR]
  rw [← integral_finsetSum _ (fun d _ => hLeft d)]
  calc
    _ = ∫ p, ∑ d : S, ∑ col : Color, (-1 : ℂ)^(m+1) * row U d col p := by
      apply integral_congr_ae
      apply Filter.Eventually.of_forall
      intro p
      simp only [left, Finset.sum_comm (s := (Finset.univ : Finset S))]
      exact Finset.sum_congr rfl fun col _ => by
        simpa only [tsum_fintype, Finset.mul_sum] using hrow col p
    _ = _ := by
      rw [integral_finsetSum _ (fun d _ =>
        integrable_finsetSum _ (fun col _ => (hU d col).const_mul _))]
      apply Finset.sum_congr rfl
      intro d _
      rw [integral_finsetSum _ (fun col _ => (hU d col).const_mul _)]
      simp only [integral_const_mul]

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract
