-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBSelectedScalarChiralityMatching
public import TiltedIsing.Impl.RG.SourceTransportComparisonR
import TiltedIsing.Impl.Reference.W4B1OrdinarySector

/-! # The physical scalar profile on a fixed contracted row -/

public section

open MeasureTheory
open scoped BigOperators FourierTransform SchwartzMap
open TiltedIsing.Impl.Height TiltedIsing.Impl.Reference Packet7R1 GMT20Parameters

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract

/-- Apply the physical density couplings in each ordered source slot of an incoming word. -/
@[expose] noncomputable def routeBScalarCoupledWords
    (Y : SelectedPlaneWords) (coupling : Fin 3 → Bool → ℂ) : SelectedPlaneWords :=
  fun f m β col => ∑ ω : Fin m → Bool,
    (∏ i, coupling (col i) (ω i)) • Y f m β (packet9MarkedChiralityColour ∘ ω)

private theorem coupled_leaf (D : AdaptedInfraredCutoffData)
    {r : ℕ} {f src : Fin (r+1) → ℕ} {v : Fin (r+1)} (Y : SelectedPlaneWords)
    (β : Fin (f v) → SelectedPlaneLeg) (col : Fin (src v) → Fin 3)
    (coupling : Fin 3 → Bool → ℂ)
    (μ : Fin (f v) ⊕ Fin (src v) → ReferenceSamplingPlane) :
    planeLeafReadout (packet7C3Parameters D) (planeHalf_pos D)
      (routeBScalarCoupledWords Y coupling (f v) (src v) β col) μ =
      ∑ ω : Fin (src v) → Bool, (∏ i, coupling (col i) (ω i)) *
        planeLeafReadout (packet7C3Parameters D) (planeHalf_pos D)
          (Y (f v) (src v) β (packet9MarkedChiralityColour ∘ ω)) μ := by
  classical
  let V (ω : Fin (src v) → Bool) := Y (f v) (src v) β (packet9MarkedChiralityColour ∘ ω)
  let c (ω : Fin (src v) → Bool) := ∏ i, coupling (col i) (ω i)
  let F := planeLeafPhase (f := f) (src := src) (v := v) (packet7C3Parameters D) (planeHalf_pos D) μ
  have hF : Measurable F := measurable_planeLeafPhase _ _ _
  have hb (x : (Fin (f v) ⊕ Fin (src v)) → ℝ × ℝ) : ‖F x‖ ≤ 1 :=
    (norm_planeLeafPhase _ _ _ _).le
  letI (ω : Fin (src v) → Bool) : IsFiniteMeasure (V ω).variation :=
    complexMeasure_isFiniteMeasure_variation _
  have hInt (ω : Fin (src v) → Bool) : (c ω • V ω).Integrable F := by
    letI := complexMeasure_isFiniteMeasure_variation (c ω • V ω)
    exact Integrable.of_bound hF.aestronglyMeasurable 1 (Filter.Eventually.of_forall hb)
  change (∫ᵛ x, F x ∂[ContinuousLinearMap.mul ℝ ℂ; ∑ ω, c ω • V ω]) =
    ∑ ω, c ω * ∫ᵛ x, F x ∂[ContinuousLinearMap.mul ℝ ℂ; V ω]
  rw [VectorMeasure.integral_finsetSum_vectorMeasure (s := Finset.univ) (fun ω _ => hInt ω)]
  exact Finset.sum_congr rfl fun ω _ => integral_complex_smul_vectorMeasure _ _ _ hF hb

private theorem transported_inverseFourier_sum (coupling : Fin 3 → Bool → ℂ)
    (a : EdgeSourceProfiles) (k : ℕ+) (ω : Bool) (p : ReferenceSamplingPlane) :
    (𝓕⁻ (packet9TransportedSourceR coupling a k ω) : 𝓢(ReferenceSamplingPlane, ℂ)) p =
      ∑ col : Fin 3, coupling col ω *
        (𝓕⁻ (packet9TransportedSourceR (fun r _ => if r = col then 1 else 0) a k true) :
          𝓢(ReferenceSamplingPlane, ℂ)) p := by
  have hProfile : packet9TransportedSourceR coupling a k ω =
      ∑ col : Fin 3, coupling col ω •
        packet9TransportedSourceR (fun r _ => if r = col then 1 else 0) a k true := by
    ext x
    simp [packet9TransportedSourceR, packet9TransportedSource_apply,
      SchwartzMap.compCLMOfContinuousLinearEquiv_apply, mul_assoc]
  rw [hProfile, FourierTransform.fourierInv_sum]
  simp only [FourierTransform.fourierInv_smul, sum_apply, smul_apply, smul_eq_mul]

/-- At each common pick and matching, the physical chirality test has one area factor.
Expand its inverse-Fourier profiles into the exact single-colour tests used on the restored
side. The source couplings then act on the ordered physical predecessor words. -/
theorem routeB_physicalScalarProfileMatching_eq_coupledWords
    (D : AdaptedInfraredCutoffData) (g : ℂ) (j : ℕ) (hz : ‖nativeStepRatio D g j‖ ≤ 1 / 2)
    {m : ℕ} (d : SelectedPlaneShape (m := m) (Fin.elim0 : Fin 0 → SelectedPlaneLeg))
    (Y : SelectedPlaneWords) (c : Fin 3 → Fin 2 → ℂ) (a : Fin m → EdgeSourceProfiles) (k : ℕ+)
    (κ : Fin 0 ⊕ Fin m → ReferenceSamplingPlane) (σ : Equiv.Perm (Fin d.q)) :
    let A := selectedPlaneOccurrenceFamily d
    let dirs v := selectedPlaneDirections ∘ d.legs v
    let C := packet9ChiralityTransport D c
    let Q (col : Fin m → Fin 3) :=
      ∏ i, (𝓕⁻ (packet9TransportedSourceR (fun r _ => if r = col i then 1 else 0) (a i) k true) :
          𝓢(ReferenceSamplingPlane, ℂ)) (κ (.inr i))
    let w := ((packet7InitialRadius D / 2 : ℝ) : ℂ)^2 * selectedPlaneOccurrenceFactor d * A.wickSign
    let read (U : SelectedPlaneWords) (col : Fin m → Fin 3) :=
      w * planeRoutedReadoutTerm D g j A d.pick 0 (selectedPlaneBlackColour d)
        (selectedPlaneWhiteColour d) dirs d.sourceSlots (selectedPlaneVertexInput d U col) κ σ
    (∑ ω : Fin m → Bool, (∏ i, (𝓕⁻ (packet9TransportedSourceR C (a i) k (ω i)) :
          𝓢(ReferenceSamplingPlane, ℂ)) (κ (.inr i))) * read Y (packet9MarkedChiralityColour ∘ ω)) =
      ∑ col, Q col * read (routeBScalarCoupledWords Y C) col := by
  classical
  intro A dirs C Q w read
  have hTerm (col : Fin m → Fin 3) :
      (∑ ω : Fin m → Bool, (∏ i, C (col i) (ω i)) * read Y (packet9MarkedChiralityColour ∘ ω)) =
      read (routeBScalarCoupledWords Y C) col := by
    by_cases hc : (diracWickContractionGraph A.blackVertex A.whiteVertex σ).reachableSetoid = ⊤
    · by_cases hm : ∀ e, selectedPlaneBlackColour d (σ e) = selectedPlaneWhiteColour d e
      · dsimp only [read]
        rw [routeB_scalarMatching_chiralitySum_eq_orderedLeaves D g j hz d Y col C κ σ w hc hm]
        unfold planeRoutedReadoutTerm
        rw [dite_eq_left hc, dite_eq_left hm]
        simp only [selectedPlaneVertexInput, coupled_leaf]
        rfl
      · simp only [read, planeRoutedReadoutTerm, dite_eq_left hc, dite_eq_right hm, mul_zero,
          Finset.sum_const_zero]
    · simp only [read, planeRoutedReadoutTerm, dite_eq_right hc, mul_zero, Finset.sum_const_zero]
  let F (i : Fin m) (col : Fin 3) :=
    (𝓕⁻ (packet9TransportedSourceR (fun r _ => if r = col then 1 else 0) (a i) k true) :
      𝓢(ReferenceSamplingPlane, ℂ)) (κ (.inr i))
  have hExpand (ω : Fin m → Bool) :
      (∏ i, (𝓕⁻ (packet9TransportedSourceR C (a i) k (ω i)) :
          𝓢(ReferenceSamplingPlane, ℂ)) (κ (.inr i))) =
      ∑ col : Fin m → Fin 3, (∏ i, C (col i) (ω i)) * Q col := by
    trans ∏ i, ∑ col, C col (ω i) * F i col
    · exact Finset.prod_congr rfl fun i _ => transported_inverseFourier_sum C (a i) k (ω i) _
    · rw [Fintype.prod_sum]
      exact Finset.sum_congr rfl fun col _ => Finset.prod_mul_distrib
  simp only [hExpand, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun col _ => ?_
  rw [← hTerm col, Finset.mul_sum]
  exact Finset.sum_congr rfl fun ω _ => by
    dsimp only [Q]
    ac_rfl

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract
