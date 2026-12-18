-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBSelectedScalarProfileMatching
public import TiltedIsing.Impl.RG.RouteBReferenceOccurrenceFourier
public import TiltedIsing.Impl.RG.RouteBReferenceProfileFourier
import TiltedIsing.Impl.Reference.PlaneLeafBound

/-! # The normalized physical shape read on common scalar matching rows -/

public section

open MeasureTheory
open scoped BigOperators FourierTransform SchwartzMap
open TiltedIsing.Impl.Height TiltedIsing.Impl.Reference Packet7R1 GMT20Parameters

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract

private theorem scalarProfileSpectrum_integrable
    (D : AdaptedInfraredCutoffData) {n : ℕ} (S : Fin (n+1) → 𝓢(ReferenceSamplingPlane, ℂ))
    (ν : VectorMeasure (Pos 0 (n+1)) ℂ) [IsFiniteMeasure ν.variation] :
    let η (p : Fin n → ReferenceSamplingPlane) := Fin.cons (-∑ i, p i) p
    let κ (p : Fin n → ReferenceSamplingPlane) :=
      Sum.elim (Fin.elim0 : Fin 0 → ReferenceSamplingPlane) (η p)
    Integrable (fun p => (∏ i, S i (η p i)) *
      planeLeafReadout (r := 0) (f := fun _ => 0) (src := fun _ => n+1) (v := 0)
        (packet7C3Parameters D) (planeHalf_pos D) ν (κ p)) := by
  intro η κ
  let W (p : Fin n → ReferenceSamplingPlane) := ∏ i, S i (η p i)
  have hκ : Continuous κ := by
    apply continuous_pi
    intro i
    rcases i with i | i
    · exact Fin.elim0 i
    · dsimp only [κ, Sum.elim_inr, η]
      cases i using Fin.cases with
      | zero =>
        exact (continuous_finsetSum Finset.univ fun (l : Fin n) _ =>
          (continuous_apply l : Continuous (fun p : Fin n → ReferenceSamplingPlane => p l))).neg
      | succ i =>
        exact (continuous_apply i : Continuous (fun p : Fin n → ReferenceSamplingPlane => p i))
  have hProd : Integrable (fun p : Fin n → ReferenceSamplingPlane => ∏ i, ‖S i.succ (p i)‖) := by
    rw [volume_pi]
    exact Integrable.fintype_prod fun (i : Fin n) => (S i.succ).integrable.norm
  have hCont : Continuous W :=
    continuous_finsetProd _ fun i _ =>
      (S i).continuous.comp ((continuous_apply (.inr i : Fin 0 ⊕ Fin (n+1))).comp hκ)
  have hWeight : Integrable W := by
    refine (hProd.const_mul (SchwartzMap.seminorm ℝ 0 0 (S 0))).mono' hCont.aestronglyMeasurable
      (Filter.Eventually.of_forall fun p => ?_)
    simp only [W, η, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ, norm_mul, Complex.norm_prod]
    exact mul_le_mul_of_nonneg_right (SchwartzMap.norm_le_seminorm ℝ (S 0) _)
      (Finset.prod_nonneg fun _ _ => norm_nonneg _)
  have hRead := continuous_planeLeafReadout
    (r := 0) (f := fun _ => 0) (src := fun _ => n+1) (v := 0)
    (packet7C3Parameters D) (planeHalf_pos D) ν
  exact hWeight.mul_bdd (hRead.comp hκ).aestronglyMeasurable
    (c := ν.variation.real Set.univ)
    (Filter.Eventually.of_forall fun p => norm_planeLeafReadout_le
      (r := 0) (f := fun _ => 0) (src := fun _ => n+1) (v := 0) _ _ ν (κ p))

/-- Sum the selected chiralities of the physical profile read at one shape on the actual
history measures. The resulting Fourier integral uses the single-colour profiles at
the same ordered source slots and reads the coupled physical words at each matching. -/
theorem routeB_physicalScalarShape_eq_coupledMatchingIntegral_of_historyIntegrability
    (D : AdaptedInfraredCutoffData) (g : ℂ) (j : ℕ) (hz : ‖nativeStepRatio D g j‖ ≤ 1 / 2)
    {n : ℕ} (pin : Fin (n+1))
    (d : SelectedPlaneShape (m := n+1) (Fin.elim0 : Fin 0 → SelectedPlaneLeg))
    (Y : SelectedPlaneWords) (c : Fin 3 → Fin 2 → ℂ) (a : Fin (n+1) → EdgeSourceProfiles)
    (k : ℕ+) :
    let A := selectedPlaneOccurrenceFamily d
    let dirs v := selectedPlaneDirections ∘ d.legs v
    let C := packet9ChiralityTransport D c
    let J (ω : Fin (n+1) → Bool) i := packet9TransportedSourceR C (a i) k (ω i)
    let η (p : Fin n → ReferenceSamplingPlane) := Fin.cons (-∑ i, p i) p
    let κ (p : Fin n → ReferenceSamplingPlane) :=
      Sum.elim (Fin.elim0 : Fin 0 → ReferenceSamplingPlane) (η p)
    let Q (col : Fin (n+1) → Fin 3) (p : Fin n → ReferenceSamplingPlane) :=
      ∏ i, (𝓕⁻ (packet9TransportedSourceR (fun r _ => if r = col i then 1 else 0) (a i) k true) :
          𝓢(ReferenceSamplingPlane, ℂ)) (η p i)
    let area := ((packet7InitialRadius D / 2 : ℝ) : ℂ)^2
    let w := area * selectedPlaneOccurrenceFactor d * A.wickSign
    let read (U : SelectedPlaneWords) (col : Fin (n+1) → Fin 3) (p : Fin n → ReferenceSamplingPlane)
        (σ : Equiv.Perm (Fin d.q)) :=
      w * planeRoutedReadoutTerm D g j A d.pick 0 (selectedPlaneBlackColour d)
        (selectedPlaneWhiteColour d) dirs d.sourceSlots (selectedPlaneVertexInput d U col) (κ p) σ
    let row (ω : Fin (n+1) → Bool) :=
      selectedPlaneOccurrenceRow d D g j Y (packet9MarkedChiralityColour ∘ ω) (.inr pin)
    (∀ ω (H : histories d),
      Integrable (fun y : PlacedBlocks d.fields d.sources × (Fin H.1.val.toList.length → ℝ × ℝ) =>
        selectedPlaneOccurrenceFactor d * planeHistoryDensityAt D g j A d.pick (selectedPlaneBlackColour d)
          (selectedPlaneWhiteColour d) dirs H.1.val H.2.val
          (nativePositionHistoryPlacement A d.pick H 0 y.1 y.2))
        ((referenceUV_coefficientProduct
          (selectedPlaneVertexInput d Y (packet9MarkedChiralityColour ∘ ω))).variation.prod
          (Measure.pi fun _ => (volume : Measure (ℝ × ℝ))))) →
    (∑ ω, area * ∫ᵛ x, (∫ z : Plane, ∏ i, J ω i (z + physical D (x (.inr i))))
      ∂[ContinuousLinearMap.mul ℝ ℂ; row ω]) =
      ∫ p : Fin n → ReferenceSamplingPlane,
        ∑ col, Q col p * ∑ σ, read (routeBScalarCoupledWords Y C) col p σ := by
  classical
  intro A dirs C J η κ Q area w read row hHist
  let S (ω : Fin (n+1) → Bool) (i : Fin (n+1)) :=
    (𝓕⁻ (J ω i) : 𝓢(ReferenceSamplingPlane, ℂ))
  let W (ω : Fin (n+1) → Bool) (p : Fin n → ReferenceSamplingPlane) := ∏ i, S ω i (η p i)
  let V (ω : Fin (n+1) → Bool) (p : Fin n → ReferenceSamplingPlane) :=
    planeLeafReadout (r := 0) (f := fun _ => 0) (src := fun _ => n+1) (v := 0)
      (packet7C3Parameters D) (planeHalf_pos D) (row ω) (κ p)
  let (ω : Fin (n+1) → Bool) : IsFiniteMeasure (row ω).variation :=
    complexMeasure_isFiniteMeasure_variation _
  have hSpectral (ω : Fin (n+1) → Bool) : Integrable (fun p => area * (W ω p * V ω p)) :=
    (scalarProfileSpectrum_integrable D (S ω) (row ω)).const_mul area
  have hProfile (ω : Fin (n+1) → Bool) :
      (∫ᵛ x, (∫ z : Plane, ∏ i, J ω i (z + physical D (x (.inr i))))
        ∂[ContinuousLinearMap.mul ℝ ℂ; row ω]) = ∫ p, W ω p * V ω p :=
    packet9RouteB_planeProfilePairing_eq_neutralFourier D (J ω) (row ω)
  have hMatching (ω : Fin (n+1) → Bool) (p : Fin n → ReferenceSamplingPlane) :
      area * (W ω p * V ω p) = W ω p * ∑ σ, read Y (packet9MarkedChiralityColour ∘ ω) p σ := by
    have hNeutral : ∑ i, κ p i = 0 := by
      simp [κ, η, Fintype.sum_sum_type, Fin.sum_univ_succ]
    let (v : Fin (d.r+1)) : IsFiniteMeasure
        (selectedPlaneVertexInput d Y (packet9MarkedChiralityColour ∘ ω) v).variation :=
      complexMeasure_isFiniteMeasure_variation _
    have hRead := packet9ReferenceOccurrenceFourier_of_historyIntegrability D g j hz d Y
      (packet9MarkedChiralityColour ∘ ω) (.inr pin) (κ p) hNeutral (hHist ω)
    change V ω p = _ at hRead
    rw [hRead]
    simp only [read, ← Finset.mul_sum, mul_assoc, w]
    ac_rfl
  simp only [hProfile, ← integral_const_mul]
  rw [← integral_finsetSum _ (fun ω _ => hSpectral ω)]
  apply integral_congr_ae
  refine Filter.Eventually.of_forall fun p => ?_
  simp only [hMatching, Finset.mul_sum]
  rw [Finset.sum_comm]
  calc
    _ = ∑ σ, ∑ col, Q col p * read (routeBScalarCoupledWords Y C) col p σ :=
      Finset.sum_congr rfl fun σ _ =>
        routeB_physicalScalarProfileMatching_eq_coupledWords D g j hz d Y c a k (κ p) σ
    _ = _ := Finset.sum_comm

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract
