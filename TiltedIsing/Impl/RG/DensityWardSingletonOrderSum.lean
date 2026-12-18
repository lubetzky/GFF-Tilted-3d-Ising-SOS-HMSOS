-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.DensityWardReceivingHistory
public import TiltedIsing.Impl.RG.DensityTransferHistoryRouting
import all TiltedIsing.Impl.RG.DensityWardReceivingHistory
public import TiltedIsing.Impl.RG.DensityTransferIndexedChildReadout
public import TiltedIsing.Impl.Reference.ContinuumReceivingMeasureSum

public section

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG TiltedIsing.Impl.Grassmann GMT20Parameters TwoBlock
open MeasureTheory Set
open scoped ENNReal

/-- The actual Ward singleton shell is the signed sum of the native
terminal orders with separate and already joined source slots. The two
families use the same inverse area and the same receiving divisor. -/
theorem wardSingletonShell_area_hasSum_of_nativeOrders
    (D : AdaptedInfraredCutoffData) (g : ℂ) (L : ℝ) (w₁ w₂ : ℤˣ)
    (n : ℤ × ℤ) (j : ℕ) (hVac : nativeReceivingVacuum D g L j ≠ 0) :
    let c := packet7InitialRadius D
    let a₁ := Pi.single (-n) (1 : ℂ)
    let a₂ := Pi.single n (1 : ℂ)
    let A := packet7C3WardAbsorbedMarks D g L w₁ w₂ a₁ a₂ j
    let C := nativeReceivingCovariance D g L j
    let V := p8Exponent D g L j
    let divide := rescaleEven (m := irDim c L) (nativeDivisor D g j)⁻¹
    parityMap _ A.1 = A.1 → parityMap _ A.2.1 = A.2.1 → parityMap _ A.2.2 = A.2.2 →
    scalarPart (substitute V) = 0 →
    Summable (fun r => ‖firstSourceOrdinaryLogCoefficient
      (firstSourceExternalMomentSeries (scalarPart ∘ₗ partialWick C) (substitute V)) r‖) →
    HasSum (fun r => ((L : ℂ)^2)⁻¹ *
      (p8Graph c L C r (n := r+1)
        (Fin.addCases (m := r) (n := 2) (fun _ => V)
          (fun k => if k = 0 then divide A.1 else divide A.2.1)) scalarPart +
        p8Graph c L C r (Fin.lastCases (divide A.2.2) (fun _ : Fin r => V)) scalarPart))
      (((L : ℂ)^2)⁻¹ * packet7C3WardTestedShellScalar D g L w₁ w₂ a₁ a₂ j) := by
  intro c a₁ a₂ A C V divide h₁ h₂ h₁₂ hZero hLog
  have hSeparate := p8Terminal_sum_of_vacuumLog D g L j A.1 A.2.1 h₁ h₂ hVac hZero hLog scalarPart
  have hJoined := p8Joint_sum D g L j A.2.1 A.2.2 h₁₂ hVac hZero hLog scalarPart
  have hRead : packet7C3WardTestedShellScalar D g L w₁ w₂ a₁ a₂ j =
      scalarPart (nativeReceivingMixed D g L j A.2.1 (A.1, 0)) +
        scalarPart (nativeReceivingMixed D g L j A.2.1 (0, A.2.2)) := by
    change scalarPart (packet7C3WardAbsorbedWeight D g L j A).mixedLog = _
    rw [show A = (A.1, A.2.1, A.2.2) from rfl, wardAbsorbedWeight_eq_nativeReceivingMarkedWeight,
      ← nativeReceivingMixed_eq_markedWeightMixedLog]
    rw [show (A.1, A.2.2) = (A.1, 0) + (0, A.2.2) by simp, map_add, map_add]
  rw [hRead]
  exact (hSeparate.add hJoined).mul_left _

private theorem indexedFourier_hasSum_coefficientSum
    (μ : ℕ → VectorMeasure ((Fin 0 ⊕ Fin 2) → ℝ × ℝ) ℂ)
    (hμ : (∑' r, (μ r).variation univ) ≠ ⊤)
    (v : Fin 0 ⊕ Fin 2 → ℝ × ℝ) :
    HasSum (fun r => p8IndexedFourierChildReadout (μ r) v)
      (p8IndexedFourierChildReadout (referenceUV_sumCoefficients μ hμ) v) := by
  classical
  let F (x : ((Fin 0 ⊕ Fin 2) → ℝ × ℝ)) := ∏ k, o4WardSamplingPhase (v k) (x k)
  have hF : Measurable F := by
    apply Finset.measurable_prod
    intro k _
    exact (o4WardSamplingPhase_continuous (v k)).measurable.comp (measurable_pi_apply k)
  have hBound (x : ((Fin 0 ⊕ Fin 2) → ℝ × ℝ)) : ‖F x‖ ≤ 1 := by
    simp only [F, norm_prod, o4WardSamplingPhase_norm, Finset.prod_const_one, le_rfl]
  exact hasSum_receivingMeasureSum_integral μ hμ F hF hBound

/-- The full tuple family defines an anchored measure when its variation
is summable. The same measure works at every opposite-transfer sample. -/
theorem exists_wardAnchoredFourierSum_of_variation {I : Type*}
    (row : I → VectorMeasure ((Fin 0 ⊕ Fin 2) → ℝ × ℝ) ℂ)
    (hMass : (∑' a, (row a).variation univ) ≠ ⊤) :
    ∃ μ : VectorMeasure ((Fin 0 ⊕ Fin 2) → ℝ × ℝ) ℂ,
      μ.variation univ ≤ ∑' a, (row a).variation univ ∧
      ∀ v, HasSum (fun a => p8IndexedFourierChildReadout (row a) v)
        (p8IndexedFourierChildReadout μ v) := by
  classical
  let m (a : I) := (row a).variation univ
  let S := Function.support m
  have hCount : S.Countable := Summable.countable_support_ennreal hMass
  letI : Countable S := hCount.to_subtype
  obtain ⟨e, he⟩ := exists_injective_nat S
  let rows : ℕ → VectorMeasure ((Fin 0 ⊕ Fin 2) → ℝ × ℝ) ℂ :=
    Function.extend e (fun a : S => row a.val) 0
  have hAt (a : S) : rows (e a) = row a.val := he.extend_apply _ _ _
  have hZero (n : ℕ) (hn : n ∉ range e) : rows n = 0 := Function.extend_apply' _ _ _ hn
  have hOutside (a : I) (ha : a ∉ range (Subtype.val : S → I)) : row a = 0 := by
    have hm : m a = 0 := by
      by_contra hm
      exact ha ⟨⟨a, hm⟩, rfl⟩
    ext E : 1
    have h := (VectorMeasure.enorm_measure_le_variation (row a) E).trans (measure_mono (subset_univ E))
    change ‖row a E‖ₑ ≤ m a at h
    simpa only [hm, nonpos_iff_eq_zero, enorm_eq_zero, VectorMeasure.zero_apply] using h
  have hTsum : (∑' n, (rows n).variation univ) = (∑' a, m a) := by
    have hSupport : Function.support (fun n => (rows n).variation univ) ⊆ range e :=
      Function.support_subset_iff'.2 (fun n hn => by simp [hZero n hn])
    rw [← he.tsum_eq hSupport]
    simp only [Function.comp_apply, hAt]
    exact tsum_subtype_eq_of_support_subset (show Function.support m ⊆ S from le_rfl)
  have hFinite : (∑' n, (rows n).variation univ) ≠ ⊤ := by rw [hTsum]; exact hMass
  refine ⟨referenceUV_sumCoefficients rows hFinite, ?_, ?_⟩
  · exact ((referenceUV_sumCoefficients_variation_le rows hFinite) univ).trans_eq
      ((Measure.sum_apply _ MeasurableSet.univ).trans hTsum)
  · intro v
    have hNat := indexedFourier_hasSum_coefficientSum rows hFinite v
    have hSub := ((he.hasSum_iff (fun n hn => by
      simp [hZero n hn, p8IndexedFourierChildReadout])).mpr hNat).congr_fun
      (fun a => by rw [Function.comp_apply, hAt])
    apply ((Subtype.val_injective (p := fun a => a ∈ S)).hasSum_iff (fun a ha => by
      simp [hOutside a ha, p8IndexedFourierChildReadout])).mp
    exact hSub

/-- Under summable variation, the signed separate and joined order
measures give the singleton scalar on its literal opposite-transfer test. -/
theorem wardSingletonShell_area_eq_fourier_sumCoefficients
    (D : AdaptedInfraredCutoffData) (g : ℂ) (L : ℝ) (w₁ w₂ : ℤˣ)
    (n : ℤ × ℤ) (j : ℕ) (hVac : nativeReceivingVacuum D g L j ≠ 0)
    (μ : ℕ → VectorMeasure (((Fin 0 ⊕ Fin 2) → ℝ × ℝ)) ℂ) (hμ : (∑' r, (μ r).variation univ) ≠ ⊤) :
    let c := packet7InitialRadius D
    let p := packet7C3WardPeriodicMode (c/2*L) n
    let v : Fin 0 ⊕ Fin 2 → ℝ × ℝ := Sum.elim Fin.elim0 (fun l => if l = 0 then -p else p)
    let a₁ := Pi.single (-n) (1 : ℂ)
    let a₂ := Pi.single n (1 : ℂ)
    let A := packet7C3WardAbsorbedMarks D g L w₁ w₂ a₁ a₂ j
    let C := nativeReceivingCovariance D g L j
    let V := p8Exponent D g L j
    let divide := rescaleEven (m := irDim c L) (nativeDivisor D g j)⁻¹
    parityMap _ A.1 = A.1 → parityMap _ A.2.1 = A.2.1 → parityMap _ A.2.2 = A.2.2 →
    scalarPart (substitute V) = 0 →
    Summable (fun r => ‖firstSourceOrdinaryLogCoefficient
      (firstSourceExternalMomentSeries (scalarPart ∘ₗ partialWick C) (substitute V)) r‖) →
    (∀ r, p8IndexedFourierChildReadout (μ r) v = ((L : ℂ)^2)⁻¹ *
      (p8Graph c L C r (n := r+1)
        (Fin.addCases (m := r) (n := 2) (fun _ => V)
          (fun k => if k = 0 then divide A.1 else divide A.2.1)) scalarPart +
        p8Graph c L C r (Fin.lastCases (divide A.2.2) (fun _ : Fin r => V)) scalarPart)) →
    ((L : ℂ)^2)⁻¹ * packet7C3WardTestedShellScalar D g L w₁ w₂ a₁ a₂ j =
      p8IndexedFourierChildReadout (referenceUV_sumCoefficients μ hμ) v := by
  classical
  intro c p v a₁ a₂ A C V divide h₁ h₂ h₁₂ hZero hLog hRead
  have hFourier := indexedFourier_hasSum_coefficientSum μ hμ v
  have hShell := wardSingletonShell_area_hasSum_of_nativeOrders D g L w₁ w₂ n j hVac
    h₁ h₂ h₁₂ hZero hLog
  exact hShell.unique (hFourier.congr_fun fun r => (hRead r).symm)

end TiltedIsing.Impl.Reference.Packet7R1
