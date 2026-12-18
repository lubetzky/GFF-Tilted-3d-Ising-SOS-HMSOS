-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBReferenceKineticActivity
import TiltedIsing.Impl.RG.ReferencePlanarIncomingMass

/-! # Route B engineering price across a plane shell -/

public section

open MeasureTheory
open TiltedIsing.Impl.Reference TiltedIsing.Impl.Reference.Packet7R1
open scoped BigOperators ENNReal

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract

private theorem norm_divisor_le {z : ℂ} {C : ℝ} (hC : 0 < C) (hz : ‖z‖ ≤ 1 - C⁻¹) :
    ‖(1+z)⁻¹‖ ≤ C := by
  have h := norm_sub_le (1 + z) z
  rw [add_sub_cancel_right, norm_one] at h
  rw [norm_inv]
  exact inv_le_of_inv_le₀ hC (by linarith)

private theorem dividedActivity_next_le_of_fieldReserve
    (D : AdaptedInfraredCutoffData) (g : ℝ) (j M : ℕ) (κ a A δ : ℝ)
    (hκ : 0 ≤ κ) (hA : 0 ≤ A) (hδ : 0 ≤ δ)
    (hPrice : A^2 * ‖(1 + nativeStepRatio D g (j+1))⁻¹‖ ≤ 2*a^2)
    (V : SelectedPlaneWords) (f m : ℕ)
    (β : Fin f → SelectedPlaneLeg) (col : Fin m → Fin 3) :
    boundedSourceInputActivity M κ A δ (j+1) (fun f m β col =>
      (1 + nativeStepRatio D g (j+1))⁻¹ ^ (f / 2) • V f m β col) ⟨f,m,β,col⟩ ≤
      ENNReal.ofReal (4 * (1/2 : ℝ)^(ordinaryJetOrder (selectedPlaneDirections ∘ β) + m)) *
        boundedSourceInputActivity M κ a δ j V ⟨f,m,β,col⟩ := by
  let R := ((2 : ℝ)^j)⁻¹
  let T := ((2 : ℝ)^(j+1))⁻¹
  let K := ordinaryJetOrder (selectedPlaneDirections ∘ β) + m
  let d := (1 + nativeStepRatio D g (j+1))⁻¹
  have hR : 0 < R := by unfold R; positivity
  have hT : 0 < T := by unfold T; positivity
  have hHalf : T = (1/2 : ℝ) * R := by
    unfold T R
    rw [pow_succ, mul_inv, mul_comm, one_div]
  unfold boundedSourceInputActivity
  dsimp only
  split_ifs with h
  · let : Nonempty (Fin f ⊕ Fin m) := ⟨.inl ⟨0,h.2.1⟩⟩
    have hWeight (y : Pos f m) : referencePlanar_steinerWeight κ (T • y) ≤
        referencePlanar_steinerWeight κ (R • y) := by
      simpa only [← Pi.smul_def, smul_smul, ← hHalf] using
        referencePlanar_p115_steinerWeight_smul_le (1/2) κ (by norm_num) (by norm_num) hκ (R • y)
    have hField : (A * Real.sqrt T)^f * ‖d‖^(f/2) ≤ (a * Real.sqrt R)^f := by
      obtain ⟨k, hk⟩ := h.1
      have hf : f / 2 = k := by omega
      have he : f = 2*k := by omega
      rw [hf, he, pow_mul, pow_mul]
      rw [← mul_pow]
      apply pow_le_pow_left₀ (by positivity)
      rw [mul_pow, mul_pow, Real.sq_sqrt hT.le, Real.sq_sqrt hR.le]
      calc
        A^2 * T * ‖d‖ = (A^2 * ‖d‖) * (R/2) := by rw [hHalf]; ring
        _ ≤ (2*a^2) * (R/2) := mul_le_mul_of_nonneg_right hPrice (by positivity)
        _ = a^2 * R := by ring
    change ENNReal.ofReal ((A * Real.sqrt T)^f * T^K / T^2 * δ^m / m.factorial) *
        (∫⁻ y, referencePlanar_steinerWeight κ (T • y)
          ∂(d^(f/2) • V f m β col).variation) ≤
      ENNReal.ofReal (4 * (1/2 : ℝ)^K) *
        (ENNReal.ofReal ((a * Real.sqrt R)^f * R^K / R^2 * δ^m / m.factorial) *
          ∫⁻ y, referencePlanar_steinerWeight κ (R • y) ∂(V f m β col).variation)
    rw [VectorMeasure.variation_smul, lintegral_smul_measure]
    change _ * (‖d^(f/2)‖ₑ * _) ≤ _
    rw [← mul_assoc, ← mul_assoc,
      ← ofReal_norm, norm_pow, ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_mul (by positivity)]
    apply mul_le_mul' _ (lintegral_mono hWeight)
    apply ENNReal.ofReal_le_ofReal
    calc
      _ = ((A * Real.sqrt T)^f * ‖d‖^(f/2)) * (T^K / T^2 * δ^m / m.factorial) := by ring
      _ ≤ (a * Real.sqrt R)^f * (T^K / T^2 * δ^m / m.factorial) :=
        mul_le_mul_of_nonneg_right hField (by positivity)
      _ = _ := by
        rw [hHalf, mul_pow]
        field_simp
        ring
  · simp

/-- Halving the shell scale pays the field divisor at the same field
price. The remaining engineering factor is four times the half-scale
gain for the outgoing jets and source slots. -/
theorem packet9RouteBReference_dividedActivity_next_le
    (D : AdaptedInfraredCutoffData) (g : ℝ) (j M : ℕ) (κ A δ : ℝ)
    (hκ : 0 ≤ κ) (hA : 0 ≤ A) (hδ : 0 ≤ δ)
    (hz : ‖nativeStepRatio D g (j+1)‖ ≤ 1/2)
    (V : SelectedPlaneWords) (f m : ℕ)
    (β : Fin f → SelectedPlaneLeg) (col : Fin m → Fin 3) :
    boundedSourceInputActivity M κ A δ (j+1) (fun f m β col =>
      (1 + nativeStepRatio D g (j+1))⁻¹ ^ (f / 2) • V f m β col) ⟨f,m,β,col⟩ ≤
      ENNReal.ofReal (4 * (1/2 : ℝ)^(ordinaryJetOrder (selectedPlaneDirections ∘ β) + m)) *
        boundedSourceInputActivity M κ A δ j V ⟨f,m,β,col⟩ := by
  refine dividedActivity_next_le_of_fieldReserve D g j M κ A A δ hκ hA hδ ?_ V f m β col
  have hd := norm_divisor_le (C := 2) (by norm_num)
    (show ‖nativeStepRatio D g (j+1)‖ ≤ 1 - (2:ℝ)⁻¹ by
      rw [show 1 - (2:ℝ)⁻¹ = 1/2 by norm_num]
      exact hz)
  exact (mul_le_mul_of_nonneg_left hd (sq_nonneg A)).trans_eq (mul_comm _ _)

private theorem preparedDegreeSum_next_le_of_fieldReserve
    (D : AdaptedInfraredCutoffData) (g : ℝ) (j M m : ℕ) (κ a A : ℝ)
    (hκ : 0 ≤ κ) (hA : 0 ≤ A) (hz : ‖nativeStepRatio D g (j+1)‖ ≤ 1/2)
    (hPrice : A^2 * ‖(1 + nativeStepRatio D g (j+1))⁻¹‖ ≤ 2*a^2)
    (V : SelectedPlaneWords) :
    (∑' f, ∑' z : (Fin f → SelectedPlaneLeg) × (Fin m → Fin 3),
      boundedSourceInputActivity M κ A 1 (j+1) (prepared D g (j+1) V) ⟨f,m,z⟩) ≤
      ENNReal.ofReal (4 * (1/2 : ℝ)^m) *
        (∑' f, ∑' z : (Fin f → SelectedPlaneLeg) × (Fin m → Fin 3),
          boundedSourceInputActivity M κ a 1 j V ⟨f,m,z⟩) +
      if m = 0 then ENNReal.ofReal (8 * A^2 * ‖nativeStepRatio D g (j+1)‖) else 0 := by
  let c := ENNReal.ofReal (4 * (1/2 : ℝ)^m)
  let N : SelectedPlaneWords := fun f m β col =>
    (1 + nativeStepRatio D g (j+1))⁻¹ ^ (f/2) • V f m β col
  let K := selectedP180KineticSubtraction D g (j+1)
  let e (j : ℕ) (W : SelectedPlaneWords) (p : PlaneInputIndex) :=
    boundedSourceInputActivity M κ A 1 j W p
  have hPoint (f : ℕ) (z : (Fin f → SelectedPlaneLeg) × (Fin m → Fin 3)) :
      e (j+1) (prepared D g (j+1) V) ⟨f,m,z⟩ ≤
        c * boundedSourceInputActivity M κ a 1 j V ⟨f,m,z⟩ + e (j+1) K ⟨f,m,z⟩ := by
    have hPrep : prepared D g (j+1) V f m z.1 z.2 = N f m z.1 z.2 + K f m z.1 z.2 := by
      simp [N, K, selectedP180KineticSubtraction, prepared, sub_eq_add_neg]
    have hAdd : e (j+1) (prepared D g (j+1) V) ⟨f,m,z⟩ ≤
        e (j+1) N ⟨f,m,z⟩ + e (j+1) K ⟨f,m,z⟩ := by
      unfold e boundedSourceInputActivity
      dsimp only
      split_ifs
      · rw [hPrep]
        refine (mul_le_mul' le_rfl (lintegral_mono' VectorMeasure.variation_add_le le_rfl)).trans_eq ?_
        rw [lintegral_add_measure, mul_add]
      · simp
    refine hAdd.trans (add_le_add_left ?_ _)
    have hDiv := dividedActivity_next_le_of_fieldReserve D g j M κ a A 1
      hκ hA zero_le_one hPrice V f m z.1 z.2
    refine hDiv.trans (mul_le_mul' ?_ le_rfl)
    refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left ?_ (by norm_num))
    exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
  have hKZero (f t : ℕ) (z : (Fin f → SelectedPlaneLeg) × (Fin t → Fin 3))
      (h : f ≠ 2 ∨ t ≠ 0) : e (j+1) K ⟨f,t,z⟩ = 0 := by
    have hK : K f t z.1 z.2 = 0 := by
      rcases f with _ | _ | _ | f
      · simp [K, selectedP180KineticSubtraction, prepared]
      · simp [K, selectedP180KineticSubtraction, prepared]
      · have ht : t ≠ 0 := h.resolve_left (by decide)
        cases t with
        | zero => exact (ht rfl).elim
        | succ t => simp [K, selectedP180KineticSubtraction, prepared]
      · simp [K, selectedP180KineticSubtraction, prepared]
    unfold e boundedSourceInputActivity
    dsimp only
    simp only [hK, VectorMeasure.variation_zero, lintegral_zero_measure, mul_zero, ite_self]
  have hKSum :
      (∑' f, ∑' z : (Fin f → SelectedPlaneLeg) × (Fin m → Fin 3), e (j+1) K ⟨f,m,z⟩) ≤
        if m = 0 then ENNReal.ofReal (8 * A^2 * ‖nativeStepRatio D g (j+1)‖) else 0 := by
    by_cases hm : m = 0
    · subst m
      rw [ite_eq_left rfl, tsum_eq_single 2 (fun f hf => by
        simp only [hKZero f 0 _ (Or.inl hf), tsum_zero])]
      exact packet9RouteBReferenceKinetic_activity_le_of_ratio D g κ A M (j+1) hz
    · simp only [hKZero _ _ _ (Or.inr hm), tsum_zero, ite_eq_right hm, le_refl]
  refine (ENNReal.tsum_le_tsum fun f => ENNReal.tsum_le_tsum (hPoint f)).trans ?_
  simp only [ENNReal.tsum_add, ENNReal.tsum_mul_left]
  exact add_le_add_right hKSum _

/-- At fixed source length the degree sum moves to the next shell
at the same field price. Only the ordinary sector adds the signed
kinetic atom's quadratic variation cost. -/
theorem packet9RouteBReference_preparedDegreeSum_next_le_samePrice
    (D : AdaptedInfraredCutoffData) (g : ℝ) (j M m : ℕ) (κ A : ℝ)
    (hκ : 0 ≤ κ) (hA : 0 ≤ A) (hz : ‖nativeStepRatio D g (j+1)‖ ≤ 1/2)
    (V : SelectedPlaneWords) :
    (∑' f, ∑' z : (Fin f → SelectedPlaneLeg) × (Fin m → Fin 3),
      boundedSourceInputActivity M κ A 1 (j+1) (prepared D g (j+1) V) ⟨f,m,z⟩) ≤
      ENNReal.ofReal (4 * (1/2 : ℝ)^m) *
        (∑' f, ∑' z : (Fin f → SelectedPlaneLeg) × (Fin m → Fin 3),
          boundedSourceInputActivity M κ A 1 j V ⟨f,m,z⟩) +
      if m = 0 then ENNReal.ofReal (8 * A^2 * ‖nativeStepRatio D g (j+1)‖) else 0 := by
  refine preparedDegreeSum_next_le_of_fieldReserve D g j M m κ A A hκ hA hz ?_ V
  have hd := norm_divisor_le (C := 2) (by norm_num)
    (show ‖nativeStepRatio D g (j+1)‖ ≤ 1 - (2:ℝ)⁻¹ by
      rw [show 1 - (2:ℝ)⁻¹ = 1/2 by norm_num]
      exact hz)
  exact (mul_le_mul_of_nonneg_left hd (sq_nonneg A)).trans_eq (mul_comm _ _)

/-- The receiving price can draw on a quarter of the field price for
Gaussian contractions when the running ratio has norm at most one ninth. -/
theorem packet9RouteBReference_preparedDegreeSum_next_le_of_quarterReserve
    (D : AdaptedInfraredCutoffData) (g : ℝ) (j M m : ℕ) (κ A : ℝ)
    (hκ : 0 ≤ κ) (hA : 0 ≤ A) (hz : ‖nativeStepRatio D g (j+1)‖ ≤ 1/9)
    (V : SelectedPlaneWords) :
    (∑' f, ∑' z : (Fin f → SelectedPlaneLeg) × (Fin m → Fin 3),
      boundedSourceInputActivity M κ A 1 (j+1) (prepared D g (j+1) V) ⟨f,m,z⟩) ≤
      ENNReal.ofReal (4 * (1/2 : ℝ)^m) *
        (∑' f, ∑' z : (Fin f → SelectedPlaneLeg) × (Fin m → Fin 3),
          boundedSourceInputActivity M κ (3*A/4) 1 j V ⟨f,m,z⟩) +
      if m = 0 then ENNReal.ofReal (8 * A^2 * ‖nativeStepRatio D g (j+1)‖) else 0 := by
  refine preparedDegreeSum_next_le_of_fieldReserve D g j M m κ (3*A/4) A hκ
    hA (hz.trans (by norm_num)) ?_ V
  have hd := norm_divisor_le (C := 9/8) (by norm_num)
    (show ‖nativeStepRatio D g (j+1)‖ ≤ 1 - (9/8:ℝ)⁻¹ by
      rw [show 1 - (9/8:ℝ)⁻¹ = 1/9 by norm_num]
      exact hz)
  exact (mul_le_mul_of_nonneg_left hd (sq_nonneg A)).trans_eq (by ring)

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract
