-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBReferenceSeedSlice

/-! # Field normalization of the Route B plane activity -/

public section

open MeasureTheory
open scoped BigOperators ENNReal

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun

open Packet3 PlaneContract TiltedIsing.Impl.Reference TiltedIsing.Impl.Reference.Packet7R1

/-- Increasing the field price by two pays the receiving field
normalization at any shell. -/
theorem packet9RouteBReferenceFieldDivision_activity_le_of_ratio
    (D : AdaptedInfraredCutoffData) (g : ℝ) (v : SelectedPlaneWords)
    (M j : ℕ) (κ A δ : ℝ) (hA : 0 ≤ A) (hδ : 0 ≤ δ)
    (hz : ‖nativeStepRatio D g j‖ ≤ 1/2)
    {f n : ℕ} (z : (Fin f → SelectedPlaneLeg) × (Fin n → Fin 3)) :
    boundedSourceInputActivity M κ A δ j (fun f n β col =>
      (1 + nativeStepRatio D g j)⁻¹ ^ (f / 2) • v f n β col) ⟨f,n,z⟩ ≤
      boundedSourceInputActivity M κ (2*A) δ j v ⟨f,n,z⟩ := by
  have hNorm : ‖(1 + nativeStepRatio D g j)⁻¹‖ ≤ 2 := by
    have h := norm_sub_le (1 + nativeStepRatio D g j) (nativeStepRatio D g j)
    rw [add_sub_cancel_right, norm_one] at h
    rw [norm_inv]
    exact inv_le_of_inv_le₀ (by norm_num) (by linarith)
  unfold boundedSourceInputActivity
  dsimp only
  split_ifs
  · rw [VectorMeasure.variation_smul, lintegral_smul_measure]
    change _ * (‖(1 + nativeStepRatio D g j)⁻¹ ^ (f / 2)‖ₑ * _) ≤ _
    rw [← mul_assoc]
    apply mul_le_mul' _ le_rfl
    rw [← ofReal_norm, ← ENNReal.ofReal_mul (by positivity), norm_pow]
    apply ENNReal.ofReal_le_ofReal
    let R := ((2 : ℝ)^j)⁻¹
    let d := R^(∑ i, (selectedPlaneDirections (z.1 i)).length + n) / R^2 * δ^n / n.factorial
    change ((A * Real.sqrt R)^f * R^(∑ i, (selectedPlaneDirections (z.1 i)).length + n) /
      R^2 * δ^n / n.factorial) * ‖(1 + nativeStepRatio D g j)⁻¹‖^(f/2) ≤ _
    have hd : 0 ≤ d := by unfold d R; positivity
    have hPow : ‖(1 + nativeStepRatio D g j)⁻¹‖^(f/2) ≤ (2 : ℝ)^f :=
      (pow_le_pow_left₀ (norm_nonneg _) hNorm _).trans
        (pow_le_pow_right₀ (by norm_num) (Nat.div_le_self _ _))
    calc
      _ = ((A * Real.sqrt R)^f * d) * ‖(1 + nativeStepRatio D g j)⁻¹‖^(f/2) := by
        unfold d
        ring
      _ ≤ ((A * Real.sqrt R)^f * d) * (2 : ℝ)^f :=
        mul_le_mul_of_nonneg_left hPow (mul_nonneg (by positivity) hd)
      _ = _ := by unfold d; rw [show 2*A*Real.sqrt R = 2*(A*Real.sqrt R) by ring, mul_pow]; ring
  · rfl

/-- Outside the ordinary quadratic correction, preparation costs only
the receiving field normalization. -/
theorem packet9RouteBReferencePrepared_activity_le_of_ratio
    (D : AdaptedInfraredCutoffData) (g : ℝ) (v : SelectedPlaneWords)
    (M j : ℕ) (κ A δ : ℝ) (hA : 0 ≤ A) (hδ : 0 ≤ δ)
    (hz : ‖nativeStepRatio D g j‖ ≤ 1/2)
    {f n : ℕ} (hContact : f ≠ 2 ∨ n ≠ 0)
    (z : (Fin f → SelectedPlaneLeg) × (Fin n → Fin 3)) :
    boundedSourceInputActivity M κ A δ j (prepared D g j v) ⟨f,n,z⟩ ≤
      boundedSourceInputActivity M κ (2*A) δ j v ⟨f,n,z⟩ := by
  have hPrep : prepared D g j v f n z.1 z.2 =
      (1 + nativeStepRatio D g j)⁻¹ ^ (f / 2) • v f n z.1 z.2 := by
    obtain _ | _ | _ | f := f
    · simp [prepared]
    · simp [prepared]
    · have hn : n ≠ 0 := hContact.resolve_left (by simp)
      cases n with
      | zero => exact (hn rfl).elim
      | succ n => simp [prepared]
    · simp [prepared]
  simpa only [boundedSourceInputActivity, hPrep] using
    packet9RouteBReferenceFieldDivision_activity_le_of_ratio D g v M j κ A δ hA hδ hz z

/-- The positive source lengths of the prepared initial plane state
inherit the pinned coefficient bounds at the enlarged field price. -/
theorem packet9RouteBReferencePreparedSeed_positiveSlice_le_of_ratio
    (D : AdaptedInfraredCutoffData) (g : ℝ) (c : Fin 3 → Fin 2 → ℂ)
    (V : RouteBReferenceOrders) (hfin) (κ A : ℝ) (M f n : ℕ)
    (hn : 0 < n) (hz : ‖nativeStepRatio D g 0‖ ≤ 1/2)
    {K : ℝ} (hK : 0 ≤ K) (hA : 0 ≤ A)
    (hCharge : ∀ t b, ‖packet9ChiralityTransport D c t b /
      ((infraredScale D.shell 0 : ℂ) * packet9InitialDensity D g (if b then 1 else -1))‖ ≤ K) :
    (∑' z : (Fin f → SelectedPlaneLeg) × (Fin n → Fin 3),
      boundedSourceInputActivity M κ A 1 0
        (prepared D g 0 (packet9RouteBReferencePlaneSeed D g c V hfin)) ⟨f,n,z⟩) ≤
      ENNReal.ofReal ((2*A)^f * (3 * K)^n) *
        ∑' r, ENNReal.ofReal (‖(g : ℂ) / (packet7C3Parameters D).discriminant‖^r) *
          (if hf : 2 ≤ f then nativeUVFamilyMass (referencePlanar_steinerWeight κ)
            (fun χ α => V f n hf χ α r) else 0) :=
  (ENNReal.tsum_le_tsum fun z => packet9RouteBReferencePrepared_activity_le_of_ratio
    D g _ M 0 κ A 1 hA zero_le_one hz (Or.inr hn.ne') z).trans
    (packet9RouteBReferencePlaneSeed_slice_le D g c V hfin κ (2*A) M f n hK
      (by positivity) hCharge)

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun
end
