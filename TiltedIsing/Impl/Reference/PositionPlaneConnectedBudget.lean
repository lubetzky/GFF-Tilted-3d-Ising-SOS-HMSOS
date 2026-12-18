-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.PositionPlaneConnectedTrim
import TiltedIsing.Impl.Reference.LabelledOrderBudget
import Mathlib.Tactic

/-! # Geometric order budget of the shared connected plane rows -/

public section

open MeasureTheory
open scoped ENNReal BigOperators

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Packet3 TiltedIsing.Impl.RG.Weak51

private theorem plane_tuple_engineering_scale {r m : ℕ} (f k src : Fin (r+1) → ℕ)
    (R : ℝ) (hR : 0 < R) (hm : m = ∑ i, src i) :
    R^m * ((Real.sqrt R)^(∑ i, f i) * R^(∑ i, k i) / R^(2*r)) =
      R^2 * ∏ i, (Real.sqrt R)^(f i) * R^(k i + src i) / R^2 := by
  rw [Finset.prod_div_distrib, Finset.prod_mul_distrib,
    Finset.prod_pow_eq_pow_sum, Finset.prod_pow_eq_pow_sum,
    Finset.prod_const, Finset.card_univ, Fintype.card_fin, pow_succ (R^2), ← pow_mul]
  rw [Finset.sum_add_distrib, ← hm, pow_add]
  field_simp [hR.ne']

private theorem plane_order_geom {r : ℕ} (hr : 0 < r)
    (f k : Fin (r+1) → ℕ) (R A θ : ℝ) (hR : 0 < R) (hA : 0 ≤ A) (hθ : 0 ≤ θ)
    (w : Fin (r+1) → ℝ≥0∞) :
    ENNReal.ofReal ((r.factorial : ℝ)⁻¹) * ((∏ i, w i) *
        (ENNReal.ofReal (R^2 * ∏ i, (Real.sqrt R)^(f i) * R^(k i) / R^2) *
        ENNReal.ofReal (((r-1).factorial : ℝ) / 4^(r+1) * θ^r * A^(∑ i, f i)))) ≤
      ENNReal.ofReal (R^2) * ENNReal.ofReal (2*θ)^r *
        ∏ i, ENNReal.ofReal (A^(f i) * (Real.sqrt R)^(f i) * R^(k i) / R^2) * w i := by
  have hFactorial : ENNReal.ofReal ((r.factorial : ℝ)⁻¹) =
      (↑(r+1 : ℕ) : ℝ≥0∞) * ENNReal.ofReal (((r+1).factorial : ℝ)⁻¹) := by
    rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
    congr 1
    rw [Nat.factorial_succ, Nat.cast_mul]
    field_simp
  have hTwo : (↑(r+1 : ℕ) : ℝ≥0∞) ≤ 2^r := by
    exact_mod_cast (show r+1 ≤ 2^r by simpa using Nat.choose_succ_le_two_pow r 1)
  rw [hFactorial, mul_assoc, ENNReal.ofReal_mul (by norm_num : 0 ≤ (2 : ℝ)),
    ENNReal.ofReal_ofNat, mul_pow]
  exact (mul_le_mul' hTwo (labelledConnected_orderBudget hr f k R A θ hR hA hθ w)).trans_eq
    (by ac_rfl)

/-- For an actual connected plane tuple, summing all post-trim rows
costs a geometric factor per additional input. Each field-scaled input
is charged in the incoming plane mass. -/
theorem selectedPositionPlaneConnectedTuple_geometricMass_of_inputMass
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b) :
    ∃ θ Γ κ₀ : ℝ, 0 < θ ∧ 1 ≤ Γ ∧ 0 < κ₀ ∧
    ∀ (i : W.weights × DressedSourceParameter s.val b) (g : ℂ) (j : ℕ),
      let D := packet7C3SelectedChart P i
      let R := ((2 : ℝ)^j)⁻¹
      ‖nativeStepRatio D g j‖ ≤ 1/2 → ∀ κ : ℝ, 0 < κ → κ ≤ κ₀ →
      ∀ {r m : ℕ} {f src : Fin (r+1) → ℕ}
        (β : ∀ i, Fin (f i) → Bool × Bool), 0 < r → ∀ hm : m ≤ 1,
      ∀ (root : Fin (r+1)) (dirs : ∀ i, Fin (f i) → List (Fin 2)),
        (∀ i l, (dirs i l).length ≤ 2) →
        (∀ i, Nonempty (Fin (f i) ⊕ Fin (src i))) →
        ∀ (keepSource : Fin m ≃ Σ i, Fin (src i))
          (U : ∀ i, VectorMeasure ((Fin (f i) ⊕ Fin (src i)) → ℝ × ℝ) ℂ)
          (inputScale : Fin (r+1) → ℂ) (orderFactor ζ : ℂ) (ρ A : ℝ),
        0 ≤ ρ → ρ * Real.sqrt (‖ζ⁻¹‖/2) + 4 * Real.sqrt Γ ≤ A →
        let Win (k : Fin (r+1)) := ∫⁻ y, referencePlanar_steinerWeight κ (R • y) ∂(U k).variation
        (∀ i, Win i < ⊤) →
        let trim (K : NativePositionRetainedSubset f β) := K.trim dirs hm
        nativeJetPlaneFamilyMass (fun l : NativePositionTrimFamilyLabel trim => l.1.degree)
          κ ρ (R/2) (R/2) (fun l => (trim l.1).directions l.2)
          (fun l => l.1.trimmedCoefficient (nativePositionShellGeometryP D g j) nativePositionTrimGeometryP
            root dirs keepSource hm U inputScale orderFactor ζ l.2) ≤
          (32 : ℝ≥0∞) * ENNReal.ofReal
            (1 + nativePositionPlaneTrimCost κ 1 + nativePositionPlaneTrimCost κ 2) *
          ‖orderFactor‖ₑ * ENNReal.ofReal θ ^ r *
          ∏ k, ENNReal.ofReal (A^(f k) * (Real.sqrt R)^(f k) *
            R^(ordinaryJetOrder (dirs k) + src k) / R^2) *
            (∫⁻ x, referencePlanar_steinerWeight κ (R • x)
              ∂((inputScale k ^ (f k/2)) • U k).variation) := by
  classical
  obtain ⟨B, Γ, κ₀, hB, hΓ, hκ₀, hTrim⟩ :=
    selectedPositionPlaneConnectedTuple_trimmedMass_of_inputMass P
  let θ := B/Γ
  have hθ : 0 < θ := div_pos hB (zero_lt_one.trans_le hΓ)
  refine ⟨2*θ, Γ, κ₀, by positivity, hΓ, hκ₀, ?_⟩
  intro i g j D R hz κ hκ hcap r m f src β hr hm root dirs hDirs hSlots keepSource U inputScale orderFactor
    ζ ρ A hρ hReserve Win hWin trim
  have hR : 0 < R := by dsimp [R]; positivity
  have hA : 0 ≤ A := (by positivity : 0 ≤ ρ * Real.sqrt (‖ζ⁻¹‖/2) + 4 * Real.sqrt Γ).trans hReserve
  have hSources : m = ∑ i, src i := by
    simpa only [Fintype.card_fin, Fintype.card_sigma] using Fintype.card_congr keepSource
  let k (i : Fin (r+1)) := ordinaryJetOrder (dirs i)
  let w (i : Fin (r+1)) := ‖inputScale i ^ (f i/2)‖ₑ * Win i
  let α := ENNReal.ofReal ((r.factorial : ℝ)⁻¹)
  let C := ENNReal.ofReal (1 + nativePositionPlaneTrimCost κ 1 + nativePositionPlaneTrimCost κ 2)
  let E := (Real.sqrt R)^(∑ i, f i) * R^(∑ i, k i) / R^(2*r)
  let Pwr := R^2 * ∏ i, (Real.sqrt R)^(f i) * R^(k i + src i) / R^2
  let Q := ENNReal.ofReal (((r-1).factorial : ℝ) / 4^(r+1) * θ^r * A^(∑ i, f i))
  let X := ∏ i, ENNReal.ofReal (A^(f i) * (Real.sqrt R)^(f i) * R^(k i + src i) / R^2) * w i
  let o := ‖orderFactor‖ₑ
  let F := orderFactor * (r.factorial : ℂ)⁻¹ * ∏ i, inputScale i ^ (f i/2)
  have hNorm : ‖(r.factorial : ℂ)⁻¹‖ₑ = α := by
    rw [← ofReal_norm, norm_inv, Complex.norm_natCast]
  have hProd : ‖∏ i, inputScale i ^ (f i/2)‖ₑ =
      ∏ i, ‖inputScale i ^ (f i/2)‖ₑ := by
    simp only [← ofReal_norm, norm_prod]
    exact ENNReal.ofReal_prod_of_nonneg (fun _ _ => norm_nonneg _)
  have hInput : (∏ i, Win i) * ‖F‖ₑ = o * α * ∏ i, w i := by
    dsimp only [F, o, w]
    rw [enorm_mul, enorm_mul, hNorm, hProd, Finset.prod_mul_distrib]
    ac_rfl
  have hPwr : ENNReal.ofReal (4/R^2 * R^m) * ENNReal.ofReal E =
      ENNReal.ofReal (4/R^2) * ENNReal.ofReal Pwr := by
    rw [ENNReal.ofReal_mul (q := R^m) (by positivity), mul_assoc,
      ← ENNReal.ofReal_mul (by positivity), plane_tuple_engineering_scale f k src R hR hSources]
  have hUnits : ENNReal.ofReal (4/R^2) * ENNReal.ofReal (R^2) = 4 := by
    rw [← ENNReal.ofReal_mul (by positivity), div_mul_cancel₀ _ (pow_ne_zero _ hR.ne'),
      ENNReal.ofReal_ofNat]
  have hBound := hTrim i g j hz κ hκ hcap β hr hm root dirs hDirs hSlots keepSource U inputScale
    orderFactor ζ ρ A hρ hReserve hWin
  calc
    _ ≤ 8 * C * (ENNReal.ofReal (4/R^2 * R^m) *
        ((∏ i, Win i) * (‖F‖ₑ * ENNReal.ofReal E)) * Q) := by
      refine hBound.trans_eq ?_
      let u := ENNReal.ofReal (4/R^2 * R^m)
      let M := (∏ i, Win i) * (‖F‖ₑ * ENNReal.ofReal E)
      change 8 * C * (u * (M * Q)) = 8 * C * (u * M * Q)
      ac_rfl
    _ = (8 * C * o) * ((ENNReal.ofReal (4/R^2 * R^m) * ENNReal.ofReal E) *
        (α * ((∏ i, w i) * Q))) := by
      rw [← mul_assoc (∏ i, Win i), hInput]
      ac_rfl
    _ = (8 * C * o) * (ENNReal.ofReal (4/R^2) *
        (α * ((∏ i, w i) * (ENNReal.ofReal Pwr * Q)))) := by rw [hPwr]; ac_rfl
    _ ≤ (8 * C * o) * (ENNReal.ofReal (4/R^2) *
        (ENNReal.ofReal (R^2) * ENNReal.ofReal (2*θ)^r * X)) :=
      mul_le_mul' le_rfl (mul_le_mul' le_rfl
        (plane_order_geom hr f (fun i => k i + src i) R A θ hR hA hθ.le w))
    _ = _ := by
      have hX (i : Fin (r+1)) : w i =
          ∫⁻ x, referencePlanar_steinerWeight κ (R • x)
            ∂((inputScale i ^ (f i/2)) • U i).variation := by
        rw [VectorMeasure.variation_smul, lintegral_smul_measure, ENNReal.smul_def,
          smul_eq_mul, ← enorm_eq_nnnorm]
      rw [← mul_assoc (ENNReal.ofReal (4/R^2)) (ENNReal.ofReal (R^2) * ENNReal.ofReal (2*θ)^r),
        ← mul_assoc (ENNReal.ofReal (4/R^2)) (ENNReal.ofReal (R^2)), hUnits]
      simp only [X, hX, C, o, k]
      rw [show (32 : ℝ≥0∞) = 8 * 4 by norm_num]
      ac_rfl

end TiltedIsing.Impl.Reference.Packet7R1
