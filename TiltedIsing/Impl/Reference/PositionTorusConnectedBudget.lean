-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.PositionTorusConnectedTrim
import all TiltedIsing.Impl.Reference.PositionPlaneConnectedBudget
import Mathlib.Tactic

/-! # Geometric order budget of the shared connected torus rows -/

public section

open MeasureTheory
open scoped ENNReal BigOperators

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Packet3 TiltedIsing.Impl.RG.Weak51

private theorem positionTorusTuple_geometricWeight_le {r m : ℕ} (hr : 0 < r)
    (f k src : Fin (r+1) → ℕ) (hSources : m = ∑ i, src i)
    (R A θ : ℝ) (hR : 0 < R) (hA : 0 ≤ A) (hθ : 0 ≤ θ)
    (inputScale : Fin (r+1) → ℂ) (orderFactor : ℂ) (C : ℝ≥0∞)
    (Win : Fin (r+1) → ℝ≥0∞) :
    (∏ i, Win i) * (8 * C * (ENNReal.ofReal (4/R^2 * R^m) *
      ((‖orderFactor * (r.factorial : ℂ)⁻¹ * ∏ i, inputScale i ^ (f i/2)‖ₑ *
        ENNReal.ofReal ((Real.sqrt R)^(∑ i, f i) * R^(∑ i, k i) / R^(2*r))) *
        ENNReal.ofReal (((r-1).factorial : ℝ) / 4^(r+1) * θ^r * A^(∑ i, f i))))) ≤
    (32 : ℝ≥0∞) * C * ‖orderFactor‖ₑ * ENNReal.ofReal (2*θ)^r *
      ∏ i, ENNReal.ofReal (A^(f i) * (Real.sqrt R)^(f i) * R^(k i+src i) / R^2) *
        (‖inputScale i ^ (f i/2)‖ₑ * Win i) := by
  let w (i : Fin (r+1)) := ‖inputScale i ^ (f i/2)‖ₑ * Win i
  let α := ENNReal.ofReal ((r.factorial : ℝ)⁻¹)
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
  calc
    _ = 8 * C * (ENNReal.ofReal (4/R^2 * R^m) *
        ((∏ i, Win i) * (‖F‖ₑ * ENNReal.ofReal E)) * Q) := by
      dsimp only [E, F, Q]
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
        (plane_order_geom hr f (fun i => k i + src i) R A θ hR hA hθ w))
    _ = _ := by
      rw [← mul_assoc (ENNReal.ofReal (4/R^2)) (ENNReal.ofReal (R^2) * ENNReal.ofReal (2*θ)^r),
        ← mul_assoc (ENNReal.ofReal (4/R^2)) (ENNReal.ofReal (R^2)), hUnits]
      simp only [X, o, w]
      rw [show (32 : ℝ≥0∞) = 8 * 4 by norm_num]
      ac_rfl

/-- For an actual connected torus tuple, summing all post-trim rows
costs a geometric factor per additional input. Each field-scaled input
is charged in the incoming torus mass. -/
theorem selectedPositionTorusConnectedTuple_geometricMass_of_inputMass
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b) :
    ∃ θ Γ κ₀ : ℝ, 0 < θ ∧ 1 ≤ Γ ∧ 0 < κ₀ ∧
    ∀ (i : W.weights × DressedSourceParameter s.val b) (g : ℂ) (j : ℕ),
      let D := packet7C3SelectedChart P i
      let R := ((2 : ℝ)^j)⁻¹
      let T (L : ℝ) := (packet7InitialRadius D / 2) * L
      ‖nativeStepRatio D g j‖ ≤ 1/2 →
      ∀ {L : ℝ}, 0 < L →
      ∀ [Fact (0 < T L)] [Fact (0 < R*T L)] [Fact (0 < (R/2)*T L)]
        (κ : ℝ), 0 < κ → κ ≤ κ₀ →
      ∀ {r m : ℕ} {f src : Fin (r+1) → ℕ}
        (β : ∀ i, Fin (f i) → Bool × Bool), 0 < r → ∀ hm : m ≤ 1,
      ∀ (root : Fin (r+1)) (dirs : ∀ i, Fin (f i) → List (Fin 2)),
        (∀ i l, (dirs i l).length ≤ 2) →
        (∀ i, Even (f i)) →
        ∀ (keepSource : Fin m ≃ Σ i, Fin (src i))
          (U : ∀ i, VectorMeasure ((Fin (f i) ⊕ Fin (src i)) → ℝ × ℝ) ℂ)
          [∀ i, IsFiniteMeasure (U i).variation] (inputScale : Fin (r+1) → ℂ) (orderFactor ζ : ℂ) (ρ A : ℝ),
        0 ≤ ρ → ρ * Real.sqrt (‖ζ⁻¹‖/2) + 4 * Real.sqrt Γ ≤ A →
        let Win (k : Fin (r+1)) := ∫⁻ y, referenceUV_torusSteinerWeight (R*T L) κ (fun l => R • y l) ∂(U k).variation
        let trim (K : NativePositionRetainedSubset f β) := K.trim dirs hm
        nativeJetFamilyMass (fun l : NativePositionTrimFamilyLabel trim => l.1.degree)
          (T L) κ ρ (R/2) (R/2) (fun l => (trim l.1).directions l.2)
          (fun l => l.1.trimmedCoefficient (nativePositionShellGeometryT D g j L)
            (nativePositionTrimGeometryT (T L) R (inv_pos.mpr (pow_pos zero_lt_two _)))
            root dirs keepSource hm U inputScale orderFactor ζ l.2) ≤
          (32 : ℝ≥0∞) * ENNReal.ofReal
            (nativePositionTorusTrimCost κ) *
          ‖orderFactor‖ₑ * ENNReal.ofReal θ ^ r *
          ∏ k, ENNReal.ofReal (A^(f k) * (Real.sqrt R)^(f k) *
            R^(ordinaryJetOrder (dirs k) + src k) / R^2) *
            (∫⁻ x, referenceUV_torusSteinerWeight (R*T L) κ (fun l => R • x l)
              ∂((inputScale k ^ (f k/2)) • U k).variation) := by
  classical
  obtain ⟨B, Γ, κ₀, hB, hΓ, hκ₀, hTrim⟩ :=
    selectedPositionTorusConnectedTuple_trimmedMass_of_inputMass P
  let θ := B/Γ
  have hθ : 0 < θ := div_pos hB (zero_lt_one.trans_le hΓ)
  refine ⟨2*θ, Γ, κ₀, by positivity, hΓ, hκ₀, ?_⟩
  intro i g j D R T hz L hL _ _ _ κ hκ hcap r m f src β hr hm root dirs hDirs hEven keepSource U _ inputScale
    orderFactor ζ ρ A hρ hReserve Win trim
  have hR : 0 < R := by dsimp [R]; positivity
  have hA : 0 ≤ A := (by positivity : 0 ≤ ρ * Real.sqrt (‖ζ⁻¹‖/2) + 4 * Real.sqrt Γ).trans hReserve
  have hSources : m = ∑ i, src i := by
    simpa only [Fintype.card_fin, Fintype.card_sigma] using Fintype.card_congr keepSource
  have hBound := (hTrim i g j hz hL κ hκ hcap β hr hm root dirs hDirs hEven keepSource inputScale
    orderFactor ζ ρ A hρ hReserve).1 U
  refine hBound.trans ?_
  have hWeight := positionTorusTuple_geometricWeight_le hr f (fun i => ordinaryJetOrder (dirs i)) src
    hSources R A θ hR hA hθ.le inputScale orderFactor
    (ENNReal.ofReal (nativePositionTorusTrimCost κ)) Win
  simpa only [VectorMeasure.variation_smul, lintegral_smul_measure, ENNReal.smul_def,
    smul_eq_mul, ← enorm_eq_nnnorm] using hWeight

/-- The geometric post-trim budget for the signed difference of two
actual torus tuples. Each term charges one changed input, while the
unchanged inputs use the same weights as in the single-tuple bound. -/
theorem selectedPositionTorusConnectedTuple_geometricDifferenceMass_of_inputMass
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b) :
    ∃ θ Γ κ₀ : ℝ, 0 < θ ∧ 1 ≤ Γ ∧ 0 < κ₀ ∧
    ∀ (i : W.weights × DressedSourceParameter s.val b) (g : ℂ) (j : ℕ),
      let D := packet7C3SelectedChart P i
      let R := ((2 : ℝ)^j)⁻¹
      let T (L : ℝ) := (packet7InitialRadius D / 2) * L
      ‖nativeStepRatio D g j‖ ≤ 1/2 →
      ∀ {L : ℝ}, 0 < L →
      ∀ [Fact (0 < T L)] [Fact (0 < R*T L)] [Fact (0 < (R/2)*T L)]
        (κ : ℝ), 0 < κ → κ ≤ κ₀ →
      ∀ {r m : ℕ} {f src : Fin (r+1) → ℕ}
        (β : ∀ i, Fin (f i) → Bool × Bool), 0 < r → ∀ hm : m ≤ 1,
      ∀ (root : Fin (r+1)) (dirs : ∀ i, Fin (f i) → List (Fin 2)),
        (∀ i l, (dirs i l).length ≤ 2) →
        (∀ i, Even (f i)) →
        ∀ (keepSource : Fin m ≃ Σ i, Fin (src i))
          (inputScale : Fin (r+1) → ℂ) (orderFactor ζ : ℂ) (ρ A : ℝ),
        0 < ρ → ζ ≠ 0 → ρ * Real.sqrt (‖ζ⁻¹‖/2) + 4 * Real.sqrt Γ ≤ A →
        let Inputs := ∀ i, VectorMeasure ((Fin (f i) ⊕ Fin (src i)) → ℝ × ℝ) ℂ
        let Win (k : Fin (r+1)) (μ : VectorMeasure ((Fin (f k) ⊕ Fin (src k)) → ℝ × ℝ) ℂ) :=
          ∫⁻ x, referenceUV_torusSteinerWeight (R*T L) κ (fun l => R • x l) ∂μ.variation
        ∀ (U V : Inputs) [∀ i, IsFiniteMeasure (U i).variation] [∀ i, IsFiniteMeasure (V i).variation],
        (∀ i, Win i (U i) < ⊤) → (∀ i, Win i (V i) < ⊤) →
        let trim (K : NativePositionRetainedSubset f β) := K.trim dirs hm
        let rows (U : Inputs) (l : NativePositionTrimFamilyLabel trim) :=
          l.1.trimmedCoefficient (nativePositionShellGeometryT D g j L)
            (nativePositionTrimGeometryT (T L) R (inv_pos.mpr (pow_pos zero_lt_two _)))
            root dirs keepSource hm U inputScale orderFactor ζ l.2
        let replaced (t k : Fin (r+1)) :=
          if k = t then U k - V k else if k < t then U k else V k
        nativeJetFamilyMass (fun l : NativePositionTrimFamilyLabel trim => l.1.degree)
          (T L) κ ρ (R/2) (R/2) (fun l => (trim l.1).directions l.2)
          (rows U - rows V) ≤
          (32 : ℝ≥0∞) * ENNReal.ofReal (nativePositionTorusTrimCost κ) *
            ‖orderFactor‖ₑ * ENNReal.ofReal θ^r *
            ∑ t, ∏ k, ENNReal.ofReal (A^(f k) * (Real.sqrt R)^(f k) *
              R^(ordinaryJetOrder (dirs k) + src k) / R^2) *
              Win k (inputScale k ^ (f k/2) • replaced t k) := by
  classical
  obtain ⟨B, Γ, κ₀, hB, hΓ, hκ₀, hTrim⟩ :=
    selectedPositionTorusConnectedTuple_trimmedMass_of_inputMass P
  let θ := B/Γ
  have hθ : 0 < θ := div_pos hB (zero_lt_one.trans_le hΓ)
  refine ⟨2*θ, Γ, κ₀, by positivity, hΓ, hκ₀, ?_⟩
  intro i g j D R T hz L hL _ _ _ κ hκ hcap r m f src β hr hm root dirs hDirs hEven keepSource
    inputScale orderFactor ζ ρ A hρ hζ hReserve Inputs Win U V _ _ hU hV trim rows replaced
  have hR : 0 < R := by dsimp [R]; positivity
  have hA : 0 ≤ A := (by positivity : 0 ≤ ρ * Real.sqrt (‖ζ⁻¹‖/2) + 4 * Real.sqrt Γ).trans hReserve
  have hSources : m = ∑ i, src i := by
    simpa only [Fintype.card_fin, Fintype.card_sigma] using Fintype.card_congr keepSource
  have hBound := (hTrim i g j hz hL κ hκ hcap β hr hm root dirs hDirs hEven keepSource inputScale
    orderFactor ζ ρ A hρ.le hReserve).2 U V hU hV hρ hζ
  refine hBound.trans ?_
  rw [Finset.sum_mul, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro t _
  have hWeight := positionTorusTuple_geometricWeight_le hr f (fun i => ordinaryJetOrder (dirs i)) src
    hSources R A θ hR hA hθ.le inputScale orderFactor (ENNReal.ofReal (nativePositionTorusTrimCost κ))
    (fun i => Win i (replaced t i))
  simpa only [Win, VectorMeasure.variation_smul, lintegral_smul_measure, ENNReal.smul_def,
    smul_eq_mul, ← enorm_eq_nnnorm] using hWeight

end TiltedIsing.Impl.Reference.Packet7R1
