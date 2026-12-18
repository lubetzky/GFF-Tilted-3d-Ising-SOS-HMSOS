-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorUVPlaneF54SampleExhaustion
import TiltedIsing.Impl.RG.JetKernelLowJetSpectrum
import Mathlib.Tactic

/-! # Constant plane-wave legs for the independent plane exit

The exit rows carry no receiving test (the test is the constant function `1`).
The exhaustion is universal in its two tested legs, so we feed it the
constant plane waves of spectral measure `Measure.dirac 0`. For these legs the
local factor is `1`, every sampled factor vanishes, and every jet of positive
order vanishes, with jet constant `M = 1`. Hence the `.inl` row of the weighted
 row is the weight times the amplitude, and the `.inr` rows vanish.
-/

public section

open MeasureTheory

namespace TiltedIsing.Impl.RG

/-- The zero-momentum plane wave is the constant function `1`. -/
theorem JetLowFunction.planeWave_zero_value (R : ℝ) (α : Fin 4) (hq : ‖(0 : ℂ)‖ ≤ R) (x : ℂ) :
    (JetLowFunction.planeWave R α 0 hq).value x = 1 := by
  rw [JetLowFunction.planeWave_value]
  simp

/-- Every directional derivative of the zero-momentum plane wave vanishes. -/
theorem JetLowFunction.planeWave_zero_directional_value (R : ℝ) (α : Fin 4)
    (hq : ‖(0 : ℂ)‖ ≤ R) (u x : ℂ) :
    ((JetLowFunction.planeWave R α 0 hq).directional u).value x = 0 := by
  rw [JetLowFunction.value_eq_integral_phase]
  change ∫ q, _ ∂(Measure.dirac (0 : ℂ)) = 0
  rw [integral_dirac]
  simp [JetLowFunction.directional, JetLowFunction.planeWave, jetDirectionalMultiplier]

/-- A positive-order jet multiplier vanishes at zero momentum. -/
theorem jetLegMultiplier_zero_momentum (α : Fin 4) (m : JetMultiIndex) (hm : m.order ≠ 0) :
    jetLegMultiplier α m (0, 0) = 0 := by
  unfold jetLegMultiplier
  obtain ⟨a, ha⟩ : ∃ a, m.val a ≠ 0 := by
    by_contra h
    push_neg at h
    exact hm (by simp [JetMultiIndex.order, h])
  apply Finset.prod_eq_zero (Finset.mem_univ a)
  have hc : jetMomentumCoordinate ((0 : ℝ), (0 : ℝ)) a = 0 := by
    unfold jetMomentumCoordinate
    split_ifs <;> rfl
  simp [hc, ha]

/-- Every positive-order coordinate jet of the zero-momentum plane wave vanishes. -/
theorem JetLowFunction.planeWave_zero_jet_value (R : ℝ) (α : Fin 4) (hq : ‖(0 : ℂ)‖ ≤ R)
    (m : JetMultiIndex) (hm : m.order ≠ 0) (x : ℂ) :
    ((JetLowFunction.planeWave R α 0 hq).jet m).value x = 0 := by
  rw [JetLowFunction.jet_value_eq_integral_phase]
  change ∫ q, _ ∂(Measure.dirac (0 : ℂ)) = 0
  rw [integral_dirac]
  simp [JetLowFunction.planeWave, jetLegMultiplier_zero_momentum α m hm]

/-- A jet label of order zero is the zero label. -/
theorem JetMultiIndex.eq_zero_of_order_eq_zero (m : JetMultiIndex) (hm : m.order = 0) :
    m = JetMultiIndex.zero := by
  apply Subtype.ext
  funext a
  have h := (Finset.sum_eq_zero_iff.mp hm) a (Finset.mem_univ a)
  simpa [JetMultiIndex.zero] using h

end TiltedIsing.Impl.RG

namespace TiltedIsing.Impl.RG.Packet3

open Classical

local notation "Pt" => ℤ × ℤ

/-- The constant legs of the exit: zero-momentum plane waves of any label. -/
@[expose] noncomputable def uvPlaneConstantLegs (R : ℝ) (hR : 0 ≤ R) :
    ∀ α : Fin 2 → Fin 4, (i : Fin 2) → JetLowFunction R (α i) :=
  fun α i => JetLowFunction.planeWave R (α i) 0 (by simpa using hR)

/-- The constant legs satisfy the scaled jet bound with `M = 1` at every scale `s ≥ 0`. -/
theorem uvPlaneConstantLegs_jet_norm_le (R : ℝ) (hR : 0 ≤ R) {s : ℝ} (hs : 0 ≤ s) :
    ∀ (α : Fin 2 → Fin 4) (i : Fin 2) (m : JetMultiIndex) (x : ℂ),
      ‖(((uvPlaneConstantLegs R hR α) i).jet m).value x‖ ≤ 1 * s ^ m.order := by
  intro α i m x
  by_cases hm : m.order = 0
  · obtain rfl := JetMultiIndex.eq_zero_of_order_eq_zero m hm
    have h0 : JetMultiIndex.zero.order = 0 := by simp [JetMultiIndex.order, JetMultiIndex.zero]
    rw [JetLowFunction.jet_zero, h0, pow_zero, mul_one]
    simp only [uvPlaneConstantLegs, JetLowFunction.planeWave_zero_value, norm_one, le_refl]
  · have h0 : (((uvPlaneConstantLegs R hR α) i).jet m).value x = 0 :=
      JetLowFunction.planeWave_zero_jet_value R (α i) _ m hm x
    rw [h0, norm_zero]
    positivity

/-- The local factor of the test is `1` for constant legs. -/
theorem uvPlaneF54Local_constantLegs (R : ℝ) (hR : 0 ≤ R) (α : Fin 2 → Fin 4) (r : ℂ) (z : Pt) :
    uvPlaneF54Local (uvPlaneConstantLegs R hR α) r z = 1 := by
  unfold uvPlaneF54Local
  simp only [uvPlaneConstantLegs, JetLowFunction.planeWave_zero_value,
    JetLowFunction.planeWave_zero_directional_value]
  norm_num

/-- Every product of constant legs carrying a derivative word of positive order vanishes. -/
theorem jetTranslatedJetProduct_constantLegs_eq_zero (R : ℝ) (hR : 0 ≤ R) (α : Fin 2 → Fin 4)
    (word : Fin 2 → JetMultiIndex) (i : Fin 2) (hi : (word i).order ≠ 0) (r : ℂ)
    (y : Fin 2 → Pt) :
    jetTranslatedJetProduct (uvPlaneConstantLegs R hR α) word r y = 0 := by
  unfold jetTranslatedJetProduct
  apply Finset.prod_eq_zero (Finset.mem_univ i)
  exact JetLowFunction.planeWave_zero_jet_value R (α i) _ (word i) hi _

/-- Every sample of the zero-jet test vanishes for constant legs. -/
theorem uvPlaneF54Sample_constantLegs (R : ℝ) (hR : 0 ≤ R) (α : Fin 2 → Fin 4)
    (A : AdaptedInfraredCutoffData) (k : ℕ) (r : ℂ) (z : Pt) (m : JetMultiIndex) (y : Pt) :
    uvPlaneF54Sample A k (uvPlaneConstantLegs R hR α) r z m y = 0 := by
  unfold uvPlaneF54Sample
  by_cases hm : m.order = 2
  · have h0 : JetMultiIndex.zero.order = 0 := by simp [JetMultiIndex.order, JetMultiIndex.zero]
    simp only [hm, dite_true]
    apply mul_eq_zero_of_right
    apply jetTranslatedJetProduct_constantLegs_eq_zero R hR α _ 1
    simp [jetQuadraticOutputWord, JetMultiIndex.add_of_order_le_order, h0, hm]
  · simp [hm]

/-- The `.inl` row of the weighted row at constant legs is the weight times the amplitude. -/
theorem uvPlaneF54WeightedRow_constantLegs_inl (R : ℝ) (hR : 0 ≤ R) (α : Fin 2 → Fin 4)
    (A : AdaptedInfraredCutoffData) (k : ℕ) (κ : ℝ) (r : ℂ) (z : Pt) (amp : ℂ) :
    uvPlaneF54WeightedRow A k κ (uvPlaneConstantLegs R hR α) r z amp (Sum.inl ()) =
      (jetPositionWeight κ (infraredScale A.shell k) ![0, z] : ℂ) * amp := by
  simp only [uvPlaneF54WeightedRow, uvPlaneF54Local_constantLegs, mul_one]

/-- Every `.inr` row of the weighted row at constant legs vanishes. -/
theorem uvPlaneF54WeightedRow_constantLegs_inr (R : ℝ) (hR : 0 ≤ R) (α : Fin 2 → Fin 4)
    (A : AdaptedInfraredCutoffData) (k : ℕ) (κ : ℝ) (r : ℂ) (z : Pt) (amp : ℂ)
    (j : JetMultiIndex × Pt) :
    uvPlaneF54WeightedRow A k κ (uvPlaneConstantLegs R hR α) r z amp (Sum.inr j) = 0 := by
  obtain ⟨m, y⟩ := j
  simp only [uvPlaneF54WeightedRow, uvPlaneF54Sample_constantLegs, mul_zero]

/-- The position weight is at least one for `κ ≥ 0`. -/
theorem one_le_jetPositionWeight {n : ℕ} {κ : ℝ} (hκ : 0 ≤ κ) (s : ℝ) (x : Fin n → Pt) :
    1 ≤ jetPositionWeight κ s x := by
  unfold jetPositionWeight
  exact Real.one_le_exp (mul_nonneg hκ (Real.sqrt_nonneg _))

/-- The unsampled amplitude is dominated by the `.inl` row of the weighted row
at constant legs, when `κ ≥ 0`. -/
theorem norm_le_uvPlaneF54WeightedRow_constantLegs_inl (R : ℝ) (hR : 0 ≤ R)
    (α : Fin 2 → Fin 4) (A : AdaptedInfraredCutoffData) (k : ℕ) {κ : ℝ} (hκ : 0 ≤ κ)
    (r : ℂ) (z : Pt) (amp : ℂ) :
    ‖amp‖ ≤ ‖uvPlaneF54WeightedRow A k κ (uvPlaneConstantLegs R hR α) r z amp (Sum.inl ())‖ := by
  have hw0 : 0 ≤ jetPositionWeight κ (infraredScale A.shell k) ![0, z] := Real.exp_nonneg _
  rw [uvPlaneF54WeightedRow_constantLegs_inl, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg hw0]
  have h1 := one_le_jetPositionWeight hκ (infraredScale A.shell k) (![0, z] : Fin 2 → Pt)
  exact le_mul_of_one_le_left (norm_nonneg _) h1

end TiltedIsing.Impl.RG.Packet3
