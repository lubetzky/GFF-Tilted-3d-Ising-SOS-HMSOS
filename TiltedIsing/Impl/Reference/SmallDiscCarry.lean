-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.PositionPlaneIrrelevantCarry
public import TiltedIsing.Impl.Reference.Geometric
import TiltedIsing.Impl.Reference.LabelledContacts
import TiltedIsing.Impl.Reference.SquareChartSourceDegree
import TiltedIsing.Impl.RG.ReferencePlanarIncomingMass
import Mathlib.Tactic

/-! # The irrelevant carry under the small-disc divisor guard

The (3/5) carry of `nativeLabelled_pretrimCarry_le` uses the fixed guard
`‖ζ‖ ≤ 17/16`; at the class with three pairs and no jet it costs
`4·(17/32)^3 ≈ 0.59967 > decay(3/4)`. On the small disc the divisor
inverse is within `1/200` of one, and the same dimensional count gives
`4·(201/400)^3 ≈ 0.50754`, below `51/100`, leaving the margin
`decay(3/4) - 51/100 > 2/25` for the connected terms. This is the
normalization loss of `eq:source-gain` (Lemma 5.32 [`lem:marked-source-comparison`]) at small coupling. -/

public section

open MeasureTheory
open scoped ENNReal

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG

/-- The dimensional factor of an irrelevant label under a guard `γ ∈ [1, 2]`. -/
theorem irrelevantCarryFactor_le {k l : ℕ} (hkl : 3 ≤ k + l) {a γ : ℝ}
    (ha : 0 ≤ a) (haγ : a ≤ γ) (hγ1 : 1 ≤ γ) (hγ2 : γ ≤ 2) :
    4 * (a / 2) ^ k * (1 / 2) ^ l ≤ 4 * (γ / 2) ^ 3 := by
  have hk : (a / 2) ^ k ≤ (γ / 2) ^ k := pow_le_pow_left₀ (by positivity) (by linarith) _
  have hl : (1 / 2 : ℝ) ^ l ≤ (γ / 2) ^ l := pow_le_pow_left₀ (by norm_num) (by linarith) _
  calc
    _ ≤ 4 * (γ / 2) ^ k * (γ / 2) ^ l :=
      mul_le_mul (mul_le_mul_of_nonneg_left hk (by norm_num)) hl (by positivity) (by positivity)
    _ = 4 * (γ / 2) ^ (k + l) := by rw [pow_add]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (pow_le_pow_of_le_one (by positivity) (by linarith) hkl) (by norm_num)

/-- The small-disc rate: `4·(201/400)^3 ≤ 51/100`. -/
theorem smallDisc_carryFactor_le : 4 * ((201 / 200 : ℝ) / 2) ^ 3 ≤ 51 / 100 := by
  norm_num

/-- The small-disc carry leaves a margin of `2/25` below `decay(3/4)`. -/
theorem smallDisc_carry_add_margin_le_decay : (51 / 100 : ℝ) + 2 / 25 ≤ decay (3 / 4) := by
  have h4 : ((59 / 100 : ℝ)) ^ (4 : ℝ) ≤ (decay (3 / 4)) ^ (4 : ℝ) := by
    rw [decay, ← Real.rpow_mul (by norm_num)]
    norm_num
  have hd : 0 ≤ decay (3 / 4) := by rw [decay]; positivity
  have := (Real.rpow_le_rpow_iff (by norm_num : (0 : ℝ) ≤ 59 / 100) hd
    (by norm_num : (0 : ℝ) < 4)).mp h4
  linarith

/-- An inverse within `1/200` of one has norm at most `201/200`. -/
theorem norm_le_of_norm_sub_one_le_smallDisc {ζ : ℂ} (h : ‖ζ - 1‖ ≤ 1 / 200) :
    ‖ζ‖ ≤ 201 / 200 := by
  have := norm_le_norm_add_norm_sub' ζ 1
  rw [norm_one] at this
  linarith

/-- Under the small-disc guard `‖ζ‖ ≤ 201/200`, the uncontracted
irrelevant coefficient has a `51/100` pretrim carry. -/
theorem nativeLabelled_pretrimCarry_le_of_smallDisc
    {f m : ℕ} (hf : Even f) (dirs : Fin f → List (Fin 2))
    (hirr : 3 ≤ f/2 + (ordinaryJetOrder dirs + m))
    (T κ ρ R : ℝ) [Fact (0 < R*T)] (hρ : 0 ≤ ρ) (hR : 0 < R)
    (ζ : ℂ) (hζ : ‖ζ‖ ≤ 201/200)
    (μ : VectorMeasure ((Fin f ⊕ Fin m) → ℝ × ℝ) ℂ) :
    nativeJetMass T κ ρ (R/2) R dirs (ζ^(f/2) • μ) ≤
      (51/100 : ℝ≥0∞) * nativeJetMass T κ ρ R R dirs μ := by
  let k := f/2
  let l := ordinaryJetOrder dirs + m
  let F (r : ℝ) := ρ^f * (Real.sqrt r)^f * r^l / r^2
  have hF (r : ℝ) (hr : 0 ≤ r) : (Real.sqrt r)^f = r^k := by
    obtain ⟨n, hn⟩ := hf
    have hf' : f = 2*n := by omega
    have hk : k = n := by dsimp only [k]; omega
    rw [hf', hk, pow_mul, Real.sq_sqrt hr]
  have hdim : F (R/2) * ‖ζ‖^k =
      (4 * (‖ζ‖/2)^k * (1/2)^l) * F R := by
    dsimp only [F]
    rw [hF (R/2) (by positivity), hF R hR.le]
    simp only [div_pow, one_pow]
    field_simp [pow_ne_zero 2 hR.ne']
    ring
  have hcarry : 4 * (‖ζ‖/2)^k * (1/2)^l ≤ 51/100 :=
    (irrelevantCarryFactor_le hirr (norm_nonneg ζ) hζ (by norm_num) (by norm_num)).trans
      smallDisc_carryFactor_le
  have hcoeff : ENNReal.ofReal (F (R/2)) * ‖ζ ^ k‖ₑ ≤
      (51/100 : ℝ≥0∞) * ENNReal.ofReal (F R) := by
    have hFR : 0 ≤ F R := by dsimp only [F]; positivity
    rw [← ofReal_norm, norm_pow, ← ENNReal.ofReal_mul (by dsimp only [F]; positivity), hdim]
    have h3 : ENNReal.ofReal (51/100 : ℝ) = 51/100 := by
      rw [ENNReal.ofReal_div_of_pos (by norm_num : (0 : ℝ) < 100)]
      norm_num
    rw [← h3, ← ENNReal.ofReal_mul (by norm_num)]
    exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hcarry hFR)
  change ENNReal.ofReal (F (R/2)) *
      (∫⁻ x, referenceUV_torusSteinerWeight (R*T) κ (fun i => R • x i) ∂(ζ^k • μ).variation) ≤
    (51/100 : ℝ≥0∞) *
      (ENNReal.ofReal (F R) * ∫⁻ x, referenceUV_torusSteinerWeight (R*T) κ (fun i => R • x i) ∂μ.variation)
  rw [VectorMeasure.variation_smul, lintegral_smul_measure, ENNReal.smul_def, smul_eq_mul,
    ← enorm_eq_nnnorm, ← mul_assoc, ← mul_assoc]
  exact mul_le_mul' hcoeff le_rfl

/-- The plane irrelevant carry at the small-disc guard costs at most
`51/100` in the stored outgoing weight (cf. the `3/5` of
`nativePositionPlaneIrrelevantCarry_mass_le` under `17/16`). -/
theorem nativePositionPlaneIrrelevantCarry_mass_le_of_smallDisc
    {I : Type*} {f : I → ℕ} {m : ℕ} {dirs : ∀ i, Fin (f i) → List (Fin 2)}
    (hf : ∀ i, 0 < f i) (hEven : ∀ i, Even (f i))
    (hIrr : ∀ i, 3 ≤ f i/2 + (ordinaryJetOrder (dirs i) + m))
    (κ ρ R : ℝ) (hκ : 0 ≤ κ) (hρ : 0 ≤ ρ) (hR : 0 < R) (d ζ : ℂ)
    (hDiv : ‖ζ⁻¹ * d‖ ≤ 201/200)
    (U : ∀ i, VectorMeasure ((Fin (f i) ⊕ Fin m) → ℝ × ℝ) ℂ) :
    let trim (i : I) : NativePositionTrim (f i) m (dirs i) := .keep (hIrr i)
    nativeJetPlaneFamilyMass (fun l : NativePositionTrimFamilyLabel trim => f l.1)
      κ ρ (R/2) (R/2) (fun l => (trim l.1).directions l.2)
      (nativePositionTrimFamily trim nativePositionTrimGeometryP ζ
        (fun i => d^(f i/2) • U i)) ≤
      (51/100 : ℝ≥0∞) * nativeJetPlaneFamilyMass f κ ρ R R dirs U := by
  intro trim
  let : Fact (0 < R * (1 : ℝ)) := ⟨by simpa using hR⟩
  unfold nativeJetPlaneFamilyMass
  rw [ENNReal.tsum_sigma', ← ENNReal.tsum_mul_left]
  apply ENNReal.tsum_le_tsum
  intro i
  let k := f i / 2
  let l := ordinaryJetOrder (dirs i) + m
  let F (r : ℝ) := ρ^(f i) * (Real.sqrt r)^(f i) * r^l / r^2
  let scalar := (ζ⁻¹ * d)^k
  let hSlots : Nonempty (Fin (f i) ⊕ Fin m) := ⟨.inl ⟨0, hf i⟩⟩
  let _ := hSlots
  let unit : VectorMeasure ((Fin (f i) ⊕ Fin m) → ℝ × ℝ) ℂ :=
    VectorMeasure.dirac 0 1
  have hCoeff : ENNReal.ofReal (F (R/2)) * ‖scalar‖ₑ ≤
      (51/100 : ℝ≥0∞) * ENNReal.ofReal (F R) := by
    have h := nativeLabelled_pretrimCarry_le_of_smallDisc (hEven i) (dirs i) (hIrr i) 1 κ ρ R
      hρ hR (ζ⁻¹ * d) hDiv unit
    change nativeJetMass 1 κ ρ (R/2) R (dirs i) (scalar • unit) ≤ _ at h
    rw [nativeJetMass_smul_eq] at h
    dsimp only [unit] at h
    simp only [nativeJetMass_dirac_contact hSlots, enorm_one, mul_one] at h
    rw [mul_comm ‖scalar‖ₑ] at h
    exact h
  have hSpatial (x : (Fin (f i) ⊕ Fin m) → ℝ × ℝ) :
      referencePlanar_steinerWeight κ ((R/2) • x) ≤ referencePlanar_steinerWeight κ (R • x) := by
    rw [show (R/2) • x = (1/2 : ℝ) • (R • x) by
      rw [smul_smul]
      congr 1
      ring]
    exact referencePlanar_p115_steinerWeight_smul_le _ _ (by norm_num) (by norm_num) hκ _
  change (∑' _ : Unit, ENNReal.ofReal (F (R/2)) *
    ∫⁻ x, referencePlanar_steinerWeight κ ((R/2) • x)
      ∂((ζ⁻¹^k) • ((d^k) • U i)).variation) ≤
    (51/100 : ℝ≥0∞) * (ENNReal.ofReal (F R) *
      ∫⁻ x, referencePlanar_steinerWeight κ (R • x) ∂(U i).variation)
  rw [tsum_fintype, Fintype.sum_unique, smul_smul, ← mul_pow,
    VectorMeasure.variation_smul, lintegral_smul_measure, ENNReal.smul_def, smul_eq_mul,
    ← enorm_eq_nnnorm, ← mul_assoc, ← mul_assoc]
  exact mul_le_mul' hCoeff (lintegral_mono hSpatial)

end TiltedIsing.Impl.Reference.Packet7R1
