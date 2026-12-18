-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorUVPlaneExitPhysicalAllRoots
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorUVPlaneExitPhysicalBudget
public import TiltedIsing.Impl.RG.FirstStepFamilyData
import Mathlib.Tactic

/-! # Explicit constants in the patch-Gram cap of the plane exit

The family data `K : FirstStepFamilyData` bound the two spatial sums in the hypotheses of
`physicalT3_uvPlaneAssignedTuple_allSlotsMass_le_of_patchGram`: the weighted external mass by
`externalMass` and the weighted fast envelope by `rowMass`. With the activity budget `d` the cap is
at most `6 * externalMass * d` provided `4 Gr d / v ≤ 1/4` (`uvPlaneExit_cap_le`), and the reserve
budget is at most `196632 c₀ / t^4` provided `512 |JetLeg| (Ci / s) (c₀ + 7 t² s mag) ≤ t² / 2` and
`1024 Cg s ≤ t² / 2` (`uvPlanePhysicalReserveBudget_toReal_le`).
-/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Classical
open scoped ENNReal

/-- The weighted external kernel has finite exponential mass at any allowed exponent. -/
theorem uvPlaneExit_external_tsum_le {ι : Type*} {C : FirstStepFamilyConstants}
    (K : FirstStepFamilyData ι C) (x : ι) {a : ℝ} (ha : a ≤ C.externalExponent) :
    (∑' z : Pt, ENNReal.ofReal (firstIntegrationSpatialWeight a z * ‖K.externalKernel x z‖)) ≤
      ENNReal.ofReal C.externalMass := by
  have hle (z : Pt) : firstIntegrationSpatialWeight a z * ‖K.externalKernel x z‖ ≤
      firstIntegrationSpatialWeight C.externalExponent z * ‖K.externalKernel x z‖ :=
    mul_le_mul_of_nonneg_right
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right ha (Real.sqrt_nonneg _))) (norm_nonneg _)
  have hnn (z : Pt) : 0 ≤ firstIntegrationSpatialWeight a z * ‖K.externalKernel x z‖ :=
    mul_nonneg (Real.exp_nonneg _) (norm_nonneg _)
  have hsum := (K.external_summable x).of_nonneg_of_le hnn hle
  rw [← ENNReal.ofReal_tsum_of_nonneg hnn hsum]
  refine ENNReal.ofReal_le_ofReal ((hsum.tsum_le_tsum hle (K.external_summable x)).trans ?_)
  exact K.external_mass x

/-- The weighted fast row envelope has finite mass at any allowed exponent. -/
theorem uvPlaneExit_select_tsum_le {ι : Type*} {C : FirstStepFamilyConstants}
    (K : FirstStepFamilyData ι C) (x : ι) {a : ℝ} (ha : a ≤ C.rowExponent) :
    (8 * ENNReal.ofReal (Real.exp 2)) * ∑' z : Pt, ENNReal.ofReal
      ‖(firstIntegrationSpatialWeight a z : ℂ) * K.covariance.kernel x z‖ ≤
      ENNReal.ofReal (8 * Real.exp 2 * C.rowMass) := by
  have hle (z : Pt) : ‖(firstIntegrationSpatialWeight a z : ℂ) * K.covariance.kernel x z‖ ≤
      firstIntegrationTreeSpatialWeight C.rowExponent z * K.envelope z := by
    have hw0 : 0 ≤ firstIntegrationSpatialWeight a z := Real.exp_nonneg _
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hw0]
    have h1 : firstIntegrationSpatialWeight a z ≤ firstIntegrationTreeSpatialWeight C.rowExponent z := by
      unfold firstIntegrationSpatialWeight firstIntegrationTreeSpatialWeight
      refine Real.exp_le_exp.mpr (le_trans (mul_le_mul_of_nonneg_right ha (Real.sqrt_nonneg _)) ?_)
      exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (by linarith))
        (le_of_lt C.rowExponent_pos)
    exact mul_le_mul h1 (K.ordinary_le x z) (norm_nonneg _) (hw0.trans h1)
  have hnn (z : Pt) : 0 ≤ ‖(firstIntegrationSpatialWeight a z : ℂ) * K.covariance.kernel x z‖ :=
    norm_nonneg _
  have hsum := K.envelope_summable.of_nonneg_of_le hnn hle
  rw [← ENNReal.ofReal_tsum_of_nonneg hnn hsum]
  have h8 : (8 : ℝ≥0∞) = ENNReal.ofReal 8 := by simp
  rw [h8, ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  exact mul_le_mul_of_nonneg_left ((hsum.tsum_le_tsum hle K.envelope_summable).trans K.envelope_mass)
    (by positivity)

/-- The cap of the patch-Gram theorem is at most `6 M d` when the primitive activity budget `d`
satisfies `4 G d / v <= 1/4`. -/
theorem uvPlaneExit_cap_le {d Gr v M : ℝ} (hd : 0 ≤ d) (hGr : 0 ≤ Gr) (hv : 0 < v) (hM : 0 ≤ M)
    (hθ : 4 * (Gr * d / v) ≤ 1/4) {S : ℝ≥0∞} (hS : S ≤ ENNReal.ofReal M) :
    4 * (ENNReal.ofReal Gr * ENNReal.ofReal d / ENNReal.ofReal v) < 1 ∧
    (ENNReal.ofReal d / (1 - 4 * (ENNReal.ofReal Gr * ENNReal.ofReal d / ENNReal.ofReal v))) *
      (4 * S) ≤ ENNReal.ofReal (6 * M * d) := by
  have hθ0 : 0 ≤ 4 * (Gr * d / v) := by positivity
  have h4 : (4 : ℝ≥0∞) = ENNReal.ofReal 4 := by simp
  have hθe : 4 * (ENNReal.ofReal Gr * ENNReal.ofReal d / ENNReal.ofReal v) =
      ENNReal.ofReal (4 * (Gr * d / v)) := by
    rw [h4, ← ENNReal.ofReal_mul hGr, ← ENNReal.ofReal_div_of_pos hv, ← ENNReal.ofReal_mul (by norm_num)]
  refine ⟨?_, ?_⟩
  · rw [hθe]
    exact ENNReal.ofReal_lt_one.mpr (by linarith)
  · rw [hθe, ← ENNReal.ofReal_one, ← ENNReal.ofReal_sub _ hθ0,
      ← ENNReal.ofReal_div_of_pos (by linarith)]
    calc ENNReal.ofReal (d / (1 - 4 * (Gr * d / v))) * (4 * S)
        ≤ ENNReal.ofReal (d / (1 - 4 * (Gr * d / v))) * (4 * ENNReal.ofReal M) :=
          mul_le_mul' le_rfl (mul_le_mul' le_rfl hS)
      _ = ENNReal.ofReal (d / (1 - 4 * (Gr * d / v)) * (4 * M)) := by
          rw [h4, ← ENNReal.ofReal_mul (by norm_num),
            ← ENNReal.ofReal_mul (div_nonneg hd (by linarith))]
      _ ≤ ENNReal.ofReal (6 * M * d) := by
          refine ENNReal.ofReal_le_ofReal ?_
          have h1 : 3/4 ≤ 1 - 4 * (Gr * d / v) := by linarith
          have h2 : d / (1 - 4 * (Gr * d / v)) ≤ d / (3/4) :=
            div_le_div_of_nonneg_left hd (by norm_num) h1
          calc d / (1 - 4 * (Gr * d / v)) * (4 * M) ≤ d / (3/4) * (4 * M) :=
                mul_le_mul_of_nonneg_right h2 (by positivity)
            _ ≤ 6 * M * d := by
                have : d / (3/4) * (4 * M) = 16/3 * M * d := by ring
                rw [this]
                nlinarith [mul_nonneg hM hd]

/-- The magnitude of the compensating jet is at most the sup norm of the chart parameter. -/
theorem coefficientRgCompensatingJet_magnitude_le (y : PhysicalChartParameter) :
    ((coefficientRgCompensatingJet y).magnitude : ℝ) ≤ ‖y‖ := by
  have h1 : ‖y.1‖₊ ≤ ‖y‖₊ := by exact_mod_cast norm_fst_le y
  have h2 : ‖y.2.1‖₊ ≤ ‖y‖₊ := by exact_mod_cast (norm_fst_le y.2).trans (norm_snd_le y)
  have h3 : ‖y.2.2‖₊ ≤ ‖y‖₊ := by exact_mod_cast (norm_snd_le y.2).trans (norm_snd_le y)
  have hq : ‖(coefficientRgCompensatingJet y).quartic‖₊ ≤ ‖y‖₊ := by
    simp [coefficientRgCompensatingJet]
  have hnu : Finset.univ.sup (fun w : Fin 2 => ‖(coefficientRgCompensatingJet y).nu w‖₊) ≤ ‖y‖₊ := by
    refine Finset.sup_le fun w _ => ?_
    fin_cases w <;> simpa [coefficientRgCompensatingJet] using h1
  have hsl : Finset.univ.sup (fun wa : Fin 2 × Fin 2 =>
      ‖(coefficientRgCompensatingJet y).slope wa.1 wa.2‖₊) ≤ ‖y‖₊ := by
    refine Finset.sup_le fun wa _ => ?_
    obtain ⟨w, a⟩ := wa
    fin_cases w <;> fin_cases a <;> simp [coefficientRgCompensatingJet] <;>
      first | exact h2 | exact h3
  have : (coefficientRgCompensatingJet y).magnitude ≤ ‖y‖₊ := max_le (max_le hnu hsl) hq
  exact_mod_cast this

/-- The reserve budget is at most `196632 c₀ / t^4` once both geometric ratios are at most one half. -/
theorem uvPlanePhysicalReserveBudget_toReal_le {t s Ci Cg mag c₀ : ℝ} (ht : 0 < t) (hs : 0 < s)
    (hCi : 0 ≤ Ci) (hCg : 0 ≤ Cg) (hmag : 0 ≤ mag) (hc₀ : 0 ≤ c₀)
    (hb : 512 * (Fintype.card JetLeg : ℝ) * (Ci / s) * (c₀ + 7 * t ^ 2 * s * mag) ≤ t ^ 2 / 2)
    (hg : 1024 * Cg * s ≤ t ^ 2 / 2) :
    (uvPlanePhysicalReserveBudget (ENNReal.ofReal c₀) t s Ci Cg mag).toReal ≤
      196632 * c₀ / t ^ 4 := by
  have ht2 : 0 < t ^ 2 := pow_pos ht 2
  have ht4 : 0 < t ^ 4 := pow_pos ht 4
  have hTi : (ENNReal.ofReal t)⁻¹ = ENNReal.ofReal t⁻¹ := (ENNReal.ofReal_inv_of_pos ht).symm
  have hT2 : ((ENNReal.ofReal t)⁻¹) ^ 2 = ENNReal.ofReal ((t⁻¹) ^ 2) := by
    rw [hTi, ENNReal.ofReal_pow (inv_nonneg.mpr ht.le)]
  have hT4 : ((ENNReal.ofReal t)⁻¹) ^ 4 = ENNReal.ofReal ((t⁻¹) ^ 4) := by
    rw [hTi, ENNReal.ofReal_pow (inv_nonneg.mpr ht.le)]
  have hCis : 0 ≤ Ci / s := div_nonneg hCi hs.le
  have hb₀ : 512 * ((ENNReal.ofReal t)⁻¹) ^ 2 * ((Fintype.card JetLeg : ℝ≥0∞) *
        ENNReal.ofReal (Ci / s)) *
        (ENNReal.ofReal c₀ + ENNReal.ofReal (t ^ 2) * ENNReal.ofReal (14 * s * mag) / 2) ≤
      ENNReal.ofReal (1 / 2) := by
    have hQ : ENNReal.ofReal (t ^ 2) * ENNReal.ofReal (14 * s * mag) / 2 =
        ENNReal.ofReal (t ^ 2 * (14 * s * mag) / 2) := by
      rw [← ENNReal.ofReal_mul ht2.le]
      rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by simp,
        ← ENNReal.ofReal_div_of_pos (by norm_num)]
    have hsum : ENNReal.ofReal c₀ + ENNReal.ofReal (t ^ 2 * (14 * s * mag) / 2) =
        ENNReal.ofReal (c₀ + t ^ 2 * (14 * s * mag) / 2) :=
      (ENNReal.ofReal_add hc₀ (by positivity)).symm
    have hcard : (Fintype.card JetLeg : ℝ≥0∞) = ENNReal.ofReal (Fintype.card JetLeg : ℝ) :=
      (ENNReal.ofReal_natCast _).symm
    have h512 : (512 : ℝ≥0∞) = ENNReal.ofReal 512 := by simp
    rw [hQ, hsum, hT2, hcard, h512, ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have : 512 * (t⁻¹) ^ 2 * ((Fintype.card JetLeg : ℝ) * (Ci / s)) *
        (c₀ + t ^ 2 * (14 * s * mag) / 2) =
        (512 * (Fintype.card JetLeg : ℝ) * (Ci / s) * (c₀ + 7 * t ^ 2 * s * mag)) / t ^ 2 := by
      field_simp
      ring
    rw [this, div_le_iff₀ ht2]
    linarith
  have hg₀ : 1024 * ((ENNReal.ofReal t)⁻¹) ^ 2 * ENNReal.ofReal (Cg * s) ≤ ENNReal.ofReal (1 / 2) := by
    have h1024 : (1024 : ℝ≥0∞) = ENNReal.ofReal 1024 := by simp
    rw [hT2, h1024, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have : 1024 * (t⁻¹) ^ 2 * (Cg * s) = (1024 * Cg * s) / t ^ 2 := by
      field_simp
    rw [this, div_le_iff₀ ht2]
    linarith
  have hhalf : (1 : ℝ≥0∞) - ENNReal.ofReal (1 / 2) = ENNReal.ofReal (1 / 2) := by
    rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_sub _ (by norm_num)]
    norm_num
  have hden : ENNReal.ofReal (1 / 4) ≤ (1 - 512 * ((ENNReal.ofReal t)⁻¹) ^ 2 *
        ((Fintype.card JetLeg : ℝ≥0∞) * ENNReal.ofReal (Ci / s)) *
        (ENNReal.ofReal c₀ + ENNReal.ofReal (t ^ 2) * ENNReal.ofReal (14 * s * mag) / 2)) *
      (1 - 1024 * ((ENNReal.ofReal t)⁻¹) ^ 2 * ENNReal.ofReal (Cg * s)) := by
    have h1 := tsub_le_tsub_left hb₀ (1 : ℝ≥0∞)
    have h2 := tsub_le_tsub_left hg₀ (1 : ℝ≥0∞)
    rw [hhalf] at h1 h2
    calc ENNReal.ofReal (1 / 4) = ENNReal.ofReal (1 / 2) * ENNReal.ofReal (1 / 2) := by
          rw [← ENNReal.ofReal_mul (by norm_num)]
          norm_num
      _ ≤ _ := mul_le_mul' h1 h2
  have hnum : 24576 * ((ENNReal.ofReal t)⁻¹) ^ 4 * ENNReal.ofReal c₀ =
      ENNReal.ofReal (24576 * (t⁻¹) ^ 4 * c₀) := by
    rw [hT4, show (24576 : ℝ≥0∞) = ENNReal.ofReal 24576 by simp,
      ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul (by positivity)]
  have hfirst : (24 : ℝ≥0∞) * ENNReal.ofReal c₀ / ENNReal.ofReal (t ^ 4) =
      ENNReal.ofReal (24 * c₀ / t ^ 4) := by
    rw [show (24 : ℝ≥0∞) = ENNReal.ofReal 24 by simp, ← ENNReal.ofReal_mul (by norm_num),
      ← ENNReal.ofReal_div_of_pos ht4]
  have hsecond : (24576 * ((ENNReal.ofReal t)⁻¹) ^ 4 * ENNReal.ofReal c₀) /
      ((1 - 512 * ((ENNReal.ofReal t)⁻¹) ^ 2 *
        ((Fintype.card JetLeg : ℝ≥0∞) * ENNReal.ofReal (Ci / s)) *
        (ENNReal.ofReal c₀ + ENNReal.ofReal (t ^ 2) * ENNReal.ofReal (14 * s * mag) / 2)) *
      (1 - 1024 * ((ENNReal.ofReal t)⁻¹) ^ 2 * ENNReal.ofReal (Cg * s))) ≤
      ENNReal.ofReal (4 * (24576 * (t⁻¹) ^ 4 * c₀)) := by
    rw [hnum]
    refine (ENNReal.div_le_div_left hden _).trans_eq ?_
    rw [← ENNReal.ofReal_div_of_pos (by norm_num)]
    congr 1
    ring
  have hall : uvPlanePhysicalReserveBudget (ENNReal.ofReal c₀) t s Ci Cg mag ≤
      ENNReal.ofReal (196632 * c₀ / t ^ 4) := by
    unfold uvPlanePhysicalReserveBudget
    dsimp only
    rw [hfirst]
    calc _ ≤ ENNReal.ofReal (24 * c₀ / t ^ 4) + ENNReal.ofReal (4 * (24576 * (t⁻¹) ^ 4 * c₀)) +
          ENNReal.ofReal (4 * (24576 * (t⁻¹) ^ 4 * c₀)) :=
          add_le_add (add_le_add le_rfl hsecond) hsecond
      _ = ENNReal.ofReal (24 * c₀ / t ^ 4 + 4 * (24576 * (t⁻¹) ^ 4 * c₀) +
          4 * (24576 * (t⁻¹) ^ 4 * c₀)) := by
          rw [← ENNReal.ofReal_add (by positivity) (by positivity),
            ← ENNReal.ofReal_add (by positivity) (by positivity)]
      _ = _ := by
          congr 1
          field_simp
          ring
  exact ENNReal.toReal_le_of_le_ofReal (by positivity) hall

end TiltedIsing.Impl.RG.Packet3
