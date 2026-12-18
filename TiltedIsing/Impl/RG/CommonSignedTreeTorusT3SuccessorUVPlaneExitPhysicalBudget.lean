-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorUVPlaneExitPhysicalCapAssembly
import Mathlib.Tactic

/-! # Finiteness of the physical reserve budget (`hBres`)

`uvPlanePhysicalReserveBudget cap t s Ci Cg mag` is finite exactly when `cap` is finite and the two
geometric ratios `b₀`, `g₀` of its definition are below one. Their explicit real form is
`512 · #JetLeg · (Ci/s) · (cap + 7 t² s mag) < t²` and `1024 · Cg · s < t²`.
-/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Classical
open scoped ENNReal

/-- The budget is finite when the cap is finite and both ratios are below one. -/
theorem uvPlanePhysicalReserveBudget_ne_top {cap : ℝ≥0∞} {t s Ci Cg mag : ℝ} (ht : 0 < t)
    (hcap : cap ≠ ⊤)
    (hb : 512 * ((ENNReal.ofReal t)⁻¹) ^ 2 * ((Fintype.card JetLeg : ℝ≥0∞) *
        ENNReal.ofReal (Ci / s)) *
        (cap + ENNReal.ofReal (t ^ 2) * ENNReal.ofReal (14 * s * mag) / 2) < 1)
    (hg : 1024 * ((ENNReal.ofReal t)⁻¹) ^ 2 * ENNReal.ofReal (Cg * s) < 1) :
    uvPlanePhysicalReserveBudget cap t s Ci Cg mag ≠ ⊤ := by
  unfold uvPlanePhysicalReserveBudget
  have hT : (ENNReal.ofReal t)⁻¹ ≠ ⊤ := ENNReal.inv_ne_top.mpr (ENNReal.ofReal_pos.mpr ht).ne'
  have hd : (1 - 512 * ((ENNReal.ofReal t)⁻¹) ^ 2 * ((Fintype.card JetLeg : ℝ≥0∞) *
        ENNReal.ofReal (Ci / s)) *
        (cap + ENNReal.ofReal (t ^ 2) * ENNReal.ofReal (14 * s * mag) / 2)) *
      (1 - 1024 * ((ENNReal.ofReal t)⁻¹) ^ 2 * ENNReal.ofReal (Cg * s)) ≠ 0 :=
    mul_ne_zero (tsub_pos_iff_lt.mpr hb).ne' (tsub_pos_iff_lt.mpr hg).ne'
  have hn : 24576 * ((ENNReal.ofReal t)⁻¹) ^ 4 * cap ≠ ⊤ :=
    ENNReal.mul_ne_top (ENNReal.mul_ne_top (by simp) (ENNReal.pow_ne_top hT)) hcap
  have h1 : (24 : ℝ≥0∞) * cap / ENNReal.ofReal (t ^ 4) ≠ ⊤ :=
    ENNReal.div_ne_top (ENNReal.mul_ne_top (by simp) hcap)
      (ENNReal.ofReal_pos.mpr (pow_pos ht _)).ne'
  have h2 := ENNReal.div_ne_top hn hd
  exact ENNReal.add_ne_top.mpr ⟨ENNReal.add_ne_top.mpr ⟨h1, h2⟩, h2⟩

/-- The explicit real form of the two smallness conditions. -/
theorem uvPlanePhysicalReserveBudget_ne_top_of_real {t s Ci Cg mag c₀ : ℝ} (ht : 0 < t) (hs : 0 < s)
    (hCi : 0 ≤ Ci) (hCg : 0 ≤ Cg) (hmag : 0 ≤ mag) (hc₀ : 0 ≤ c₀)
    (hb : 512 * (Fintype.card JetLeg : ℝ) * (Ci / s) * (c₀ + 7 * t ^ 2 * s * mag) < t ^ 2)
    (hg : 1024 * Cg * s < t ^ 2) :
    uvPlanePhysicalReserveBudget (ENNReal.ofReal c₀) t s Ci Cg mag ≠ ⊤ := by
  have ht2 : 0 < t ^ 2 := pow_pos ht 2
  have hTi : (ENNReal.ofReal t)⁻¹ = ENNReal.ofReal t⁻¹ := (ENNReal.ofReal_inv_of_pos ht).symm
  have hT2 : ((ENNReal.ofReal t)⁻¹) ^ 2 = ENNReal.ofReal ((t⁻¹) ^ 2) := by
    rw [hTi, ENNReal.ofReal_pow (inv_nonneg.mpr ht.le)]
  have hCis : 0 ≤ Ci / s := div_nonneg hCi hs.le
  refine uvPlanePhysicalReserveBudget_ne_top ht ENNReal.ofReal_ne_top ?_ ?_
  · have hQ : ENNReal.ofReal (t ^ 2) * ENNReal.ofReal (14 * s * mag) / 2 =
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
      ← ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_lt_one]
    have : 512 * (t⁻¹) ^ 2 * ((Fintype.card JetLeg : ℝ) * (Ci / s)) *
        (c₀ + t ^ 2 * (14 * s * mag) / 2) =
        (512 * (Fintype.card JetLeg : ℝ) * (Ci / s) * (c₀ + 7 * t ^ 2 * s * mag)) / t ^ 2 := by
      field_simp
      ring
    rw [this, div_lt_one ht2]
    exact hb
  · have h1024 : (1024 : ℝ≥0∞) = ENNReal.ofReal 1024 := by simp
    rw [hT2, h1024, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
      ENNReal.ofReal_lt_one]
    have : 1024 * (t⁻¹) ^ 2 * (Cg * s) = (1024 * Cg * s) / t ^ 2 := by
      field_simp
    rw [this, div_lt_one ht2]
    exact hg

end TiltedIsing.Impl.RG.Packet3
