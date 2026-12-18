-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.DefsAnalytic
public import TiltedIsing.Impl.RG.PhysicalDispersion

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Tactic

/-!
# A common infrared shell scale for a parameter family

This conditional constructor records the scale-selection step after a common simple-zero bound
and common torus separation have been proved. Its inputs are proof data; it is not the source
family theorem itself (§5.4.1 [`sec:infrared-scales`]; the proof of Lemma 5.26 [`lem:dressed-dispersion-family`]).
-/

@[expose] public section

namespace TiltedIsing.Impl.RG

/-- Centered local representatives are invariant under a momentum period
(§5.4.3 [`sec:physical-matching`]). -/
theorem physicalTorusChartDifference_addPeriod (k p : ℝ × ℝ) (m n : ℤ) :
    physicalTorusChartDifference
      (k + (2 * Real.pi * (m : ℝ), 2 * Real.pi * (n : ℝ))) p =
      physicalTorusChartDifference k p := by
  have hden : 2 * Real.pi ≠ 0 := by positivity
  have hfirst :
      (k.1 + 2 * Real.pi * (m : ℝ) - p.1 + Real.pi) / (2 * Real.pi) =
        (k.1 - p.1 + Real.pi) / (2 * Real.pi) + (m : ℝ) := by
    field_simp
    ring
  have hsecond :
      (k.2 + 2 * Real.pi * (n : ℝ) - p.2 + Real.pi) / (2 * Real.pi) =
        (k.2 - p.2 + Real.pi) / (2 * Real.pi) + (n : ℝ) := by
    field_simp
    ring
  apply Prod.ext
  · simp only [physicalTorusChartDifference, Prod.fst_add]
    rw [hfirst, Int.floor_add_intCast]
    simp only [Int.cast_add]
    ring
  · simp only [physicalTorusChartDifference, Prod.snd_add]
    rw [hsecond, Int.floor_add_intCast]
    simp only [Int.cast_add]
    ring

/-- The adapted cutoff is periodic because it is evaluated on centered local representatives. -/
theorem physicalDispersionCutoff_periodic (P : PhysicalDispersionSetup)
    (k : ℝ × ℝ) (m n : ℤ) :
    physicalDispersionCutoff P
        (k + (2 * Real.pi * (m : ℝ), 2 * Real.pi * (n : ℝ))) =
      physicalDispersionCutoff P k := by
  unfold physicalDispersionCutoff
  rw [physicalTorusChartDifference_addPeriod, physicalTorusChartDifference_addPeriod]

/-- The physical dressed dispersion inherits momentum periodicity from the bare symbol. -/
theorem physicalDressedDispersion_periodic (P : PhysicalDispersionSetup)
    (k : ℝ × ℝ) (m n : ℤ) :
    physicalDressedDispersion P
        (k + (2 * Real.pi * (m : ℝ), 2 * Real.pi * (n : ℝ))) =
      physicalDressedDispersion P k := by
  unfold physicalDressedDispersion
  rw [P.mu_periodic k m n]
  simp only [physicalTorusChartDifference_addPeriod]

/-- Source shell inputs for a family after its uniform local lower bounds and zero separation
have been established. The local-bound clauses are the uniform form of §5.4.1 [`sec:infrared-scales`]; the common
cutoff is the source profile from §5.4.1 [`sec:infrared-scales`]. -/
structure UniformInfraredShellFamilyData (ι : Type*) where
  dispersion : ι → ShellDispersionData
  localRadius : ℝ
  localConstant : ℝ
  localRadius_pos : 0 < localRadius
  localConstant_pos : 0 < localConstant
  localLowerBound : ∀ i flavor q,
    q ∈ Metric.ball (0 : ℝ × ℝ) localRadius →
      localConstant * momentumNorm q ≤
          ‖(dispersion i).D ((dispersion i).p flavor + q)‖ ∧
        localConstant * momentumNorm q ≤
          ‖(dispersion i).differential flavor q‖
  zeroSeparation : ℝ
  zeroSeparation_pos : 0 < zeroSeparation
  zeroSeparation_le : ∀ i,
    zeroSeparation ≤ momentumTorusDistance
      ((dispersion i).p 0) ((dispersion i).p 1)
  chi : ℝ × ℝ → ℝ
  chi_gevreyTwo : IsGevreyTwo chi
  chi_even : ∀ q, chi (-q) = chi q
  chi_radial : ∀ q r, momentumNorm q = momentumNorm r → chi q = chi r
  chi_antitone : ∀ q r, momentumNorm q ≤ momentumNorm r → chi r ≤ chi q
  chi_one : ∀ q, momentumNorm q ≤ 1 → chi q = 1
  chi_zero : ∀ q, 2 ≤ momentumNorm q → chi q = 0

/-- One common positive shell scale chosen below the uniform radius and the uniform zero
separation. -/
noncomputable def uniformInfraredShellScale {ι : Type*}
    (F : UniformInfraredShellFamilyData ι) : {x : ℝ // 0 < x} :=
  ⟨min (min 1 F.localRadius / 16) (F.zeroSeparation / 16), by
    apply lt_min
    · exact div_pos (lt_min (by norm_num) F.localRadius_pos) (by norm_num)
    · exact div_pos F.zeroSeparation_pos (by norm_num)⟩

/-- A common lower bound for the canonical local radii, derived from the family-wide simple-zero
estimate. -/
theorem uniformInfraredShellFamily_radius_lower_bound {ι : Type*}
    (F : UniformInfraredShellFamilyData ι) (i : ι) (flavor : Fin 2) :
    min 1 F.localRadius / 2 ≤ shellLocalRadius (F.dispersion i) flavor :=
  shellLocalRadius_ge_half_min_one_of_uniform_lower_bounds F.dispersion
    F.localRadius F.localConstant F.localRadius_pos F.localConstant_pos
    F.localLowerBound i flavor

theorem uniformInfraredShellScale_chartRadius {ι : Type*}
    (F : UniformInfraredShellFamilyData ι) :
    4 * (uniformInfraredShellScale F).1 < Real.pi := by
  have hm : 0 < min 1 F.localRadius := lt_min (by norm_num) F.localRadius_pos
  have hd : (uniformInfraredShellScale F).1 ≤ min 1 F.localRadius / 16 :=
    min_le_left _ _
  have hle : 4 * (uniformInfraredShellScale F).1 ≤ (1 : ℝ) / 4 := by
    have hmle : min 1 F.localRadius ≤ 1 := min_le_left _ _
    nlinarith
  exact hle.trans_lt (by nlinarith [Real.pi_gt_three])

theorem uniformInfraredShellScale_localRadius {ι : Type*}
    (F : UniformInfraredShellFamilyData ι) (i : ι) (flavor : Fin 2) :
    4 * (uniformInfraredShellScale F).1 <
      shellLocalRadius (F.dispersion i) flavor := by
  have hm : 0 < min 1 F.localRadius := lt_min (by norm_num) F.localRadius_pos
  have hd : (uniformInfraredShellScale F).1 ≤ min 1 F.localRadius / 16 :=
    min_le_left _ _
  have hfamily := uniformInfraredShellFamily_radius_lower_bound F i flavor
  have hle : 4 * (uniformInfraredShellScale F).1 ≤ min 1 F.localRadius / 4 := by
    nlinarith
  have hstrict : min 1 F.localRadius / 4 < min 1 F.localRadius / 2 := by
    linarith
  exact hle.trans_lt (hstrict.trans_le hfamily)

theorem uniformInfraredShellScale_separation {ι : Type*}
    (F : UniformInfraredShellFamilyData ι) (i : ι) :
    8 * (uniformInfraredShellScale F).1 <
      momentumTorusDistance ((F.dispersion i).p 0) ((F.dispersion i).p 1) := by
  have hd : (uniformInfraredShellScale F).1 ≤ F.zeroSeparation / 16 :=
    min_le_right _ _
  have hhalf : 8 * (uniformInfraredShellScale F).1 ≤ F.zeroSeparation / 2 := by
    nlinarith
  have hstrict : F.zeroSeparation / 2 < F.zeroSeparation := by
    linarith [F.zeroSeparation_pos]
  exact (hhalf.trans_lt hstrict).trans_le (F.zeroSeparation_le i)

/-- Construct every shell datum with the same `d_*` once a common local lower bound and
separation are available. The radius clause follows from the canonical supremum radius, so the
scale does not depend on arbitrary local witness choices. -/
noncomputable def uniformInfraredShellFamilyData.shell {ι : Type*}
    (F : UniformInfraredShellFamilyData ι)
    (i : ι) : InfraredShellData :=
  { toShellDispersionData := F.dispersion i
    dStar := uniformInfraredShellScale F
    chi := F.chi
    chart_radius := uniformInfraredShellScale_chartRadius F
    dStar_small := fun flavor => uniformInfraredShellScale_localRadius F i flavor
    zero_separation := uniformInfraredShellScale_separation F i
    chi_gevreyTwo := F.chi_gevreyTwo
    chi_even := F.chi_even
    chi_radial := F.chi_radial
    chi_antitone := F.chi_antitone
    chi_one := F.chi_one
    chi_zero := F.chi_zero }

theorem uniformInfraredShellFamilyData.shell_dStar {ι : Type*}
    (F : UniformInfraredShellFamilyData ι) (i : ι) :
    (uniformInfraredShellFamilyData.shell F i).dStar = uniformInfraredShellScale F := rfl

end TiltedIsing.Impl.RG

