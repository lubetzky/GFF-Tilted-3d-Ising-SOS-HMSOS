-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.DressedDispersionSourceLocalGevrey
public import TiltedIsing.Impl.RG.InfraredCovarianceFourier
public import TiltedIsing.Impl.RG.PhysicalDispersion

import Mathlib.Topology.Algebra.Order.Floor
import Mathlib.Topology.Basic
import Mathlib.Tactic

/-!
# Local charts for periodic compactly supported corrections

Away from a centered-chart seam, the centered representative is a fixed translate locally.
This is the local step needed to transfer the compactly supported Gevrey bounds to the torus
extension in `eq:physical-dispersion` (§5.4.3 [`sec:physical-matching`]).
-/

@[expose] public section

namespace TiltedIsing.Impl.RG

open Filter
open scoped Topology
open scoped ContDiff

/-- The first normalized coordinate whose integer part selects a centered torus representative. -/
noncomputable def physicalChartFloorCoordinate1 (p z : ℝ × ℝ) : ℝ :=
  (z.1 - p.1 + Real.pi) / (2 * Real.pi)

/-- The second normalized coordinate whose integer part selects a centered torus representative. -/
noncomputable def physicalChartFloorCoordinate2 (p z : ℝ × ℝ) : ℝ :=
  (z.2 - p.2 + Real.pi) / (2 * Real.pi)

/-- At a point away from either chart seam, the centered displacement agrees locally with a fixed
affine translate. The excluded seam is exactly where the support-radius argument makes the
periodic extension locally zero (§5.4.3 [`sec:physical-matching`]). -/
theorem physicalTorusChartDifference_eventually_affine
    (k p : ℝ × ℝ)
    (h₁ : physicalChartFloorCoordinate1 p k ≠
      (⌊physicalChartFloorCoordinate1 p k⌋ : ℤ))
    (h₂ : physicalChartFloorCoordinate2 p k ≠
      (⌊physicalChartFloorCoordinate2 p k⌋ : ℤ)) :
    ∃ m n : ℤ,
      physicalTorusChartDifference k p =
        k - p - (2 * Real.pi * (m : ℝ), 2 * Real.pi * (n : ℝ)) ∧
      (fun z => physicalTorusChartDifference z p) =ᶠ[nhds k]
        fun z => z - p - (2 * Real.pi * (m : ℝ), 2 * Real.pi * (n : ℝ)) := by
  let a₁ := physicalChartFloorCoordinate1 p
  let a₂ := physicalChartFloorCoordinate2 p
  let m : ℤ := ⌊a₁ k⌋
  let n : ℤ := ⌊a₂ k⌋
  have hmlo : (m : ℝ) < a₁ k := by
    dsimp [m]
    exact lt_of_le_of_ne (Int.floor_le _) (Ne.symm h₁)
  have hmhi : a₁ k < (m : ℝ) + 1 := by
    dsimp [m]
    exact Int.lt_floor_add_one _
  have hnlo : (n : ℝ) < a₂ k := by
    dsimp [n]
    exact lt_of_le_of_ne (Int.floor_le _) (Ne.symm h₂)
  have hnhi : a₂ k < (n : ℝ) + 1 := by
    dsimp [n]
    exact Int.lt_floor_add_one _
  have ha₁cont : Continuous a₁ := by
    change Continuous fun z : ℝ × ℝ =>
      (z.1 - p.1 + Real.pi) / (2 * Real.pi)
    fun_prop
  have ha₂cont : Continuous a₂ := by
    change Continuous fun z : ℝ × ℝ =>
      (z.2 - p.2 + Real.pi) / (2 * Real.pi)
    fun_prop
  have hnear₁ : a₁ ⁻¹' Set.Ioo (m : ℝ) ((m : ℝ) + 1) ∈ 𝓝 k :=
    (isOpen_Ioo.preimage ha₁cont).mem_nhds ⟨hmlo, hmhi⟩
  have hnear₂ : a₂ ⁻¹' Set.Ioo (n : ℝ) ((n : ℝ) + 1) ∈ 𝓝 k :=
    (isOpen_Ioo.preimage ha₂cont).mem_nhds ⟨hnlo, hnhi⟩
  have hpoint : physicalTorusChartDifference k p =
      k - p - (2 * Real.pi * (m : ℝ), 2 * Real.pi * (n : ℝ)) := by
    ext <;> simp [physicalTorusChartDifference, a₁, a₂, m, n,
      physicalChartFloorCoordinate1, physicalChartFloorCoordinate2] <;> ring
  refine ⟨m, n, hpoint, ?_⟩
  filter_upwards [hnear₁, hnear₂] with z hz₁ hz₂
  have hmz : ⌊a₁ z⌋ = m := by
    apply Int.floor_eq_on_Ico m
    exact ⟨hz₁.1.le, hz₁.2⟩
  have hnz : ⌊a₂ z⌋ = n := by
    apply Int.floor_eq_on_Ico n
    exact ⟨hz₂.1.le, hz₂.2⟩
  have hwrapz : physicalTorusChartDifference z p =
      (z.1 - p.1 - 2 * Real.pi * (m : ℝ),
        z.2 - p.2 - 2 * Real.pi * (n : ℝ)) := by
    change (z.1 - p.1 - 2 * Real.pi * (⌊a₁ z⌋ : ℤ),
        z.2 - p.2 - 2 * Real.pi * (⌊a₂ z⌋ : ℤ)) = _
    rw [hmz, hnz]
  ext <;> simp [hwrapz, dressedDispersionFamilyPeriod] <;> ring

private theorem abs_fst_le_momentumNorm_period (q : ℝ × ℝ) :
    |q.1| ≤ momentumNorm q := by
  unfold momentumNorm
  calc
    |q.1| = Real.sqrt (q.1 ^ 2) := by rw [Real.sqrt_sq_eq_abs]
    _ ≤ Real.sqrt (q.1 ^ 2 + q.2 ^ 2) :=
      Real.sqrt_le_sqrt (by nlinarith [sq_nonneg q.2])

private theorem abs_snd_le_momentumNorm_period (q : ℝ × ℝ) :
    |q.2| ≤ momentumNorm q := by
  unfold momentumNorm
  calc
    |q.2| = Real.sqrt (q.2 ^ 2) := by rw [Real.sqrt_sq_eq_abs]
    _ ≤ Real.sqrt (q.1 ^ 2 + q.2 ^ 2) :=
      Real.sqrt_le_sqrt (by nlinarith [sq_nonneg q.1])

/-- On a first-coordinate chart seam, the wrapped coordinate stays outside every fixed support
radius smaller than `π` in a neighborhood (§5.4.3 [`sec:physical-matching`]). -/
theorem physicalTorusChartDifference_firstCoord_eventually_outside
    (k p : ℝ × ℝ) (R : ℝ) (hR : 0 ≤ R) (hRpi : R < Real.pi)
    (hseam : physicalChartFloorCoordinate1 p k =
      (⌊physicalChartFloorCoordinate1 p k⌋ : ℤ)) :
    ∀ᶠ z in 𝓝 k, R < |(physicalTorusChartDifference z p).1| := by
  let a := physicalChartFloorCoordinate1 p
  let n : ℤ := ⌊a k⌋
  let ε := (Real.pi - R) / (4 * Real.pi)
  have hπ : 0 < Real.pi := Real.pi_pos
  have hε : 0 < ε := by dsimp [ε]; exact div_pos (sub_pos.mpr hRpi) (by positivity)
  have hεlt : ε < 1 := by
    dsimp [ε]
    have hnum : 0 < Real.pi - R := sub_pos.mpr hRpi
    have hden : 0 < 4 * Real.pi := by positivity
    rw [div_lt_one hden]
    nlinarith
  have hεmul : 2 * Real.pi * ε = (Real.pi - R) / 2 := by
    dsimp [ε]
    field_simp [ne_of_gt hπ]
    ring
  have hleftThreshold : R < Real.pi - 2 * Real.pi * ε := by
    rw [hεmul]
    linarith
  have hrightThreshold : -Real.pi + 2 * Real.pi * ε < -R := by
    rw [hεmul]
    linarith
  have haCont : Continuous a := by
    change Continuous fun z : ℝ × ℝ =>
      (z.1 - p.1 + Real.pi) / (2 * Real.pi)
    fun_prop
  have hnear : a ⁻¹' Set.Ioo ((n : ℝ) - ε) ((n : ℝ) + ε) ∈ 𝓝 k := by
    have hnk : a k = n := by simpa [n, a] using hseam
    have hmem : a k ∈ Set.Ioo ((n : ℝ) - ε) ((n : ℝ) + ε) := by
      rw [hnk]
      exact ⟨by linarith [hε], by linarith [hε]⟩
    exact (isOpen_Ioo.preimage haCont).mem_nhds hmem
  filter_upwards [hnear] with z hz
  by_cases hleft : a z < (n : ℝ)
  · have hfloor : ⌊a z⌋ = n - 1 := by
      apply Int.floor_eq_on_Ico (n - 1)
      constructor
      · have hgap : (n : ℝ) - 1 < (n : ℝ) - ε := by linarith [hεlt]
        exact_mod_cast (hgap.trans hz.1).le
      · simpa using hleft
    have hcoord : (physicalTorusChartDifference z p).1 =
        Real.pi + 2 * Real.pi * (a z - n) := by
      change z.1 - p.1 - 2 * Real.pi * (⌊a z⌋ : ℤ) = _
      have hfloorCast : (⌊a z⌋ : ℤ) = n - 1 := hfloor
      rw [hfloorCast]
      push_cast
      dsimp [a, physicalChartFloorCoordinate1]
      have hden : 2 * Real.pi ≠ 0 := ne_of_gt (mul_pos (by norm_num) hπ)
      field_simp [hden]
      ring_nf
    rw [hcoord]
    have hdiff : (n : ℝ) - ε < a z := hz.1
    have hdiff' : -ε < a z - n := by linarith
    have hscaled : -2 * Real.pi * ε < 2 * Real.pi * (a z - n) := by
      calc
        -2 * Real.pi * ε = 2 * Real.pi * (-ε) := by ring
        _ < 2 * Real.pi * (a z - n) :=
          mul_lt_mul_of_pos_left hdiff' (by positivity : 0 < 2 * Real.pi)
    have hqgt : R < Real.pi + 2 * Real.pi * (a z - n) := by
      exact hleftThreshold.trans (by linarith)
    rw [abs_of_pos (lt_of_le_of_lt hR hqgt)]
    exact hqgt
  · have hnle : (n : ℝ) ≤ a z := le_of_not_gt hleft
    have hfloor : ⌊a z⌋ = n := by
      apply Int.floor_eq_on_Ico n
      constructor
      · exact hnle
      · have hupper : a z < (n : ℝ) + ε := hz.2
        have : ε < 1 := hεlt
        linarith
    have hcoord : (physicalTorusChartDifference z p).1 =
        -Real.pi + 2 * Real.pi * (a z - n) := by
      change z.1 - p.1 - 2 * Real.pi * (⌊a z⌋ : ℤ) = _
      rw [hfloor]
      dsimp [a, physicalChartFloorCoordinate1]
      have hden : 2 * Real.pi ≠ 0 := ne_of_gt (mul_pos (by norm_num) hπ)
      field_simp [hden]
      ring_nf
    rw [hcoord]
    have hupper : a z < (n : ℝ) + ε := hz.2
    have hdiff' : a z - n < ε := by linarith
    have hscaled : 2 * Real.pi * (a z - n) < 2 * Real.pi * ε := by
      exact mul_lt_mul_of_pos_left hdiff' (by positivity : 0 < 2 * Real.pi)
    have hqlt : -Real.pi + 2 * Real.pi * (a z - n) < -R := by
      exact (by linarith : -Real.pi + 2 * Real.pi * (a z - n) <
        -Real.pi + 2 * Real.pi * ε).trans hrightThreshold
    rw [abs_of_neg (lt_of_lt_of_le hqlt (by linarith : -R ≤ 0))]
    linarith

/-- The second chart seam has the corresponding support-radius separation. -/
theorem physicalTorusChartDifference_secondCoord_eventually_outside
    (k p : ℝ × ℝ) (R : ℝ) (hR : 0 ≤ R) (hRpi : R < Real.pi)
    (hseam : physicalChartFloorCoordinate2 p k =
      (⌊physicalChartFloorCoordinate2 p k⌋ : ℤ)) :
    ∀ᶠ z in 𝓝 k, R < |(physicalTorusChartDifference z p).2| := by
  let a := physicalChartFloorCoordinate2 p
  let n : ℤ := ⌊a k⌋
  let ε := (Real.pi - R) / (4 * Real.pi)
  have hπ : 0 < Real.pi := Real.pi_pos
  have hε : 0 < ε := by dsimp [ε]; exact div_pos (sub_pos.mpr hRpi) (by positivity)
  have hεlt : ε < 1 := by
    dsimp [ε]
    have hden : 0 < 4 * Real.pi := by positivity
    rw [div_lt_one hden]
    nlinarith [hR, hRpi, Real.pi_pos]
  have hεmul : 2 * Real.pi * ε = (Real.pi - R) / 2 := by
    dsimp [ε]
    field_simp [ne_of_gt hπ]
    ring
  have hleftThreshold : R < Real.pi - 2 * Real.pi * ε := by
    rw [hεmul]
    linarith
  have hrightThreshold : -Real.pi + 2 * Real.pi * ε < -R := by
    rw [hεmul]
    linarith
  have haCont : Continuous a := by
    change Continuous fun z : ℝ × ℝ =>
      (z.2 - p.2 + Real.pi) / (2 * Real.pi)
    fun_prop
  have hnear : a ⁻¹' Set.Ioo ((n : ℝ) - ε) ((n : ℝ) + ε) ∈ 𝓝 k := by
    have hnk : a k = n := by simpa [n, a] using hseam
    have hmem : a k ∈ Set.Ioo ((n : ℝ) - ε) ((n : ℝ) + ε) := by
      rw [hnk]
      exact ⟨by linarith [hε], by linarith [hε]⟩
    exact (isOpen_Ioo.preimage haCont).mem_nhds hmem
  filter_upwards [hnear] with z hz
  by_cases hleft : a z < (n : ℝ)
  · have hfloor : ⌊a z⌋ = n - 1 := by
      apply Int.floor_eq_on_Ico (n - 1)
      constructor
      · have hgap : (n : ℝ) - 1 < (n : ℝ) - ε := by linarith [hεlt]
        exact_mod_cast (hgap.trans hz.1).le
      · simpa using hleft
    have hcoord : (physicalTorusChartDifference z p).2 =
        Real.pi + 2 * Real.pi * (a z - n) := by
      change z.2 - p.2 - 2 * Real.pi * (⌊a z⌋ : ℤ) = _
      rw [hfloor]
      push_cast
      dsimp [a, physicalChartFloorCoordinate2]
      have hden : 2 * Real.pi ≠ 0 := ne_of_gt (mul_pos (by norm_num) hπ)
      field_simp [hden]
      ring_nf
    rw [hcoord]
    have hdiff : (n : ℝ) - ε < a z := hz.1
    have hdiff' : -ε < a z - n := by linarith
    have hscaled : -2 * Real.pi * ε < 2 * Real.pi * (a z - n) := by
      calc
        -2 * Real.pi * ε = 2 * Real.pi * (-ε) := by ring
        _ < 2 * Real.pi * (a z - n) :=
          mul_lt_mul_of_pos_left hdiff' (by positivity : 0 < 2 * Real.pi)
    have hqgt : R < Real.pi + 2 * Real.pi * (a z - n) := by
      exact hleftThreshold.trans (by linarith)
    rw [abs_of_pos (lt_of_le_of_lt hR hqgt)]
    exact hqgt
  · have hnle : (n : ℝ) ≤ a z := le_of_not_gt hleft
    have hfloor : ⌊a z⌋ = n := by
      apply Int.floor_eq_on_Ico n
      constructor
      · exact hnle
      · have hupper : a z < (n : ℝ) + ε := hz.2
        have : ε < 1 := hεlt
        linarith
    have hcoord : (physicalTorusChartDifference z p).2 =
        -Real.pi + 2 * Real.pi * (a z - n) := by
      change z.2 - p.2 - 2 * Real.pi * (⌊a z⌋ : ℤ) = _
      rw [hfloor]
      dsimp [a, physicalChartFloorCoordinate2]
      have hden : 2 * Real.pi ≠ 0 := ne_of_gt (mul_pos (by norm_num) hπ)
      field_simp [hden]
      ring_nf
    rw [hcoord]
    have hupper : a z < (n : ℝ) + ε := hz.2
    have hdiff' : a z - n < ε := by linarith
    have hscaled : 2 * Real.pi * (a z - n) < 2 * Real.pi * ε := by
      exact mul_lt_mul_of_pos_left hdiff' (by positivity : 0 < 2 * Real.pi)
    have hqlt : -Real.pi + 2 * Real.pi * (a z - n) < -R := by
      exact (by linarith : -Real.pi + 2 * Real.pi * (a z - n) <
        -Real.pi + 2 * Real.pi * ε).trans hrightThreshold
    rw [abs_of_neg (lt_of_lt_of_le hqlt (by linarith : -R ≤ 0))]
    linarith

/-- If either centered coordinate lies on its seam, the wrapped displacement remains outside a
fixed radius below `π` locally. -/
theorem physicalTorusChartDifference_eventually_norm_gt_of_seam
    (k p : ℝ × ℝ) (R : ℝ) (hR : 0 ≤ R) (hRpi : R < Real.pi)
    (hseam : physicalChartFloorCoordinate1 p k =
      (⌊physicalChartFloorCoordinate1 p k⌋ : ℤ) ∨
      physicalChartFloorCoordinate2 p k =
      (⌊physicalChartFloorCoordinate2 p k⌋ : ℤ)) :
    ∀ᶠ z in 𝓝 k, R < momentumNorm (physicalTorusChartDifference z p) := by
  rcases hseam with h₁ | h₂
  · filter_upwards [physicalTorusChartDifference_firstCoord_eventually_outside k p R hR hRpi h₁]
      with z hz
    exact hz.trans_le (abs_fst_le_momentumNorm_period _)
  · filter_upwards [physicalTorusChartDifference_secondCoord_eventually_outside k p R hR hRpi h₂]
      with z hz
    exact hz.trans_le (abs_snd_le_momentumNorm_period _)

/-- A compactly supported local correction vanishes near any centered-chart seam. -/
theorem physicalTorusChartDifference_comp_eq_zero_eventually_of_seam
    {f : ℝ × ℝ → ℂ} (R : ℝ) (hR : 0 ≤ R) (hRpi : R < Real.pi)
    (hzero : ∀ q, R < momentumNorm q → f q = 0)
    (k p : ℝ × ℝ)
    (hseam : physicalChartFloorCoordinate1 p k =
      (⌊physicalChartFloorCoordinate1 p k⌋ : ℤ) ∨
      physicalChartFloorCoordinate2 p k =
      (⌊physicalChartFloorCoordinate2 p k⌋ : ℤ)) :
    (fun z => f (physicalTorusChartDifference z p)) =ᶠ[𝓝 k]
      fun _ => (0 : ℂ) := by
  filter_upwards [physicalTorusChartDifference_eventually_norm_gt_of_seam
    k p R hR hRpi hseam] with z hz
  simp [hzero _ hz]

/-- Periodic extension by zero preserves global Gevrey-two bounds when the local correction is
supported strictly inside the centered chart. The proof uses affine translates off the seam and
the preceding zero-neighborhood lemma on the seam. This is the analytic periodic-extension step
for the local summands in `eq:physical-dispersion` (§5.4.3 [`sec:physical-matching`]). -/
theorem isGevreyTwo_comp_physicalTorusChartDifference
    {f : ℝ × ℝ → ℂ} (hf : IsGevreyTwo f)
    (R : ℝ) (hR : 0 ≤ R) (hRpi : R < Real.pi)
    (hzero : ∀ q, R < momentumNorm q → f q = 0) (p : ℝ × ℝ) :
    IsGevreyTwo (fun k => f (physicalTorusChartDifference k p)) := by
  rcases hf with ⟨hfSmooth, ⟨C, B, hC, hB, hbound⟩⟩
  let W : ℝ × ℝ → ℂ := fun k => f (physicalTorusChartDifference k p)
  change IsGevreyTwo W
  have hWAt : ∀ k, ContDiffAt ℝ ∞ W k := by
    intro k
    by_cases h₁ : physicalChartFloorCoordinate1 p k =
        (⌊physicalChartFloorCoordinate1 p k⌋ : ℤ)
    · have hzeroNear := physicalTorusChartDifference_comp_eq_zero_eventually_of_seam
        (f := f) R hR hRpi hzero k p (Or.inl h₁)
      exact contDiff_const.contDiffAt.congr_of_eventuallyEq hzeroNear
    · by_cases h₂ : physicalChartFloorCoordinate2 p k =
          (⌊physicalChartFloorCoordinate2 p k⌋ : ℤ)
      · have hzeroNear := physicalTorusChartDifference_comp_eq_zero_eventually_of_seam
          (f := f) R hR hRpi hzero k p (Or.inr h₂)
        exact contDiff_const.contDiffAt.congr_of_eventuallyEq hzeroNear
      · obtain ⟨m, n, _, hwrap⟩ := physicalTorusChartDifference_eventually_affine k p h₁ h₂
        let v := p + (2 * Real.pi * (m : ℝ), 2 * Real.pi * (n : ℝ))
        let G : ℝ × ℝ → ℂ := fun z => f (z - p -
          (2 * Real.pi * (m : ℝ), 2 * Real.pi * (n : ℝ)))
        have hG : ContDiff ℝ ∞ G := by
          exact hfSmooth.comp (by fun_prop)
        have hW_eq_G : W =ᶠ[𝓝 k] G := by
          filter_upwards [hwrap] with z hz
          exact congrArg f hz
        exact hG.contDiffAt.congr_of_eventuallyEq hW_eq_G
  have hWcont : ContDiff ℝ ∞ W := contDiff_iff_contDiffAt.2 hWAt
  refine ⟨hWcont, ⟨C, B, hC, hB, ?_⟩⟩
  intro N k
  by_cases h₁ : physicalChartFloorCoordinate1 p k =
      (⌊physicalChartFloorCoordinate1 p k⌋ : ℤ)
  · have hzeroNear := physicalTorusChartDifference_comp_eq_zero_eventually_of_seam
      (f := f) R hR hRpi hzero k p (Or.inl h₁)
    have hderivEq := (hzeroNear.iteratedFDeriv (𝕜 := ℝ) N).self_of_nhds
    rw [hderivEq]
    simp
    positivity
  · by_cases h₂ : physicalChartFloorCoordinate2 p k =
        (⌊physicalChartFloorCoordinate2 p k⌋ : ℤ)
    · have hzeroNear := physicalTorusChartDifference_comp_eq_zero_eventually_of_seam
        (f := f) R hR hRpi hzero k p (Or.inr h₂)
      have hderivEq := (hzeroNear.iteratedFDeriv (𝕜 := ℝ) N).self_of_nhds
      rw [hderivEq]
      simp
      positivity
    · obtain ⟨m, n, hpoint, hwrap⟩ :=
        physicalTorusChartDifference_eventually_affine k p h₁ h₂
      let v := p + (2 * Real.pi * (m : ℝ), 2 * Real.pi * (n : ℝ))
      let G : ℝ × ℝ → ℂ := fun z => f (z - p -
        (2 * Real.pi * (m : ℝ), 2 * Real.pi * (n : ℝ)))
      have hW_eq_G : W =ᶠ[𝓝 k] G := by
        filter_upwards [hwrap] with z hz
        exact congrArg f hz
      have hderivEq := (hW_eq_G.iteratedFDeriv (𝕜 := ℝ) N).self_of_nhds
      rw [hderivEq]
      have htranslate :
          iteratedFDeriv ℝ N G k =
            iteratedFDeriv ℝ N f (k - p -
              (2 * Real.pi * (m : ℝ), 2 * Real.pi * (n : ℝ))) := by
        have hG_eq : G = fun z => f (z - v) := by
          funext z
          dsimp [G]
          congr 1
          dsimp [v]
          simp only [sub_eq_add_neg]
          abel
        rw [hG_eq]
        have harg : k - v = k - p -
            (2 * Real.pi * (m : ℝ), 2 * Real.pi * (n : ℝ)) := by
          dsimp [v]
          simp only [sub_eq_add_neg]
          abel
        rw [← harg]
        exact iteratedFDeriv_comp_sub (𝕜 := ℝ) (f := f) N v k
      rw [htranslate]
      exact hbound N (k - p -
        (2 * Real.pi * (m : ℝ), 2 * Real.pi * (n : ℝ)))

end TiltedIsing.Impl.RG

