-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Probability.SeparatedIncrementWick

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic

/-! # Logarithmic variance of stationary bounded-gradient heights

Only the order-two part of separated Wick convergence enters the variance recursion. -/

@[expose] public section

open MeasureTheory Filter
open scoped BigOperators

namespace TiltedIsing.Impl.Probability

/-- Translation invariance of every finite joint increment law, tested against
measurable real functions. Testing on event indicators recovers equality of laws. -/
def StationaryLatticeIncrements {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (h : Ω → ℤ × ℤ → ℝ) : Prop :=
  ∀ (q : ℕ) (k : ℤ × ℤ) (x y : Fin q → ℤ × ℤ) (F : (Fin q → ℝ) → ℝ), Measurable F →
    (∫ ω, F (fun i => h ω (x i + k) - h ω (y i + k)) ∂μ) =
      ∫ ω, F (fun i => h ω (x i) - h ω (y i)) ∂μ

/-- Stationary lattice increments and a uniform gradient bound. The gradient bound
is written in its path form, obtained from the nearest-neighbor bound by summing
along a coordinate path. -/
structure StationaryBoundedGradient {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (h : Ω → ℤ × ℤ → ℝ) : Prop where
  integrable : ∀ x, Integrable (fun ω => h ω x) μ
  bounded : ∃ B : ℝ, 0 ≤ B ∧ ∀ᵐ ω ∂μ, ∀ x y,
    |h ω x - h ω y| ≤ B * (|(x.1 : ℝ) - y.1| + |(x.2 : ℝ) - y.2|)
  stationary : StationaryLatticeIncrements μ h

/-- The variance of the centered increment from the origin to a lattice point. -/
noncomputable def incrementVariance {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (h : Ω → ℤ × ℤ → ℝ) (z : ℤ × ℤ) : ℝ :=
  ∫ ω, (centeredLatticeHeight μ h ω z - centeredLatticeHeight μ h ω 0) ^ 2 ∂μ

section Probability

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
variable {h : Ω → ℤ × ℤ → ℝ}

private noncomputable def coordLength (x y : ℤ × ℤ) : ℝ :=
  |(x.1 : ℝ) - y.1| + |(x.2 : ℝ) - y.2|

local notation "D" => centeredLatticeHeight μ h

private theorem centeredIncrement_bound (hs : StationaryBoundedGradient μ h) {B : ℝ} (hB : ∀ᵐ ω ∂μ, ∀ x y,
    |h ω x - h ω y| ≤ B * coordLength x y) (x y : ℤ × ℤ) :
    ∀ᵐ ω ∂μ, |D ω x - D ω y| ≤ 2 * B * coordLength x y := by
  have hm : |(∫ ω, h ω x ∂μ) - ∫ ω, h ω y ∂μ| ≤ B * coordLength x y := by
    have hb : ∀ᵐ ω ∂μ, ‖h ω x - h ω y‖ ≤ B * coordLength x y := by
      filter_upwards [hB] with ω hω
      simpa only [Real.norm_eq_abs] using hω x y
    have hi := norm_integral_le_of_norm_le_const hb
    rw [Real.norm_eq_abs, integral_sub (hs.integrable x) (hs.integrable y)] at hi
    simpa using hi
  filter_upwards [hB] with ω hω
  unfold centeredLatticeHeight
  have he : h ω x - (∫ η, h η x ∂μ) - (h ω y - ∫ η, h η y ∂μ) =
      (h ω x - h ω y) - ((∫ η, h η x ∂μ) - ∫ η, h η y ∂μ) := by ring
  rw [he]
  linarith [(abs_sub _ _).trans (add_le_add (hω x y) hm)]

omit [IsProbabilityMeasure μ] in
private theorem centered_measurable (hs : StationaryBoundedGradient μ h) (x : ℤ × ℤ) :
    AEStronglyMeasurable (fun ω => D ω x) μ :=
  (hs.integrable x).aestronglyMeasurable.sub aestronglyMeasurable_const

private theorem centeredIncrement_sq_bound (hs : StationaryBoundedGradient μ h)
    (x y : ℤ × ℤ) :
    ∃ B : ℝ, 0 ≤ B ∧
      Integrable (fun ω => (D ω x - D ω y) ^ 2) μ ∧
      (∫ ω, (D ω x - D ω y) ^ 2 ∂μ) ≤ B := by
  obtain ⟨B, hB0, hB⟩ := hs.bounded
  let c := 2 * B * coordLength x y
  have hc : 0 ≤ c := by
    unfold c coordLength
    positivity
  have hb : ∀ᵐ ω ∂μ, ‖(D ω x - D ω y) ^ 2‖ ≤ c ^ 2 := by
    filter_upwards [centeredIncrement_bound hs hB x y] with ω hω
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg (D ω x - D ω y)), ← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) hω _
  have hi : Integrable (fun ω => (D ω x - D ω y) ^ 2) μ :=
    (integrable_const (c ^ 2)).mono'
      (((centered_measurable hs x).sub (centered_measurable hs y)).pow _) hb
  refine ⟨c ^ 2, sq_nonneg _, hi, ?_⟩
  exact le_trans (le_abs_self _) (by simpa [← Real.norm_eq_abs] using
    norm_integral_le_of_norm_le_const hb)

private theorem sq_integrable (hs : StationaryBoundedGradient μ h) (x y : ℤ × ℤ) :
    Integrable (fun ω => (D ω x - D ω y) ^ 2) μ :=
  (centeredIncrement_sq_bound hs x y).choose_spec.2.1

omit [IsProbabilityMeasure μ] in
private theorem integral_shift {T : Ω → Ω} (hT : MeasurePreserving T μ μ)
    {g : Ω → ℝ} (hg : AEStronglyMeasurable g μ) :
    (∫ ω, g ω ∂μ) = ∫ ω, g (T ω) ∂μ := by
  rw [← hT.map_eq] at hg
  simpa only [hT.map_eq] using integral_map hT.measurable.aemeasurable hg

omit [IsProbabilityMeasure μ] in
/-- A measure-preserving realization of the shifts gives stationarity in law. -/
theorem stationaryLatticeIncrements_of_measurePreserving_shifts
    (hm : ∀ z, AEStronglyMeasurable (fun ω => h ω z) μ)
    (hs : ∀ k : ℤ × ℤ, ∃ T : Ω → Ω, MeasurePreserving T μ μ ∧
      ∀ᵐ ω ∂μ, ∀ x y, h (T ω) x - h (T ω) y = h ω (x + k) - h ω (y + k)) :
    StationaryLatticeIncrements μ h := by
  intro q k x y F hF
  obtain ⟨T, hT, hshift⟩ := hs k
  have hmeas : AEMeasurable (fun ω i => h ω (x i) - h ω (y i)) μ :=
    aemeasurable_pi_iff.mpr fun i => ((hm (x i)).sub (hm (y i))).aemeasurable
  refine (integral_congr_ae ?_).trans (integral_shift hT
    (hF.comp_aemeasurable hmeas).aestronglyMeasurable).symm
  filter_upwards [hshift] with ω hω
  congr 1
  exact funext fun i => (hω (x i) (y i)).symm

omit [IsProbabilityMeasure μ] in
/-- Subtracting the sitewise means preserves stationarity of the joint increment law. -/
theorem StationaryBoundedGradient.centeredIncrement_integral_translate
    (hs : StationaryBoundedGradient μ h) (q : ℕ) (k : ℤ × ℤ)
    (x y : Fin q → ℤ × ℤ) (F : (Fin q → ℝ) → ℝ) (hF : Measurable F) :
    (∫ ω, F (fun i => D ω (x i + k) - D ω (y i + k)) ∂μ) =
      ∫ ω, F (fun i => D ω (x i) - D ω (y i)) ∂μ := by
  let m (i : Fin q) := (∫ ω, h ω (x i) ∂μ) - ∫ ω, h ω (y i) ∂μ
  have hmean (i : Fin q) : (∫ ω, h ω (x i + k) ∂μ) - ∫ ω, h ω (y i + k) ∂μ = m i := by
    have he := hs.stationary q k x y (fun v => v i) (measurable_pi_apply i)
    dsimp only at he
    rw [integral_sub (hs.integrable _) (hs.integrable _),
      integral_sub (hs.integrable _) (hs.integrable _)] at he
    exact he
  let G (v : Fin q → ℝ) := F (fun i => v i - m i)
  have hG : Measurable G :=
    hF.comp (measurable_pi_iff.mpr fun i => (measurable_pi_apply i).sub measurable_const)
  have h₁ (ω : Ω) (i : Fin q) : D ω (x i + k) - D ω (y i + k) =
      h ω (x i + k) - h ω (y i + k) - m i := by
    unfold centeredLatticeHeight
    linarith [hmean i]
  have h₂ (ω : Ω) (i : Fin q) : D ω (x i) - D ω (y i) =
      h ω (x i) - h ω (y i) - m i := by
    unfold centeredLatticeHeight m
    ring
  simpa only [G, h₁, h₂] using hs.stationary q k x y G hG

omit [IsProbabilityMeasure μ] in
private theorem centeredIncrement_sq_stationary (hs : StationaryBoundedGradient μ h)
    (x y : ℤ × ℤ) :
    (∫ ω, (D ω x - D ω y) ^ 2 ∂μ) = incrementVariance μ h (x - y) := by
  simpa only [incrementVariance, sub_add_cancel, zero_add] using
    hs.centeredIncrement_integral_translate 1 y (fun _ => x - y) (fun _ => 0)
      (fun v => (v 0) ^ 2) ((measurable_pi_apply 0).pow_const 2)

omit [IsProbabilityMeasure μ] in
private theorem incrementVariance_neg (hs : StationaryBoundedGradient μ h)
    (x : ℤ × ℤ) : incrementVariance μ h (-x) = incrementVariance μ h x := by
  rw [← zero_sub x, ← centeredIncrement_sq_stationary hs 0 x, incrementVariance]
  exact integral_congr_ae (Eventually.of_forall fun ω => by ring)

private theorem fourPointVariance (hs : StationaryBoundedGradient μ h) (a z : ℤ × ℤ) :
    incrementVariance μ h z - incrementVariance μ h (z - (a + a)) =
      2 * ∫ ω, (D ω (a + a) - D ω 0) * (D ω z - D ω a) ∂μ := by
  let F (x y : ℤ × ℤ) (ω : Ω) := (D ω x - D ω y) ^ 2
  have hF (x y : ℤ × ℤ) : Integrable (F x y) μ := sq_integrable hs x y
  have h :
      (∫ ω, F (a + a) a ω + F 0 z ω - F (a + a) z ω - F 0 a ω ∂μ) =
        ∫ ω, 2 * ((D ω (a + a) - D ω 0) * (D ω z - D ω a)) ∂μ := by
    apply integral_congr_ae
    exact Eventually.of_forall fun ω => by
      dsimp only [F]
      ring
  have h₁ := integral_sub (((hF (a + a) a).add (hF 0 z)).sub (hF (a + a) z)) (hF 0 a)
  have h₂ := integral_sub ((hF (a + a) a).add (hF 0 z)) (hF (a + a) z)
  have h₃ := integral_add (hF (a + a) a) (hF 0 z)
  simp only [Pi.add_apply, Pi.sub_apply] at h₁ h₂ h₃
  rw [h₁, h₂, h₃, integral_const_mul] at h
  have harg : a + a - z = -(z - (a + a)) := by abel
  simp only [F, centeredIncrement_sq_stationary hs, add_sub_cancel_right, zero_sub,
    harg, incrementVariance_neg hs] at h
  linarith

private def latticeRadius (z : ℤ × ℤ) : ℕ := max z.1.natAbs z.2.natAbs

private def latticeCoord (z : ℤ × ℤ) (d : Fin 2) : ℤ := ![z.1, z.2] d

private theorem cast_natAbs (x : ℤ) : (x.natAbs : ℝ) = |(x : ℝ)| := by
  rw [← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs]

private theorem coord_le_radius (z : ℤ × ℤ) (d : Fin 2) :
    |(latticeCoord z d : ℝ)| ≤ latticeRadius z := by
  rw [← cast_natAbs]
  apply Nat.cast_le.mpr
  fin_cases d
  · exact le_max_left _ _
  · exact le_max_right _ _

private theorem exists_coord_eq_radius (z : ℤ × ℤ) :
    ∃ d : Fin 2, |(latticeCoord z d : ℝ)| = latticeRadius z := by
  simp only [latticeRadius, Nat.cast_max, ← cast_natAbs]
  rcases le_total z.1.natAbs z.2.natAbs with h | h
  · exact ⟨1, by rw [max_eq_right (Nat.cast_le.mpr h)]; rfl⟩
  · exact ⟨0, by rw [max_eq_left (Nat.cast_le.mpr h)]; rfl⟩

private def latticeThird (z : ℤ × ℤ) : ℤ × ℤ := (z.1 / 3, z.2 / 3)

private theorem third_error (x : ℤ) : |((x / 3 : ℤ) : ℝ) - (x : ℝ) / 3| ≤ 1 := by
  have hl : 3 * (x / 3) ≤ x := by omega
  have hu : x ≤ 3 * (x / 3) + 2 := by omega
  have hl' : 3 * ((x / 3 : ℤ) : ℝ) ≤ (x : ℝ) := by exact_mod_cast hl
  have hu' : (x : ℝ) ≤ 3 * ((x / 3 : ℤ) : ℝ) + 2 := by exact_mod_cast hu
  exact abs_le.mpr ⟨by linarith, by linarith⟩

private def splitSites (z : ℤ × ℤ) : Fin 4 → ℤ × ℤ :=
  ![0, latticeThird z, latticeThird z + latticeThird z, z]

private theorem splitSites_error (z : ℤ × ℤ) (i : Fin 4) (d : Fin 2) :
    |(latticeCoord (splitSites z i) d : ℝ) - (i.val : ℝ) * latticeCoord z d / 3| ≤ 2 := by
  have ht (x : ℤ) : |((x / 3 : ℤ) : ℝ) - (x : ℝ) / 3| ≤ 1 := third_error x
  have htwo (x : ℤ) : |((x / 3 : ℤ) : ℝ) + ((x / 3 : ℤ) : ℝ) -
      2 * (x : ℝ) / 3| ≤ 2 := by
    rw [show ((x / 3 : ℤ) : ℝ) + ((x / 3 : ℤ) : ℝ) - 2 * (x : ℝ) / 3 =
      2 * (((x / 3 : ℤ) : ℝ) - (x : ℝ) / 3) by ring, abs_mul, abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]
    linarith [ht x]
  fin_cases i <;> fin_cases d <;>
    simp [splitSites, latticeCoord, latticeThird, Int.cast_add] <;>
    first | linarith [ht z.1] | linarith [ht z.2] | exact htwo _

private noncomputable def scaledSite (n : ℕ) (z : ℤ × ℤ) : IncrementPlane :=
  WithLp.toLp 2 fun d => (latticeCoord z d : ℝ) / n

private theorem cell_scaledSite {n : ℕ} (hn : 0 < n) (z : ℤ × ℤ) :
    incrementCell n (scaledSite n z) = z := by
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  have hc (d : Fin 2) : (n : ℝ) * scaledSite n z d = (latticeCoord z d : ℝ) := by
    change (n : ℝ) * ((latticeCoord z d : ℝ) / n) = _
    field_simp
  simp only [incrementCell, hc, Int.floor_intCast]
  rfl

private theorem splitSites_in_box (z : ℤ × ℤ) (hz : 24 ≤ latticeRadius z)
    (i : Fin 4) (d : Fin 2) :
    scaledSite (latticeRadius z + 1) (splitSites z i) d ∈ Set.Icc (-2 : ℝ) 2 := by
  let r : ℝ := latticeRadius z
  have hr : 24 ≤ r := by dsimp [r]; exact_mod_cast hz
  have hi : (i.val : ℝ) ≤ 3 := by
    exact_mod_cast (show i.val ≤ 3 by omega)
  have hmul : |(i.val : ℝ) * latticeCoord z d / 3| ≤ r := by
    rw [abs_div, abs_mul, abs_of_nonneg (Nat.cast_nonneg _), abs_of_nonneg (by norm_num : (0:ℝ) ≤ 3)]
    exact (div_le_iff₀ (by norm_num)).mpr
      ((mul_le_mul hi (coord_le_radius z d) (abs_nonneg _) (by norm_num)).trans_eq (mul_comm _ _))
  have hw : |(latticeCoord (splitSites z i) d : ℝ)| ≤ r + 2 := by
    have h := abs_sub ((latticeCoord (splitSites z i) d : ℝ) -
      (i.val : ℝ) * latticeCoord z d / 3) (-((i.val : ℝ) * latticeCoord z d / 3))
    rw [sub_neg_eq_add, sub_add_cancel, abs_neg] at h
    linarith [splitSites_error z i d]
  change (latticeCoord (splitSites z i) d : ℝ) / (↑(latticeRadius z + 1) : ℝ) ∈ Set.Icc _ _
  have hn : 0 < r + 1 := by linarith
  rw [Set.mem_Icc, ← abs_le, abs_div, Nat.cast_add, Nat.cast_one, abs_of_nonneg hn.le]
  exact (div_le_iff₀ (by positivity)).mpr (by linarith)

private theorem splitSites_separated (z : ℤ × ℤ) (hz : 24 ≤ latticeRadius z)
    (i j : Fin 4) (hij : i ≠ j) :
    (1 / 8 : ℝ) ≤ dist (scaledSite (latticeRadius z + 1) (splitSites z i))
      (scaledSite (latticeRadius z + 1) (splitSites z j)) := by
  let r : ℝ := latticeRadius z
  have hr : 24 ≤ r := by dsimp [r]; exact_mod_cast hz
  obtain ⟨d, hd⟩ := exists_coord_eq_radius z
  let t : ℝ := latticeCoord z d
  let u : ℝ := latticeCoord (splitSites z i) d
  let v : ℝ := latticeCoord (splitSites z j) d
  have hgap : 1 ≤ |(i.val : ℝ) - j.val| := by
    exact_mod_cast (show (1 : ℤ) ≤ |(i.val : ℤ) - j.val| by
      have hn : i.val ≠ j.val := fun e => hij (Fin.ext e)
      rcases le_total i.val j.val with hl | hl
      · rw [abs_of_nonpos (by omega)]; omega
      · rw [abs_of_nonneg (by omega)]; omega)
  have hbig : r / 3 ≤ |((i.val : ℝ) - j.val) * t / 3| := by
    rw [abs_div, abs_mul, abs_of_nonneg (by norm_num : (0:ℝ) ≤ 3),
      show |t| = r from hd]
    exact div_le_div_of_nonneg_right (by linarith [mul_le_mul_of_nonneg_right hgap (show 0 ≤ r by positivity)]) (by norm_num)
  have herror : |((i.val : ℝ) - j.val) * t / 3| ≤ |u - v| + 4 := by
    have he := abs_sub (u - v) ((u - (i.val : ℝ) * t / 3) - (v - (j.val : ℝ) * t / 3))
    rw [show (u - v) - ((u - (i.val : ℝ) * t / 3) - (v - (j.val : ℝ) * t / 3)) =
      ((i.val : ℝ) - j.val) * t / 3 by ring] at he
    linarith [splitSites_error z i d, splitSites_error z j d,
      abs_sub (u - (i.val : ℝ) * t / 3) (v - (j.val : ℝ) * t / 3)]
  let U := scaledSite (latticeRadius z + 1) (splitSites z i)
  let V := scaledSite (latticeRadius z + 1) (splitSites z j)
  have hnorm : |U d - V d| ≤ ‖U - V‖ := by
    simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (U - V) d
  rw [dist_eq_norm]
  apply le_trans _ hnorm
  change (1 / 8 : ℝ) ≤ |u / (↑(latticeRadius z + 1) : ℝ) - v / (↑(latticeRadius z + 1) : ℝ)|
  have hn : 0 < r + 1 := by linarith
  rw [← sub_div, abs_div, Nat.cast_add, Nat.cast_one, abs_of_nonneg hn.le]
  exact (le_div_iff₀ (by positivity)).mpr (by linarith)

private theorem splitRemainder_radius (z : ℤ × ℤ) (hz : 24 ≤ latticeRadius z) :
    2 * latticeRadius (z - (latticeThird z + latticeThird z)) ≤ latticeRadius z := by
  apply (Nat.cast_le (α := ℝ)).mp
  rw [Nat.cast_mul, Nat.cast_ofNat]
  obtain ⟨d, hd⟩ := exists_coord_eq_radius (z - (latticeThird z + latticeThird z))
  rw [← hd]
  have hcoord (x : ℤ) (hx : |(x : ℝ)| ≤ latticeRadius z) :
      2 * |(x : ℝ) - (((x / 3 : ℤ) : ℝ) + ((x / 3 : ℤ) : ℝ))| ≤ latticeRadius z := by
    have he := third_error x
    have hr : (24 : ℝ) ≤ latticeRadius z := by exact_mod_cast hz
    have ht := abs_sub ((x : ℝ) / 3) (2 * (((x / 3 : ℤ) : ℝ) - (x : ℝ) / 3))
    rw [show (x : ℝ) / 3 - 2 * (((x / 3 : ℤ) : ℝ) - (x : ℝ) / 3) =
      (x : ℝ) - (((x / 3 : ℤ) : ℝ) + ((x / 3 : ℤ) : ℝ)) by ring,
      abs_mul, abs_div, abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2),
      abs_of_nonneg (by norm_num : (0:ℝ) ≤ 3)] at ht
    linarith
  fin_cases d
  · change 2 * |((z.1 - (z.1 / 3 + z.1 / 3) : ℤ) : ℝ)| ≤ _
    push_cast
    exact hcoord z.1 (coord_le_radius z 0)
  · change 2 * |((z.2 - (z.2 / 3 + z.2 / 3) : ℤ) : ℝ)| ≤ _
    push_cast
    exact hcoord z.2 (coord_le_radius z 1)

/-- The logarithmic kernel has a uniform bound on every separated compact annulus. -/
theorem incrementKernel_abs_le_on_annulus (σ : ℝ)
    (L : IncrementPlane ≃ₗ[ℝ] IncrementPlane) {δ : ℝ} (hδ : 0 < δ) (R : ℝ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ v : IncrementPlane, δ ≤ ‖v‖ → ‖v‖ ≤ R →
      |incrementKernel σ L v| ≤ B := by
  let S : Set IncrementPlane := Metric.closedBall 0 R ∩ {v | δ ≤ ‖v‖}
  have hcompact : IsCompact S :=
    (isCompact_closedBall 0 R).inter_right (isClosed_le continuous_const continuous_norm)
  have hcontL : Continuous (fun v : IncrementPlane => ‖L v‖) :=
    L.toContinuousLinearEquiv.continuous.norm
  have hcont : ContinuousOn (fun v => |incrementKernel σ L v|) S := by
    apply ContinuousOn.abs
    unfold incrementKernel
    apply continuousOn_const.mul
    apply Real.continuousOn_log.comp hcontL.continuousOn
    intro v hv
    have hv0 : v ≠ 0 := by
      intro he
      have h := hv.2
      change δ ≤ ‖v‖ at h
      rw [he, norm_zero] at h
      exact hδ.not_ge h
    simpa using (norm_ne_zero_iff.mpr (fun he => hv0 (L.injective (by simpa using he))) :
      ‖L v‖ ≠ 0)
  obtain ⟨b, hb⟩ := hcompact.bddAbove_image hcont
  refine ⟨max 0 b, le_max_left _ _, fun v hlo hhi => le_trans ?_ (le_max_right _ _)⟩
  exact hb ⟨v, ⟨by simpa [Metric.mem_closedBall, dist_zero_right] using hhi, hlo⟩, rfl⟩

theorem incrementSub_norm_le_of_box {u v : IncrementPlane}
    (hu : ∀ d, u d ∈ Set.Icc (-2 : ℝ) 2) (hv : ∀ d, v d ∈ Set.Icc (-2 : ℝ) 2) :
    ‖u - v‖ ≤ 8 := by
  have h (d : Fin 2) : |u d - v d| ≤ 4 :=
    abs_le.mpr ⟨by linarith [(hu d).1, (hv d).2], by linarith [(hu d).2, (hv d).1]⟩
  have hs (d : Fin 2) : (u d - v d) ^ 2 ≤ 4 ^ 2 := by
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (h d) _
  have hsq : ‖u - v‖ ^ 2 ≤ 8 ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
    change (u 0 - v 0) ^ 2 + (u 1 - v 1) ^ 2 ≤ _
    linarith [hs 0, hs 1]
  exact le_of_pow_le_pow_left₀ two_ne_zero (by norm_num) hsq

private def splitEndpointIndex (i : Fin 2 × Bool) : Fin 4 :=
  if i.2 then ![0, 1] i.1 else ![2, 3] i.1

private theorem splitEndpointIndex_injective : Function.Injective splitEndpointIndex := by
  rintro ⟨i, b⟩ ⟨j, c⟩ h
  fin_cases i <;> fin_cases j <;> cases b <;> cases c <;>
    simp_all [splitEndpointIndex]

private theorem logarithmicRecursion_of_separatedWickOrder_two
    (hs : StationaryBoundedGradient μ h) {σ : ℝ}
    {L : IncrementPlane ≃ₗ[ℝ] IncrementPlane} (hK : SeparatedWickOrder μ h σ L 2) :
    ∃ (N : ℕ) (A : ℝ), 24 ≤ N ∧ 0 ≤ A ∧
      ∀ z : ℤ × ℤ, N ≤ latticeRadius z →
        incrementVariance μ h z ≤ A + incrementVariance μ h (z - (latticeThird z + latticeThird z)) := by
  obtain ⟨B, hB, hkernel⟩ := incrementKernel_abs_le_on_annulus σ L
    (show (0 : ℝ) < 1 / 8 by norm_num) 8
  obtain ⟨N, hN⟩ := eventually_atTop.mp
    (hK (fun _ => -2) (fun _ => 2) (1 / 8) (by norm_num) 1 (by norm_num))
  refine ⟨max 24 N, 2 * (1 + 4 * B), le_max_left _ _, by positivity, fun z hz => ?_⟩
  have hz24 : 24 ≤ latticeRadius z := (le_max_left _ _).trans hz
  let n := latticeRadius z + 1
  let P (i : Fin 4) := scaledSite n (splitSites z i)
  let x (i : Fin 2) := P (splitEndpointIndex (i, false))
  let y (i : Fin 2) := P (splitEndpointIndex (i, true))
  have hxy (i : Fin 2 × Bool) : incrementEndpoints x y i = P (splitEndpointIndex i) := by
    rcases i with ⟨i, b⟩
    cases b <;> rfl
  have hb (i : Fin 4) (d : Fin 2) : P i d ∈ Set.Icc (-2 : ℝ) 2 := splitSites_in_box z hz24 i d
  have hsep (i j : Fin 4) (hij : i ≠ j) : (1 / 8 : ℝ) ≤ dist (P i) (P j) :=
    splitSites_separated z hz24 i j hij
  have hw := hN n (by dsimp [n]; omega) x y (fun i d => hxy i ▸ hb _ d)
    (fun i j hij => by rw [hxy, hxy]; exact hsep _ _ (fun he => hij (splitEndpointIndex_injective he)))
  rw [incrementWick_two] at hw
  have hpoint (i : Fin 4) : incrementCell n (P i) = splitSites z i := cell_scaledSite (by dsimp [n]; omega) _
  have hmoment :
      (∫ ω, ∏ i, (D ω (incrementCell n (x i)) - D ω (incrementCell n (y i))) ∂μ) =
        ∫ ω, (D ω (latticeThird z + latticeThird z) - D ω 0) *
          (D ω z - D ω (latticeThird z)) ∂μ := by
    apply congrArg (fun f : Ω → ℝ => ∫ ω, f ω ∂μ)
    funext ω
    simp [Fin.prod_univ_two, x, y, hpoint, splitEndpointIndex, splitSites]
  rw [hmoment] at hw
  have hk (i j : Fin 4) (hij : i ≠ j) : |incrementKernel σ L (P i - P j)| ≤ B :=
    hkernel _ (by simpa only [dist_eq_norm] using hsep i j hij)
      (incrementSub_norm_le_of_box (hb i) (hb j))
  have hc : incrementCross σ L (x 0) (y 0) (x 1) (y 1) ≤ 4 * B := by
    change incrementKernel σ L (P 2 - P 3) - incrementKernel σ L (P 2 - P 1) -
      incrementKernel σ L (P 0 - P 3) + incrementKernel σ L (P 0 - P 1) ≤ _
    linarith [(abs_le.mp (hk 2 3 (by decide))).2, (abs_le.mp (hk 2 1 (by decide))).1,
      (abs_le.mp (hk 0 3 (by decide))).1, (abs_le.mp (hk 0 1 (by decide))).2]
  have hv := fourPointVariance hs (latticeThird z) z
  linarith [abs_lt.mp hw]

/-- Order-two separated Wick convergence and stationary bounded gradients imply a
logarithmic variance bound at every lattice site, in the max norm of the coordinates. -/
theorem incrementVariance_log_le_of_separatedWickOrder_two
    (hs : StationaryBoundedGradient μ h) {σ : ℝ}
    {L : IncrementPlane ≃ₗ[ℝ] IncrementPlane} (hK : SeparatedWickOrder μ h σ L 2) :
    ∃ C : ℝ, 0 < C ∧ ∀ z : ℤ × ℤ,
      incrementVariance μ h z ≤ C * Real.log (2 + max |(z.1 : ℝ)| |(z.2 : ℝ)|) := by
  obtain ⟨N, A, hN, hA, hrec⟩ := logarithmicRecursion_of_separatedWickOrder_two hs hK
  obtain ⟨B, hB, hb⟩ := hs.bounded
  let E : ℝ := (4 * B * N) ^ 2
  let c : ℝ := Real.log (4 / 3)
  have hc : 0 < c := Real.log_pos (by norm_num)
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  let C := (1 + A) / c + (1 + E) / Real.log 2
  have hE : 0 ≤ E := sq_nonneg _
  have hC : 0 < C := by
    unfold C
    positivity
  have hCc : A ≤ C * c := by
    have hprod : ((1 + A) / c) * c = 1 + A := div_mul_cancel₀ _ hc.ne'
    unfold C
    rw [add_mul, hprod]
    have h : 0 ≤ (1 + E) / Real.log 2 * c := by positivity
    linarith
  have hCE : E ≤ C * Real.log 2 := by
    have hprod : ((1 + E) / Real.log 2) * Real.log 2 = 1 + E :=
      div_mul_cancel₀ _ hlog2.ne'
    unfold C
    rw [add_mul, hprod]
    have h : 0 ≤ (1 + A) / c * Real.log 2 := by positivity
    linarith
  have hbound (r : ℕ) : ∀ z, latticeRadius z = r →
      incrementVariance μ h z ≤ C * Real.log (2 + (r : ℝ)) := by
    induction r using Nat.strong_induction_on with
    | h r ih =>
      intro z hz
      have hr : 0 ≤ (r : ℝ) := Nat.cast_nonneg _
      by_cases hlarge : N ≤ r
      · let w := z - (latticeThird z + latticeThird z)
        have hwr : 2 * latticeRadius w ≤ r := hz ▸ splitRemainder_radius z (hz ▸ hN.trans hlarge)
        have hlt : latticeRadius w < r := by omega
        have hreal : 2 * (latticeRadius w : ℝ) ≤ r := by exact_mod_cast hwr
        have hr4 : (4 : ℝ) ≤ r := by exact_mod_cast (show 4 ≤ r by omega)
        have hlog : Real.log (2 + (latticeRadius w : ℝ)) + c ≤ Real.log (2 + (r : ℝ)) := by
          unfold c
          rw [← Real.log_mul (by positivity) (by norm_num)]
          exact Real.log_le_log (by positivity) (by linarith)
        have hi := ih _ hlt w rfl
        have hrec' := hrec z (hz ▸ hlarge)
        have hStep := mul_le_mul_of_nonneg_left hlog hC.le
        change incrementVariance μ h z ≤ A + incrementVariance μ h w at hrec'
        linarith
      · have hNr : (r : ℝ) ≤ N := by exact_mod_cast (show r ≤ N by omega)
        have hlen : coordLength z 0 ≤ 2 * (N : ℝ) := by
          have h₀ := (coord_le_radius z 0).trans (hz ▸ hNr)
          have h₁ := (coord_le_radius z 1).trans (hz ▸ hNr)
          simp only [coordLength, Prod.fst_zero, Prod.snd_zero, Int.cast_zero, sub_zero]
          change |(z.1 : ℝ)| ≤ N at h₀
          change |(z.2 : ℝ)| ≤ N at h₁
          linarith
        have ha : ∀ᵐ ω ∂μ, ‖(D ω z - D ω 0) ^ 2‖ ≤ E := by
          filter_upwards [centeredIncrement_bound hs hb z 0] with ω hω
          rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg (D ω z - D ω 0)), ← sq_abs]
          apply pow_le_pow_left₀ (abs_nonneg _)
          have hx := mul_le_mul_of_nonneg_left hlen (by positivity : 0 ≤ 2 * B)
          linarith
        have hv : incrementVariance μ h z ≤ E :=
          (le_abs_self _).trans (by simpa [incrementVariance, ← Real.norm_eq_abs] using
            norm_integral_le_of_norm_le_const ha)
        exact hv.trans (hCE.trans (mul_le_mul_of_nonneg_left
          (Real.log_le_log (by norm_num) (by linarith)) hC.le))
  refine ⟨C, hC, fun z => ?_⟩
  simpa only [latticeRadius, Nat.cast_max, cast_natAbs] using hbound (latticeRadius z) z rfl

end Probability

end TiltedIsing.Impl.Probability

end
