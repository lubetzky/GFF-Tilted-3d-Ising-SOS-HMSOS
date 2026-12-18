-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PrintedSecondProjectionWickMass
import all TiltedIsing.Impl.Reference.GMT17PrintedSecondProjectionWickMass
import all TiltedIsing.Impl.Reference.GMT17NativePlaneTopBareMoment
import all TiltedIsing.Impl.Reference.GMT17NativePlaneTopBareMass
import Mathlib.Tactic

/-! # Bare carry before the inherited remainder is collected -/

@[expose] public section

namespace TiltedIsing.Impl.Reference.GMT17Printed

open Classical GMT17Native
open scoped ENNReal

/-- The top all-slow word has no quadratic endpoint, one plaquette
endpoint, and two orientations of the contour in each higher degree. -/
def secondBareEndpointCount : ℕ → ℕ
  | 0 => 0
  | 1 => 1
  | _ + 2 => 2

/-- The original top endpoint in the second preparation's bare carry. -/
def secondBareEndpoint : (d : ℕ) → Fin (secondBareEndpointCount d) →
    {e : BareEndpoint // e.degree = d}
  | 0, i => Fin.elim0 i
  | 1, _ => ⟨.plaquette, rfl⟩
  | d + 2, i => ⟨.contour (i.val == 1) d, rfl⟩

/-- The color expansion of one bare contour word about its original anchor. -/
def secondBareCarryWord : (d : ℕ) → Fin (secondBareEndpointCount d) →
    (Fin (2 * (d + 1)) → Fin 4) → (Fin (2 * (d + 1)) → Leg)
  | 0, e, _ => Fin.elim0 e
  | 1, _, c => fun i => (plaquetteOffset i, c i)
  | d + 2, e, c => fun i => (contourOffset (e.val == 1) (d + 3) i, c i)

/-- Phase-restored coefficient of the bare carry at its original anchor. -/
noncomputable def secondBareCarryCoefficient (a : ℝ) (d : ℕ)
    (e : Fin (secondBareEndpointCount d)) (c : Fin (2 * (d + 1)) → Fin 4) : ℂ :=
  (secondBareEndpoint d e).val.activity a *
    ∏ i, fermiPrefactor (c i) * fermiPhase (c i) (secondBareCarryWord d e c i).1

private theorem secondBareEndpointCount_le (d : ℕ) : secondBareEndpointCount d ≤ 2 := by
  rcases d with _ | _ | d <;> simp [secondBareEndpointCount]

private theorem secondBareCarryWord_moment_le (d : ℕ) (e : Fin (secondBareEndpointCount d))
    (c : Fin (2 * (d + 1)) → Fin 4) :
    planeTopSupportMoment (Finset.univ.image (secondBareCarryWord d e c)) ≤ (d : ℝ) + 2 := by
  let w := secondBareCarryWord d e c
  refine (planeTopSupportMoment_image_le w).trans ?_
  apply Finset.sup'_le
  rintro ⟨i, j⟩ _
  have hmem : (w i).1 - (w j).1 ∈ planeBareDisplacements d := by
    rcases d with _ | _ | d
    · exact Fin.elim0 e
    · apply Finset.mem_image.mpr
      exact ⟨(i, j), Finset.mem_univ _, rfl⟩
    · apply Finset.mem_image.mpr
      exact ⟨(e.val == 1, i, j), Finset.mem_univ _, rfl⟩
  linarith only [planeBareDisplacements_norm_le hmem]

private theorem secondBareCarryCoefficient_norm_le (a : ℝ) (d : ℕ)
    (e : Fin (secondBareEndpointCount d)) (c : Fin (2 * (d + 1)) → Fin 4) :
    ‖secondBareCarryCoefficient a d e c‖ ≤ 2 * (|bareCoordinate a| / 32) ^ d := by
  have hp (i : Fin 4) : ‖fermiPrefactor i‖ = 1 := by
    fin_cases i <;> simp [fermiPrefactor]
  rw [secondBareCarryCoefficient, norm_mul, norm_prod]
  simp only [norm_mul, hp, norm_fermiPhase_eq_one, Finset.prod_const_one, mul_one]
  have hv : |bareCoordinate a| / 32 = |Real.exp a - 1| := by
    rw [bareCoordinate, abs_mul]
    norm_num
  rw [hv]
  rcases d with _ | _ | d
  · exact Fin.elim0 e
  · simp only [secondBareEndpoint, BareEndpoint.activity, zero_add, pow_one]
    norm_num [norm_mul, norm_sub_rev, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    exact le_of_eq (abs_sub_comm _ _)

  · change ‖(-1 : ℂ) ^ (d + 3) * ((Real.exp a - 1 : ℝ) : ℂ) ^ (d + 2) *
      bondPrefactor (e.val == 1) ^ (d + 3)‖ ≤ _
    simp only [norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, Complex.norm_real,
      Real.norm_eq_abs, norm_bondPrefactor_eq_one, mul_one]
    exact le_mul_of_one_le_left (by positivity) (by norm_num)

private theorem secondBareCarryDegree_mass_le (b : ℝ) (hb : 0 ≤ b) (p d : ℕ) (a : ℝ) :
    (∑ e : Fin (secondBareEndpointCount d), ∑ c : Fin (2 * (d + 1)) → Fin 4,
      ENNReal.ofReal (b ^ (2 * (d + 1)) *
        planeTopSupportMoment (Finset.univ.image (secondBareCarryWord d e c)) ^ p) *
        ‖secondBareCarryCoefficient a d e c‖ₑ) ≤
      ENNReal.ofReal ((64 * b ^ 2) * ((d : ℝ) + 2) ^ p *
        (|bareCoordinate a| * b ^ 2 / 2) ^ d) := by
  let n := 2 * (d + 1)
  let R := b ^ n * ((d : ℝ) + 2) ^ p * (2 * (|bareCoordinate a| / 32) ^ d)
  have h (e : Fin (secondBareEndpointCount d)) (c : Fin n → Fin 4) :
      ENNReal.ofReal (b ^ n * planeTopSupportMoment (Finset.univ.image
        (secondBareCarryWord d e c)) ^ p) * ‖secondBareCarryCoefficient a d e c‖ₑ ≤
        ENNReal.ofReal R := by
    rw [← ofReal_norm, ← ENNReal.ofReal_mul (by unfold planeTopSupportMoment; positivity)]
    apply ENNReal.ofReal_le_ofReal
    exact mul_le_mul
      (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (by unfold planeTopSupportMoment; positivity)
          (secondBareCarryWord_moment_le d e c) _) (pow_nonneg hb _))
      (secondBareCarryCoefficient_norm_le a d e c) (norm_nonneg _) (by positivity)
  calc
    _ ≤ ∑ _e : Fin (secondBareEndpointCount d), ∑ _c : Fin n → Fin 4, ENNReal.ofReal R :=
      Finset.sum_le_sum fun e _ => Finset.sum_le_sum fun c _ => h e c
    _ = (secondBareEndpointCount d : ℝ≥0∞) * (4 : ℝ≥0∞) ^ n * ENNReal.ofReal R := by
      simp [nsmul_eq_mul, mul_assoc]
    _ ≤ 2 * (4 : ℝ≥0∞) ^ n * ENNReal.ofReal R :=
      mul_le_mul' (mul_le_mul' (by exact_mod_cast secondBareEndpointCount_le d) le_rfl) le_rfl
    _ = _ := by
      rw [← ENNReal.ofReal_ofNat (n := 2), ← ENNReal.ofReal_ofNat (n := 4),
        ← ENNReal.ofReal_pow (by norm_num : (0 : ℝ) ≤ 4),
        ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2),
        ← ENNReal.ofReal_mul (by positivity)]
      congr 1
      dsimp only [R, n]
      have hfour : (4 : ℝ) ^ (2 * (d + 1)) = 16 * 16 ^ d := by
        rw [pow_mul, pow_succ']; norm_num
      rw [hfour, pow_mul b, pow_succ' (b ^ 2),
        show |bareCoordinate a| * b ^ 2 / 2 = (16 * (b ^ 2)) * (|bareCoordinate a| / 32) by ring,
        mul_pow, mul_pow]
      ring

/-- Absolute bare carry mass, with the original top endpoint and every
color choice still present. Any fixed spatial moment and degree reserve
are available. -/
theorem secondBareCarry_mass_le (b : ℝ) (hb : 1 ≤ b) (p : ℕ) :
    ∃ r C : ℝ, 0 < r ∧ 0 ≤ C ∧ ∀ a : ℝ, |bareCoordinate a| ≤ r →
      (∑' d : ℕ, ∑ e : Fin (secondBareEndpointCount d), ∑ c : Fin (2 * (d + 1)) → Fin 4,
        ENNReal.ofReal (b ^ (2 * (d + 1)) *
          planeTopSupportMoment (Finset.univ.image (secondBareCarryWord d e c)) ^ p) *
            ‖secondBareCarryCoefficient a d e c‖ₑ) ≤ ENNReal.ofReal (C * |bareCoordinate a|) := by
  let g (d : ℕ) := (32 * b ^ 4) * ((d : ℝ) + 3) ^ p * (1 / 2 : ℝ) ^ d
  have hg₀ (d : ℕ) : 0 ≤ g d := by dsimp only [g]; positivity
  have hg : Summable g := by
    have hbase : Summable (fun n : ℕ => (n : ℝ) ^ p * (1 / 2 : ℝ) ^ n) :=
      summable_pow_mul_geometric_of_norm_lt_one p (show ‖(1 / 2 : ℝ)‖ < 1 by norm_num)
    have h := (summable_nat_add_iff 3).2 hbase
    refine (h.mul_left ((32 * b ^ 4) * 8)).congr fun d => ?_
    simp only [g, Nat.cast_add, Nat.cast_ofNat, pow_add]
    ring
  refine ⟨(b ^ 2)⁻¹, ∑' d, g d, by positivity, tsum_nonneg hg₀, fun a ha => ?_⟩
  let B (d : ℕ) := ∑ e : Fin (secondBareEndpointCount d), ∑ c : Fin (2 * (d + 1)) → Fin 4,
    ENNReal.ofReal (b ^ (2 * (d + 1)) *
      planeTopSupportMoment (Finset.univ.image (secondBareCarryWord d e c)) ^ p) *
        ‖secondBareCarryCoefficient a d e c‖ₑ
  have hB : B 0 = 0 := by simp [B, secondBareEndpointCount]
  let t := |bareCoordinate a| * b ^ 2 / 2
  have ht : t ≤ 1 / 2 := by
    have hdiv : |bareCoordinate a| ≤ 1 / b ^ 2 := by rw [one_div]; exact ha
    have hv := (le_div_iff₀ (show 0 < b ^ 2 by positivity)).mp hdiv
    dsimp only [t]
    linarith only [hv]
  have hnext (d : ℕ) : B (d + 1) ≤ ENNReal.ofReal (g d * |bareCoordinate a|) := by
    refine (secondBareCarryDegree_mass_le b (zero_le_one.trans hb) p (d + 1) a).trans ?_
    apply ENNReal.ofReal_le_ofReal
    change (64 * b ^ 2) * (((d + 1 : ℕ) : ℝ) + 2) ^ p * t ^ (d + 1) ≤ _
    rw [pow_succ t d]
    have ht₀ : 0 ≤ t := by dsimp only [t]; positivity
    calc
      _ ≤ (64 * b ^ 2) * (((d + 1 : ℕ) : ℝ) + 2) ^ p * ((1 / 2 : ℝ) ^ d * t) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ ht₀ ht _) ht₀) (by positivity)
      _ = _ := by simp only [g, t, Nat.cast_add, Nat.cast_one]; ring
  change (∑' d, B d) ≤ _
  rw [tsum_eq_zero_add' ENNReal.summable, hB, zero_add]
  refine (ENNReal.tsum_le_tsum hnext).trans_eq ?_
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun d => mul_nonneg (hg₀ d) (abs_nonneg _))
    (hg.mul_right _), tsum_mul_right]

/-- Joint choice of a bare endpoint, its Majorana colors, and one
resolved term of the local remainder. -/
abbrev SecondBareRemainderIndex (d : ℕ) :=
  (Fin (secondBareEndpointCount d) × (Fin (2 * (d + 1)) → Fin 4)) ×
    Fin (secondRemainderTermCount d)

/-- Bare carry after preparing an individual resolved child term. -/
def secondBareRemainderWord (d : ℕ) (t : SecondBareRemainderIndex d) :
    Fin (2 * (d + 1)) → Leg :=
  secondRemainderTermWord d (secondBareCarryWord d t.1.1 t.1.2) t.2

/-- The signed bare carry includes the point projection weight and the
same field normalization used on the inherited fast child. -/
noncomputable def secondBareRemainderCoefficient (a z : ℝ) (d : ℕ)
    (t : SecondBareRemainderIndex d) : ℂ :=
  rescaleEven z d * (secondBareCarryCoefficient a d t.1.1 t.1.2 *
    secondRemainderTermWeight d (secondBareCarryWord d t.1.1 t.1.2) t.2)

private theorem secondBareRemainder_mass_degree_le (b : ℝ) (hb : 0 ≤ b)
    (p d : ℕ) (a z : ℝ) (hz : ‖(z : ℂ)‖ ≤ 1 / 2)
    (e : Fin (secondBareEndpointCount d)) (c : Fin (2 * (d + 1)) → Fin 4) :
    (∑ j : Fin (secondRemainderTermCount d), ENNReal.ofReal (b ^ (2 * (d + 1)) *
      planeTopSupportMoment (Finset.univ.image (secondBareRemainderWord d ((e, c), j))) ^ p) *
      ‖secondBareRemainderCoefficient a z d ((e, c), j)‖ₑ) ≤
      ENNReal.ofReal (6 * 2 ^ p) *
        (ENNReal.ofReal ((2 * b) ^ (2 * (d + 1)) *
          planeTopSupportMoment (Finset.univ.image (secondBareCarryWord d e c)) ^ (p + 1)) *
            ‖secondBareCarryCoefficient a d e c‖ₑ) := by
  let w := secondBareCarryWord d e c
  let n := 2 * (d + 1)
  let W (b : ℝ) (j : Fin (secondRemainderTermCount d)) :=
    ENNReal.ofReal (b ^ n *
      planeTopSupportMoment (Finset.univ.image (secondRemainderTermWord d w j)) ^ p)
  let m := ‖secondBareCarryCoefficient a d e c‖ₑ
  let V (j : Fin (secondRemainderTermCount d)) := ‖secondRemainderTermWeight d w j‖ₑ
  have hterm (j : Fin (secondRemainderTermCount d)) :
      W b j * ‖secondBareRemainderCoefficient a z d ((e, c), j)‖ₑ ≤ (W (2 * b) j * V j) * m := by
    have hW : W b j * ENNReal.ofReal (2 ^ n) = W (2 * b) j := by
      unfold W
      rw [← ENNReal.ofReal_mul (by unfold planeTopSupportMoment; positivity)]
      congr 1
      rw [mul_pow]
      ring
    simp only [secondBareRemainderCoefficient, enorm_mul]
    change W b j * (‖rescaleEven z d‖ₑ * (m * V j)) ≤ _
    rw [← mul_assoc, ← hW]
    calc
      _ ≤ (W b j * ENNReal.ofReal (2 ^ n)) * (m * V j) :=
        mul_le_mul' (mul_le_mul' le_rfl (secondRescaleEven_enorm_le z hz d)) le_rfl
      _ = _ := by ac_rfl
  change (∑ j, W b j * ‖secondBareRemainderCoefficient a z d ((e, c), j)‖ₑ) ≤ _
  refine (Finset.sum_le_sum fun j _ => hterm j).trans ?_
  rw [← Finset.sum_mul, ← mul_assoc]
  exact mul_le_mul' (secondRemainderTerms_mass_le (2 * b) (by positivity) p d w) le_rfl

/-- Before collecting any coefficients, the bare carry through the
second preparation retains a pinned mass linear in the bare coupling.
This accounts for the color expansions and the local remainders. -/
theorem secondBareRemainder_mass_le (b : ℝ) (hb : 1 ≤ b) (p : ℕ) :
    ∃ r C : ℝ, 0 < r ∧ 0 ≤ C ∧ ∀ a : ℝ, |bareCoordinate a| ≤ r →
      ∀ z : ℝ, ‖(z : ℂ)‖ ≤ 1 / 2 →
      (∑' d : ℕ, ∑ t : SecondBareRemainderIndex d, ENNReal.ofReal (b ^ (2 * (d + 1)) *
        planeTopSupportMoment (Finset.univ.image (secondBareRemainderWord d t)) ^ p) *
        ‖secondBareRemainderCoefficient a z d t‖ₑ) ≤ ENNReal.ofReal (C * |bareCoordinate a|) := by
  obtain ⟨r, C, hr, hC, H⟩ := secondBareCarry_mass_le (2 * b) (by linarith) (p + 1)
  let a₀ : ℝ := 6 * 2 ^ p
  have h₀ : 0 ≤ a₀ := by dsimp only [a₀]; positivity
  refine ⟨r, a₀ * C, hr, mul_nonneg h₀ hC, fun a ha z hz => ?_⟩
  let B (d : ℕ) := ∑ e : Fin (secondBareEndpointCount d), ∑ c : Fin (2 * (d + 1)) → Fin 4,
    ENNReal.ofReal ((2 * b) ^ (2 * (d + 1)) *
      planeTopSupportMoment (Finset.univ.image (secondBareCarryWord d e c)) ^ (p + 1)) *
      ‖secondBareCarryCoefficient a d e c‖ₑ
  calc
    _ ≤ ∑' d : ℕ, ENNReal.ofReal a₀ * B d := by
      apply ENNReal.tsum_le_tsum
      intro d
      unfold B
      rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
      simp only [Finset.mul_sum]
      exact Finset.sum_le_sum fun e _ => Finset.sum_le_sum fun c _ =>
        secondBareRemainder_mass_degree_le b (zero_le_one.trans hb) p d a z hz e c
    _ ≤ _ := by
      rw [ENNReal.tsum_mul_left, mul_assoc, ENNReal.ofReal_mul h₀]
      exact mul_le_mul' le_rfl (H a ha)

end TiltedIsing.Impl.Reference.GMT17Printed
