-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.LabelledDerivativeLineRate
public import TiltedIsing.Impl.Reference.LabelledContacts
import Mathlib.Tactic

/-! # Fixed-depth shell-line replacement in a local coefficient -/

public section

open MeasureTheory
open scoped BigOperators ENNReal

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG GMT20Parameters

/-- For a common signed coefficient, replacing one finite line by its
plane value changes the contact by the line error times the unchanged
coefficient and the exact contact engineering weight. This applies to
any local polynomial label in either source sector. -/
theorem nativeJetMass_contact_lineReplacement_le {f m : ℕ}
    (h : Nonempty (Fin f ⊕ Fin m)) (T κ ρ s r : ℝ) [Fact (0 < r*T)]
    (dirs : Fin f → List (Fin 2)) (a finite plane : ℂ) {B : ℝ}
    (hline : ‖finite - plane‖ ≤ B) :
    nativeJetMass (m := m) T κ ρ s r dirs
      (VectorMeasure.dirac 0 (a*finite - a*plane)) ≤
    ENNReal.ofReal (ρ^f * (Real.sqrt s)^f * s^(ordinaryJetOrder dirs+m) / s^2) *
      (‖a‖ₑ * ENNReal.ofReal B) := by
  rw [nativeJetMass_dirac_contact h, ← mul_sub, enorm_mul]
  have hB : ‖finite - plane‖ₑ ≤ ENNReal.ofReal B := by
    rw [← ofReal_norm]
    exact ENNReal.ofReal_le_ofReal hline
  exact mul_le_mul' le_rfl (mul_le_mul' le_rfl hB)

/-- The absorbed line error is at most a constant times `2^j/L^2`
for each fixed derivative label, once the rescaled cell has size at
least one. Thus on every fixed shell this is an eventual estimate.
The derivative powers can also be retained by the caller. -/
theorem absorbedTorusShellCoordinate_sub_planar_largeCell_le (P : GMT20Parameters)
    {c : ℝ} (hc : 0 < c) (a b : ℕ) :
    ∃ K : ℝ, 0 < K ∧
      ∀ (j : ℕ) (z : ℂ), ‖z‖ ≤ 1/2 → ∀ (w : ℤˣ) (L : ℝ), 2^j ≤ L →
      ∀ x : ℝ × ℝ, |x.1| ≤ L/2 → |x.2| ≤ L/2 →
        ‖absorbedTorusShellCoordinate P c L j z w a b x -
          shellMultiPartial (shellInverseFourierInterpolation (P.shellMultiplier c j z w))
            (a,b) x‖ ≤ K * (2^j/L^2) := by
  obtain ⟨K,hK,H⟩ := absorbedTorusShellCoordinate_sub_planar_le P hc a b
  refine ⟨K*544, by positivity, ?_⟩
  intro j z hz w L hL x hx hy
  let p : ℝ := 2^j
  have hp : 0 < p := by dsimp [p]; positivity
  have hL' : 0 < L := hp.trans_le hL
  have hrL : 1 ≤ p⁻¹ * L := by
    rw [inv_mul_eq_div, le_div_iff₀ hp, one_mul]
    exact hL
  have hdiv : 16 / (p⁻¹*L)^2 ≤ (16 : ℝ) := by
    apply (div_le_iff₀ (by positivity)).mpr
    nlinarith [pow_le_pow_left₀ (show (0 : ℝ) ≤ 1 by norm_num) hrL 2]
  have hpow : (p⁻¹)^(a+b) ≤ 1 :=
    pow_le_one₀ (inv_nonneg.mpr hp.le) (inv_le_one_of_one_le₀ (by dsimp [p]; exact one_le_pow₀ (by norm_num)))
  have hbase := H j z hz w L hL' x hx hy
  change _ ≤ K * (p⁻¹)^(1+(a+b)) * (32/(p⁻¹*L)^2 * (1+16/(p⁻¹*L)^2)) at hbase
  refine hbase.trans ?_
  rw [pow_add, pow_one]
  calc
    _ ≤ K * p⁻¹ * (32/(p⁻¹*L)^2 * (1+16/(p⁻¹*L)^2)) := by
      gcongr
      exact mul_le_of_le_one_right (by positivity) hpow
    _ ≤ K * p⁻¹ * (32/(p⁻¹*L)^2 * 17) := by gcongr; linarith
    _ = K * 544 * (p/L^2) := by field_simp [hp.ne', hL'.ne']; ring

/-- Sum the line replacement over the signed contact histories.
The second term measures any change in the incoming amplitudes and
survives even when the finite and plane lines coincide. -/
theorem contact_hasSum_sub_plane_le_of_lineRates {I : Type*}
    (a b finite plane : I → ℂ) (C : I → ℝ) (j : ℕ) (L : ℝ)
    (F P : ℂ) (C₁ C₂ : ℝ)
    (hF : HasSum (fun i => a i * finite i) F)
    (hP : HasSum (fun i => b i * plane i) P)
    (hC₁ : HasSum (fun i => ‖a i‖ * C i) C₁)
    (hC₂ : HasSum (fun i => ‖a i - b i‖ * ‖plane i‖) C₂)
    (hline : ∀ i, ‖finite i - plane i‖ ≤ C i * (2^j/L^2)) :
    ‖F - P‖ ≤ C₁ * (2^j/L^2) + C₂ := by
  apply (hF.sub hP).norm_le_of_bounded ((hC₁.mul_right (2^j/L^2)).add hC₂)
  intro i
  change ‖a i * finite i - b i * plane i‖ ≤
    (‖a i‖ * C i) * (2^j/L^2) + ‖a i - b i‖ * ‖plane i‖
  rw [show a i * finite i - b i * plane i =
      a i * (finite i - plane i) + (a i - b i) * plane i by ring]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, norm_mul, mul_assoc]
  exact add_le_add (mul_le_mul_of_nonneg_left (hline i) (norm_nonneg _)) (le_refl _)

/-- A changing incoming amplitude can dominate the inverse-square line
error even when the line itself agrees exactly. A signed contact
converging as `1/L` cannot be bounded by any uniform `K/L^2`. -/
theorem nativeContact_inv_not_inverseSquare (K L₀ : ℝ) :
    ∃ L : ℝ, L₀ ≤ L ∧ 1 ≤ L ∧ ‖((L⁻¹ : ℝ) : ℂ)‖ > K/L^2 := by
  let L := max (max 1 L₀) (K+1)
  have hOne : 1 ≤ L := (le_max_left _ _).trans (le_max_left _ _)
  refine ⟨L, (le_max_right _ _).trans (le_max_left _ _), hOne, ?_⟩
  have hL : 0 < L := lt_of_lt_of_le zero_lt_one hOne
  rw [Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hL.le)]
  apply (div_lt_iff₀ (sq_pos_of_pos hL)).mpr
  rw [pow_two, ← mul_assoc, inv_mul_cancel₀ hL.ne', one_mul]
  exact lt_of_lt_of_le (by linarith : K < K+1) (le_max_right _ _)

/-- A normalized local density has positive marginal mass even at zero
coupling. It cannot be included in the small activity of the combined
ordinary and one-source shell. -/
theorem nativeLocalSourceUnit_mass {T κ ρ s r : ℝ} [Fact (0 < r*T)]
    (hs : 0 < s) :
    nativeJetMass (f := 2) (m := 1) T κ ρ s r (fun _ => [])
      (VectorMeasure.dirac 0 (1 : ℂ)) = ENNReal.ofReal (ρ^2) := by
  rw [nativeJetMass_dirac_contact (by infer_instance)]
  simp only [ordinaryJetOrder, List.length_nil, Finset.sum_const_zero, zero_add,
    pow_one, Real.sq_sqrt hs.le, enorm_one, mul_one]
  congr 1
  field_simp

end TiltedIsing.Impl.Reference.Packet7R1
