-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferenceUVTorusDangerousNorm
public import TiltedIsing.Impl.RG.ReferenceUVTorusImprovedScaleBounds
import TiltedIsing.Impl.RG.ReferenceUVTorusCarryNorm
import TiltedIsing.Impl.RG.ReferenceUVTorusCoefficientParity
import Mathlib.Tactic

/-! # The three exceptional terms in the joint scale norm -/

public section

open MeasureTheory
open scoped BigOperators ENNReal

namespace TiltedIsing.Impl.RG

/-- The normalization factors of the three exceptional sectors. -/
theorem referenceUV_normalized_danger_factors (h : ℤ) (ε ρ : ℝ) (hε : 0 < ε) (hρ : 0 < ρ) :
    let τ := referenceUV_uvNormScale h
    let ζ := referenceUV_sourceFugacity ρ h
    let A := referenceUV_fermionFugacity ε h
    τ * ENNReal.ofReal (A^2) = ENNReal.ofReal (ε⁻¹^2) * ENNReal.ofReal ((2 : ℝ)^(-h)) ∧
    τ * ENNReal.ofReal (A^4) = ENNReal.ofReal (ε⁻¹^4) ∧
    τ * ζ * ENNReal.ofReal (A^2) = ENNReal.ofReal (ρ*ε⁻¹^2) := by
  intro τ ζ A
  let s : ℝ := (2 : ℝ)^h
  have hs : 0 < s := by dsimp [s]; positivity
  have hA : A^2 = s/ε^2 := by
    unfold A referenceUV_fermionFugacity
    rw [div_pow, Real.sq_sqrt hs.le]
  have hA4 : A^4 = (s/ε^2)^2 := by rw [show (4 : ℕ) = 2*2 by decide, pow_mul, hA]
  have hτ : τ = ENNReal.ofReal (s⁻¹^2) := by
    unfold τ referenceUV_uvNormScale
    rw [show -2*h = -(h*2) by ring, zpow_neg, zpow_mul, zpow_ofNat, inv_pow]
  have hz : ENNReal.ofReal ((2 : ℝ)^(-h)) = ENNReal.ofReal s⁻¹ := by rw [zpow_neg]
  have heq (x y : ℝ) (hx : 0 ≤ x) : ENNReal.ofReal x * ENNReal.ofReal y = ENNReal.ofReal (x*y) :=
    (ENNReal.ofReal_mul hx).symm
  constructor
  · rw [hA, hτ, hz, heq _ _ (by positivity), heq _ _ (by positivity)]
    congr 1
    field_simp
  constructor
  · rw [hA4, hτ, heq _ _ (by positivity)]
    congr 1
    field_simp
  · unfold ζ referenceUV_sourceFugacity
    rw [hA, hτ, heq _ _ (by positivity), heq _ _ (by positivity)]
    congr 1
    field_simp
    rfl

/-- A bound on each actual series gives the corresponding bound in
the joint scale norm. The zero-order pure fermion coefficient vanishes;
the order-one quartic and order-zero marked source enter separately. -/
theorem referenceUV_torusJointMass_le_of_dangerousSeries
    (L : ℝ) [Fact (0 < L)] (hL : 0 < L) (M : ℕ) (h : ℤ) (n : ℕ) (hh : 0 ≤ h)
    (v : ReferenceUVSquareTorus L → ℂ) (hv : Continuous v)
    (κ ε ρ : ℝ) (hε : 0 < ε) (hρ : 0 < ρ) (γ B₂ B₄ B₃ C₂ C₄ : ℝ≥0∞)
    (h₂ : (∑' r, γ^(r+1)*referenceUV_torusNoSourceOrderMass (r+1) L hL M h n v κ (0 : Fin 2)) ≤
      B₂*ENNReal.ofReal ((2 : ℝ)^(-h)))
    (h₄ : (∑' r, γ^(r+2)*referenceUV_torusNoSourceOrderMass (r+2) L hL M h n v κ (0 : Fin 4)) ≤
      B₄*referenceUV_uvNormScale h)
    (h₃ : (∑' r, γ^(r+1)*referenceUV_torusOneSourceOrderMass (r+1) L hL M h n v κ) ≤
      B₃*referenceUV_uvNormScale h)
    (hBare₄ : referenceUV_torusNoSourceOrderMass 1 L hL M h n v κ (0 : Fin 4) ≤ C₄)
    (hBare₃ : referenceUV_torusOneSourceOrderMass 0 L hL M h n v κ ≤ C₂) :
    let τ := referenceUV_uvNormScale h
    let ζ := referenceUV_sourceFugacity ρ h
    let mass := referenceUV_torusSteinerInputMass L hL v M h n κ (referenceUV_fermionFugacity ε h)
    let I := τ*referenceUV_uvIrrelevantJointMass γ ζ mass
    τ*referenceUV_uvJointMass γ ζ mass ≤ I +
      (ENNReal.ofReal (ε⁻¹^2)*B₂ + ENNReal.ofReal (ε⁻¹^4)*(γ*C₄+B₄) +
        ENNReal.ofReal (ρ*ε⁻¹^2)*(C₂+B₃)) := by
  classical
  intro τ ζ mass I
  let A := referenceUV_fermionFugacity ε h
  let Q (r : ℕ) := referenceUV_torusNoSourceOrderMass r L hL M h n v κ (0 : Fin 2)
  let U (r : ℕ) := referenceUV_torusNoSourceOrderMass r L hL M h n v κ (0 : Fin 4)
  let T (r : ℕ) := referenceUV_torusOneSourceOrderMass r L hL M h n v κ
  let Z := ENNReal.ofReal ((2 : ℝ)^(-h))
  have hZ : Z ≤ 1 := by
    unfold Z
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (zpow_le_one_of_nonpos₀ (by norm_num) (by omega))
  have hτ : τ ≤ 1 := by
    unfold τ referenceUV_uvNormScale
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (zpow_le_one_of_nonpos₀ (by norm_num) (by omega))
  have hQ (r : ℕ) : mass r 0 2 = ENNReal.ofReal (A^2)*Q r := by
    unfold mass Q referenceUV_torusSteinerInputMass referenceUV_torusNoSourceOrderMass
    rw [dite_eq_left (by decide : 2 ≤ (2 : ℕ) ∧ Even (2 : ℕ))]
    simp only [Fintype.sum_unique]
    rfl
  have hU (r : ℕ) : mass r 0 4 = ENNReal.ofReal (A^4)*U r := by
    unfold mass U referenceUV_torusSteinerInputMass referenceUV_torusNoSourceOrderMass
    rw [dite_eq_left (by decide : 2 ≤ (4 : ℕ) ∧ Even (4 : ℕ))]
    simp only [Fintype.sum_unique]
    rfl
  have hT (r : ℕ) : mass r 1 2 = ENNReal.ofReal (A^2)*T r := by
    unfold mass T referenceUV_torusSteinerInputMass referenceUV_torusOneSourceOrderMass
    rw [dif_pos (by decide : 2 ≤ (2 : ℕ) ∧ Even (2 : ℕ))]
    apply congrArg (ENNReal.ofReal (A^2) * ·)
    apply Finset.sum_congr rfl
    intro χ _
    apply Finset.sum_congr rfl
    intro α _
    haveI : Nonempty (Fin (r+1)) := ⟨⟨0, Nat.zero_lt_succ r⟩⟩
    exact referenceUV_torusCoefficient_steinerMass_reanchor (r := r) L hL v hv χ α M h n κ
      (.inl 0) (.inr 0)
  have hQ0 : Q 0 = 0 := by
    simp [Q, referenceUV_torusNoSourceOrderMass, referenceUV_torusCoefficient_zeroCouplingOrder_at_zeroSources]
  have hU0 : U 0 = 0 := by
    simp [U, referenceUV_torusNoSourceOrderMass, referenceUV_torusCoefficient_zeroCouplingOrder_at_zeroSources]
  have hQsum : (∑' r, γ^r*Q r) ≤ B₂ := by
    rw [tsum_eq_zero_add' ENNReal.summable, hQ0, mul_zero, zero_add]
    exact h₂.trans (mul_le_of_le_one_right' hZ)
  have hUsum : (∑' r, γ^r*U r) ≤ γ*C₄+B₄ := by
    rw [tsum_eq_zero_add' ENNReal.summable, hU0, mul_zero, zero_add,
      tsum_eq_zero_add' ENNReal.summable, zero_add, pow_one]
    exact add_le_add (mul_le_mul' le_rfl hBare₄) (h₄.trans (mul_le_of_le_one_right' hτ))
  have hTsum : (∑' r, γ^r*T r) ≤ C₂+B₃ := by
    rw [tsum_eq_zero_add' ENNReal.summable, pow_zero, one_mul]
    exact add_le_add hBare₃ (h₃.trans (mul_le_of_le_one_right' hτ))
  obtain ⟨h2,h4,h3⟩ := referenceUV_normalized_danger_factors h ε ρ hε hρ
  change τ * ENNReal.ofReal (A^2) = ENNReal.ofReal (ε⁻¹^2)*Z at h2
  change τ * ENNReal.ofReal (A^4) = ENNReal.ofReal (ε⁻¹^4) at h4
  change τ * ζ * ENNReal.ofReal (A^2) = ENNReal.ofReal (ρ*ε⁻¹^2) at h3
  change τ*referenceUV_uvJointMass γ ζ mass ≤ _
  rw [referenceUV_uvJointMass_eq_irrelevant_add_dangerous, mul_add, mul_add, mul_add]
  apply add_le_add_right
  have step₂ : τ*(∑' r, γ^r*mass r 0 2) ≤ ENNReal.ofReal (ε⁻¹^2)*B₂ := by
    simp_rw [hQ, show ∀ r, γ^r*(ENNReal.ofReal (A^2)*Q r) = ENNReal.ofReal (A^2)*(γ^r*Q r) by
      intro r; ac_rfl]
    rw [ENNReal.tsum_mul_left, ← mul_assoc, h2, mul_assoc]
    exact mul_le_mul' le_rfl ((mul_le_mul' hZ hQsum).trans_eq (one_mul _))
  have step₄ : τ*(∑' r, γ^r*mass r 0 4) ≤ ENNReal.ofReal (ε⁻¹^4)*(γ*C₄+B₄) := by
    simp_rw [hU, show ∀ r, γ^r*(ENNReal.ofReal (A^4)*U r) = ENNReal.ofReal (A^4)*(γ^r*U r) by
      intro r; ac_rfl]
    rw [ENNReal.tsum_mul_left, ← mul_assoc, h4]
    exact mul_le_mul' le_rfl hUsum
  have step₃ : τ*(∑' r, γ^r*ζ*mass r 1 2) ≤ ENNReal.ofReal (ρ*ε⁻¹^2)*(C₂+B₃) := by
    simp_rw [hT, show ∀ r, γ^r*ζ*(ENNReal.ofReal (A^2)*T r) =
        (ζ*ENNReal.ofReal (A^2))*(γ^r*T r) by intro r; ac_rfl]
    rw [ENNReal.tsum_mul_left, ← mul_assoc, ← mul_assoc τ, h3]
    exact mul_le_mul' le_rfl hTsum
  exact add_le_add (add_le_add step₂ step₄) step₃

end TiltedIsing.Impl.RG
