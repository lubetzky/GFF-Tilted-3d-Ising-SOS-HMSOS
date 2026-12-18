-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.SharpTwoEdgeWardFormalMarkedProduct
public import TiltedIsing.Impl.RG.SharpTwoEdgeWardMarkedSeriesMajorant
import Mathlib.Tactic

/-! # The two marked formal series and their fixed-basis bounds -/

public section

namespace TiltedIsing.Impl.RG

open MvPowerSeries

/-- Keep the coupling variable and set all source variables to zero. -/
@[expose] noncomputable def referenceUV_couplingRestriction {V A : Type*} [CommRing A]
    [Algebra ℂ A] : MvPowerSeries (Option V) A →ₐ[A] PowerSeries A :=
  killCompl (⟨fun _ : Unit => none, fun _ _ _ => Subsingleton.elim _ _⟩ : Unit ↪ Option V)

/-- Read the coupling coefficient with no remaining source powers. -/
theorem referenceUV_coeff_couplingRestriction {V A : Type*} [CommRing A] [Algebra ℂ A]
    (Z : MvPowerSeries (Option V) A) (r : ℕ) :
    PowerSeries.coeff r (referenceUV_couplingRestriction Z) = coeff (Finsupp.single none r) Z := by
  change coeff (Finsupp.single () r) (killCompl _ Z) = _
  rw [coeff_killCompl, Finsupp.embDomain_single]
  rfl

/-- Denote the derivative restricted to the coupling direction. -/
@[expose] noncomputable def referenceUV_restrictedSourceDerivative {V A : Type*} [CommRing A]
    [Algebra ℂ A] (i : V) (Z : MvPowerSeries (Option V) A) : PowerSeries A :=
  referenceUV_couplingRestriction (pderiv (some i) Z)

theorem referenceUV_coeff_restrictedSourceDerivative {V A : Type*} [CommRing A] [Algebra ℂ A]
    (Z : MvPowerSeries (Option V) A) (i : V) (r : ℕ) :
    PowerSeries.coeff r (referenceUV_restrictedSourceDerivative i Z) =
      coeff (Finsupp.single none r + Finsupp.single (some i) 1) Z := by
  simp [referenceUV_restrictedSourceDerivative, referenceUV_coeff_couplingRestriction,
    coeff_pderiv]

/-- Distinct source derivatives each read the first power of their own variable. -/
theorem referenceUV_coeff_restrictedTwoSourceDerivative {V A : Type*} [CommRing A]
    [Algebra ℂ A] (Z : MvPowerSeries (Option V) A) {i j : V} (hij : i ≠ j) (r : ℕ) :
    PowerSeries.coeff r (referenceUV_couplingRestriction (pderiv (some i) (pderiv (some j) Z))) =
      coeff (Finsupp.single none r + Finsupp.single (some i) 1 + Finsupp.single (some j) 1) Z := by
  simp [referenceUV_coeff_couplingRestriction, coeff_pderiv, hij]

/-- A normalized formal partition can be recovered from its logarithm
after restricting to the coupling. -/
theorem referenceUV_couplingRestriction_eq_exp_log {V A : Type*} [CommRing A]
    [Algebra ℂ A] [Algebra ℚ A] [IsScalarTower ℚ ℂ A]
    (Z : MvPowerSeries (Option V) A) (hZ : Z.constantCoeff = 1) :
    let S := referenceUV_couplingRestriction (referenceUV_formalSourceLog Z)
    PowerSeries.constantCoeff S = 0 ∧
      referenceUV_couplingRestriction Z = (PowerSeries.exp A).subst S := by
  intro S
  have h := referenceUV_formalSourceLog_killCompl
    (⟨fun _ : Unit => none, fun _ _ _ => Subsingleton.elim _ _⟩ : Unit ↪ Option V) Z hZ
  change S = referenceUV_formalSourceLog (referenceUV_couplingRestriction Z) at h
  have hc : PowerSeries.constantCoeff (referenceUV_couplingRestriction Z) = 1 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, referenceUV_coeff_couplingRestriction,
      Finsupp.single_zero, coeff_zero_eq_constantCoeff_apply, hZ]
  rw [h]
  exact ⟨PowerSeries.constantCoeff_logOf hc,
    (referenceUV_formalSourceExp_formalSourceLog hc).symm⟩

/-- The formal two-source moment is the unmarked exponential times
the connected two-source logarithm and the product of singleton marks. -/
theorem referenceUV_couplingRestriction_twoSourceProduct {V A : Type*} [CommRing A]
    [Algebra ℂ A] [Algebra ℚ A] [IsScalarTower ℚ ℂ A]
    (Z : MvPowerSeries (Option V) A) (hZ : Z.constantCoeff = 1) (i j : V) :
    let W := referenceUV_formalSourceLog Z
    let Z₀ := referenceUV_couplingRestriction Z
    let U₁ := referenceUV_restrictedSourceDerivative i W
    let U₂ := referenceUV_restrictedSourceDerivative j W
    let U₁₂ := referenceUV_couplingRestriction (pderiv (some i) (pderiv (some j) W))
    referenceUV_couplingRestriction (pderiv (some i) (pderiv (some j) Z)) =
      Z₀ * (U₁₂ + U₁ * U₂) := by
  obtain ⟨z, hz⟩ := (isUnit_iff_constantCoeff.mpr (hZ ▸ isUnit_one) : IsUnit Z)
  have h := referenceUV_twoSourceDerivative_killCompl_eq_logProducts
    (⟨fun _ : Unit => none, fun _ _ _ => Subsingleton.elim _ _⟩ : Unit ↪ Option V)
    z (hz ▸ hZ) (some i) (some j)
  simpa only [hz, referenceUV_couplingRestriction, referenceUV_restrictedSourceDerivative] using h

open PowerSeries in
/-- Halving a positive radius turns a uniform weighted coefficient
bound into an absolutely summable coordinate majorant. -/
theorem basisCoordNorm_summable_halfRadius_of_coeffBound {ι A : Type*} [Fintype ι]
    [CommRing A] [Algebra ℂ A]
    (b : Module.Basis ι ℂ A) (S : PowerSeries A) (R B : ℝ) (hR : 0 < R)
    (hB : ∀ r, basisCoordNorm b (PowerSeries.coeff r S) * R^r ≤ B) :
    Summable (fun r => basisCoordNorm b (PowerSeries.coeff r S)*(R/2)^r) ∧
      (∑' r, basisCoordNorm b (PowerSeries.coeff r S)*(R/2)^r) ≤ 2*B := by
  have h := hasSum_geometric_two.mul_left B
  rw [mul_comm B 2] at h
  have hle (r : ℕ) : basisCoordNorm b (PowerSeries.coeff r S)*(R/2)^r ≤ B*(1/2)^r := by
    rw [show R/2 = R*(1/2) by ring, mul_pow, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (hB r) (by positivity)
  have hs := Summable.of_nonneg_of_le
    (fun r => mul_nonneg (basisCoordNorm_nonneg b _) (pow_nonneg (by positivity) r))
    hle h.summable
  exact ⟨hs, (hs.tsum_le_tsum hle h.summable).trans_eq h.tsum_eq⟩

/-- The unmarked exponential is absolutely summable in the fixed
coordinate norm whenever the logarithm has an absolute majorant. -/
theorem basisCoordNorm_summable_formalExp_of_majorant {ι A : Type*} [Fintype ι]
    [CommRing A] [Algebra ℂ A] [Algebra ℚ A]
    (b : Module.Basis ι ℂ A) (S : PowerSeries A) (m : ℕ → ℝ) (hm : ∀ r, 0 ≤ m r)
    (hS : ∀ r, basisCoordNorm b (PowerSeries.coeff r S) ≤ m r)
    (h0 : PowerSeries.constantCoeff S = 0) (t : ℝ) (ht : 0 ≤ t)
    (hs : Summable fun r => m r * t^r) :
    let Z := (PowerSeries.exp A).subst S
    let D := (basisCoordNorm b 1 + 1) *
      Real.exp ((basisMulConst b + 1) * ∑' r, m r * t^r)
    Summable (fun r => basisCoordNorm b (PowerSeries.coeff r Z)*t^r) ∧
      (∑' r, basisCoordNorm b (PowerSeries.coeff r Z)*t^r) ≤ Fintype.card ι * D := by
  classical
  intro Z D
  have H (i : ι) :
      Summable (fun r => ‖b.coord i (PowerSeries.coeff r Z)‖*t^r) ∧
        (∑' r, ‖b.coord i (PowerSeries.coeff r Z)‖*t^r) ≤ D := by
    have h := tsum_norm_formalExp_mul_pow_le b (b.coord i) S m hm hS ht hs
    have hb : (∑ j, ‖b.coord i (b j)‖) = 1 := by
      rw [Finset.sum_eq_single i]
      · simp
      · intro j _ hj
        simp [Module.Basis.coord_apply, Ne.symm hj]
      · simp
    simpa only [← coeff_exp_subst_eq_sum S h0, hb, one_mul, D, Z] using h
  have he (r : ℕ) : basisCoordNorm b (PowerSeries.coeff r Z)*t^r =
      ∑ i, ‖b.coord i (PowerSeries.coeff r Z)‖*t^r := by
    simp [basisCoordNorm, Finset.sum_mul, Module.Basis.coord_apply]
  simp_rw [he]
  refine ⟨summable_sum fun i _ => (H i).1, ?_⟩
  rw [Summable.tsum_finsetSum (fun i _ => (H i).1)]
  exact (Finset.sum_le_sum (fun i _ => (H i).2)).trans_eq (by simp)

/-- Bounds on the four logarithm series control the infrared expectation
of the truncated marked partition on the half-radius disc. -/
theorem norm_sum_restrictedTwoSourceDerivative_le_of_coeffBounds {ι V A : Type*} [Fintype ι]
    [CommRing A] [Algebra ℂ A] [Algebra ℚ A] [IsScalarTower ℚ ℂ A]
    (b : Module.Basis ι ℂ A) (E : A →ₗ[ℂ] ℂ) (Z : MvPowerSeries (Option V) A)
    (hZ : Z.constantCoeff = 1) (i j : V)
    (R B₀ B₁ B₂ B₁₂ : ℝ) (hR : 0 < R) (hB₀ : 0 ≤ B₀)
    (m : ℕ) (x : ℂ) (hx : ‖x‖ ≤ R/2) :
    let W := referenceUV_formalSourceLog Z
    let U₀ := referenceUV_couplingRestriction W
    let U₁ := referenceUV_restrictedSourceDerivative i W
    let U₂ := referenceUV_restrictedSourceDerivative j W
    let U₁₂ := referenceUV_couplingRestriction (pderiv (some i) (pderiv (some j) W))
    (∀ r, basisCoordNorm b (PowerSeries.coeff r U₀) * R^r ≤ B₀) →
    (∀ r, basisCoordNorm b (PowerSeries.coeff r U₁) * R^r ≤ B₁) →
    (∀ r, basisCoordNorm b (PowerSeries.coeff r U₂) * R^r ≤ B₂) →
    (∀ r, basisCoordNorm b (PowerSeries.coeff r U₁₂) * R^r ≤ B₁₂) →
    let D := basisMulConst b
    let B := Fintype.card ι * (basisCoordNorm b 1 + 1) * Real.exp ((D + 1) * (2 * B₀))
    ‖∑ r ∈ Finset.range m,
      E (PowerSeries.coeff r
        (referenceUV_couplingRestriction (pderiv (some i) (pderiv (some j) Z)))) * x^r‖ ≤
      (∑ k, ‖E (b k)‖) * D * B * (2 * B₁₂ + D * (2 * B₁) * (2 * B₂)) := by
  intro W U₀ U₁ U₂ U₁₂ H₀ H₁ H₂ H₁₂ D B
  have ht : 0 ≤ R/2 := by positivity
  let a (r : ℕ) := B₀ / R^r
  have ha (r : ℕ) : 0 ≤ a r := div_nonneg hB₀ (pow_nonneg hR.le _)
  have ha' (r : ℕ) : basisCoordNorm b (PowerSeries.coeff r U₀) ≤ a r :=
    (le_div_iff₀ (pow_pos hR _)).mpr (H₀ _)
  have hGeom : (fun r : ℕ => B₀*(1/2)^r) = fun r => a r*(R/2)^r := by
    funext r
    dsimp only [a]
    rw [div_pow, div_pow]
    field_simp <;> simp
  have hsum : HasSum (fun r => a r*(R/2)^r) (2*B₀) := by
    rw [← hGeom, mul_comm 2 B₀]
    exact hasSum_geometric_two.mul_left B₀
  obtain ⟨h0, hExp⟩ := referenceUV_couplingRestriction_eq_exp_log Z hZ
  have hE := basisCoordNorm_summable_formalExp_of_majorant b U₀ a ha ha' h0 (R/2) ht hsum.summable
  dsimp only at hE
  rw [hsum.tsum_eq, ← hExp, ← mul_assoc] at hE
  rw [referenceUV_couplingRestriction_twoSourceProduct Z hZ i j]
  exact norm_sum_twoSourceSeries_le_of_massBounds b E
    (referenceUV_couplingRestriction Z) U₁ U₂ U₁₂ (R/2) B (2*B₁) (2*B₂) (2*B₁₂) ht hE
    (basisCoordNorm_summable_halfRadius_of_coeffBound b U₁ R B₁ hR H₁)
    (basisCoordNorm_summable_halfRadius_of_coeffBound b U₂ R B₂ hR H₂)
    (basisCoordNorm_summable_halfRadius_of_coeffBound b U₁₂ R B₁₂ hR H₁₂) m x hx

end TiltedIsing.Impl.RG
