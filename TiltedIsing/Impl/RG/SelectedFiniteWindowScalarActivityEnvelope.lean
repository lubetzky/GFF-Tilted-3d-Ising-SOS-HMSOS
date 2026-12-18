-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.FirstSourcesAnalyticResummation
import TiltedIsing.Impl.RG.ReferenceLatticeHigherFormalLog

/-! # Uniform scalar logarithmic order bounds near a fixed moment series -/

public section

open Filter PowerSeries
open scoped Topology BigOperators

namespace TiltedIsing.Impl.RG

private theorem ordinaryLog_eq_coeff_logOf {A : Type*} [CommRing A] [Algebra ℂ A]
    [Algebra ℚ A] [IsScalarTower ℚ ℂ A]
    (F : PowerSeries A) (hF : constantCoeff F = 1) (n : ℕ) :
    firstSourceOrdinaryLogCoefficient F n = coeff n (logOf F) := by
  rw [referenceLattice_formalLog_coeff_finiteLog F hF (le_refl n)]
  simp only [firstSourceOrdinaryLogCoefficient, referenceUV_finiteLog, map_sum, coeff_smul]

private theorem logCorrection_envelope {A : Type*} [NormedCommRing A] [NormOneClass A]
    [NormedAlgebra ℂ A] (e : ℕ → ℝ) (he : ∀ n, 0 ≤ e n) (hs : Summable e)
    (hsmall : (∑' n, e n) < 1) :
    ∃ E : ℕ → ℝ, Summable E ∧ ∀ H : PowerSeries A, (∀ n, ‖coeff n H‖ ≤ e n) →
      ∀ n, ‖firstSourceOrdinaryLogCoefficient (1 + H) n‖ ≤ E n := by
  let P : PowerSeries ℝ := mk e
  have hP (n : ℕ) : coeff n P = e n := coeff_mk _ _
  have hpos (k n : ℕ) : 0 ≤ coeff n (P^k) := by
    induction k generalizing n with
    | zero => simp only [pow_zero, coeff_one]; split <;> norm_num
    | succ k ih =>
      rw [pow_succ', coeff_mul]
      exact Finset.sum_nonneg fun a _ => mul_nonneg (hP a.1 ▸ he a.1) (ih a.2)
  have habs : Summable (fun n => ‖coeff n P‖) := by
    simpa only [hP, Real.norm_of_nonneg (he _)] using hs
  have hrow (k : ℕ) : Summable (fun n => coeff n (P^k)) := by
    simpa only [Real.norm_of_nonneg (hpos k _)] using (firstSourceBanachSeries_pow P habs k).1
  have hmass (k : ℕ) : (∑' n, coeff n (P^k)) ≤ (∑' n, e n)^k := by
    simpa only [hP, Real.norm_of_nonneg (he _), Real.norm_of_nonneg (hpos k _)] using
      firstSourceBanachSeries_pow_norm_le P habs k
  have hjoint : Summable (fun p : ℕ × ℕ => coeff p.2 (P^p.1)) := by
    apply (summable_prod_of_nonneg (fun p => hpos p.1 p.2)).mpr
    exact ⟨hrow, (summable_geometric_of_lt_one (tsum_nonneg he) hsmall).of_nonneg_of_le
      (fun k => tsum_nonneg (hpos k)) hmass⟩
  obtain ⟨hcol, hE⟩ := (summable_prod_of_nonneg (fun p : ℕ × ℕ => hpos p.2 p.1)).mp
    ((Equiv.prodComm ℕ ℕ).summable_iff.mpr hjoint)
  refine ⟨fun n => ∑' k, coeff n (P^k), hE, ?_⟩
  intro H hH n
  have hpow (k n : ℕ) : ‖coeff n (H^k)‖ ≤ coeff n (P^k) := by
    induction k generalizing n with
    | zero => simp only [pow_zero, coeff_one]; split <;> simp
    | succ k ih =>
      rw [pow_succ', pow_succ', coeff_mul, coeff_mul]
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun a _ => ?_)
      exact (norm_mul_le _ _).trans (mul_le_mul (hP a.1 ▸ hH a.1) (ih a.2)
        (norm_nonneg _) (by rw [hP]; exact he a.1))
  unfold firstSourceOrdinaryLogCoefficient
  simp only [add_sub_cancel_left]
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun k hk => ?_).trans
    ((hcol n).sum_le_tsum _ fun k _ => hpos k n))
  have hk₀ : 0 < k := Nat.pos_of_ne_zero (Finset.mem_erase.mp hk).1
  have hk₁ : ‖((-1 : ℂ)^(k-1))/(k : ℂ)‖ ≤ 1 := by
    rw [norm_div, norm_pow, norm_neg, norm_one, one_pow, Complex.norm_natCast]
    rw [one_div]
    exact inv_le_one_of_one_le₀ (by exact_mod_cast hk₀ : (1 : ℝ) ≤ k)
  exact (norm_smul_le _ _).trans ((mul_le_of_le_one_left (norm_nonneg _) hk₁).trans (hpow k n))

private theorem ordinaryLog_perturbation
    {A : Type*} [CommRing A] [Algebra ℂ A] [Algebra ℚ A] [IsScalarTower ℚ ℂ A]
    (F F₀ I : PowerSeries A) (hF : constantCoeff F = 1) (h₀ : constantCoeff F₀ = 1)
    (hI : F₀ * I = 1) (n : ℕ) :
    firstSourceOrdinaryLogCoefficient F n =
      firstSourceOrdinaryLogCoefficient F₀ n +
        firstSourceOrdinaryLogCoefficient (1 + (F - F₀) * I) n := by
  let H := (F - F₀) * I
  have hsplit : F = F₀ * (1 + H) := by
    calc
      F = F₀ + (F - F₀) := by ring
      _ = F₀ * (1 + H) := by
        rw [mul_add, mul_one, show F₀ * H = (F - F₀) * (F₀ * I) from by
          dsimp only [H]; ac_rfl, hI, mul_one]
  have hH : constantCoeff (1 + H) = 1 := by simp [H, hF, h₀]
  have hFormal : logOf F = logOf F₀ + logOf (1 + H) :=
    (congrArg logOf hsplit).trans (referenceLattice_formalLog_mul F₀ (1 + H) h₀ hH)
  change _ = _ + firstSourceOrdinaryLogCoefficient (1 + H) n
  rw [ordinaryLog_eq_coeff_logOf F hF, hFormal, map_add,
    ← ordinaryLog_eq_coeff_logOf F₀ h₀, ← ordinaryLog_eq_coeff_logOf (1 + H) hH]

private theorem perturbation_convolution
    (d p : ℕ → ℝ) (hd : ∀ n, 0 ≤ d n) (hp : ∀ n, 0 ≤ p n)
    (hdSum : Summable d) (hpSum : Summable p) :
    let e (n : ℕ) := ∑ a ∈ Finset.HasAntidiagonal.antidiagonal n, d a.1 * p a.2
    (∀ n, 0 ≤ e n) ∧ Summable e ∧ (∑' n, e n) = (∑' n, d n) * (∑' n, p n) := by
  intro e
  refine ⟨fun n => Finset.sum_nonneg fun a _ => mul_nonneg (hd _) (hp _), ?_, ?_⟩
  · exact summable_sum_mul_antidiagonal_of_summable_mul
      (Summable.mul_of_nonneg hdSum hpSum hd hp)
  · have hdn : Summable fun n => ‖d n‖ := by simpa only [Real.norm_of_nonneg (hd _)] using hdSum
    have hpn : Summable fun n => ‖p n‖ := by simpa only [Real.norm_of_nonneg (hp _)] using hpSum
    exact (tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm hdn hpn).symm

/-- Absolute coefficient mass controls the normalized logarithm near
a centre whose logarithm and inverse both have summable coefficients. -/
theorem firstSourceLog_envelope_of_coefficientPerturbation
    {A : Type*} [NormedCommRing A] [NormOneClass A] [NormedAlgebra ℂ A]
    [Algebra ℚ A] [IsScalarTower ℚ ℂ A]
    (F₀ I : PowerSeries A) (h₀ : constantCoeff F₀ = 1)
    (hI : F₀ * I = 1) (hIs : Summable (fun n => ‖coeff n I‖))
    (hs : Summable (fun n => ‖firstSourceOrdinaryLogCoefficient F₀ n‖)) :
    ∃ ε > (0 : ℝ), ∀ d : ℕ → ℝ, (∀ n, 0 ≤ d n) → Summable d → (∑' n, d n) ≤ ε →
      ∃ E : ℕ → ℝ, Summable E ∧ ∀ F : PowerSeries A, constantCoeff F = 1 →
        (∀ n, ‖coeff n (F - F₀)‖ ≤ d n) →
        ∀ n, ‖firstSourceOrdinaryLogCoefficient F n‖ ≤ E n := by
  let p (n : ℕ) := ‖coeff n I‖
  let M := ∑' n, p n
  let ε := (2 * (1 + M))⁻¹
  have hp (n : ℕ) : 0 ≤ p n := norm_nonneg _
  have hM : 0 ≤ M := tsum_nonneg hp
  have hε : 0 < ε := by dsimp only [ε]; positivity
  refine ⟨ε,hε,?_⟩
  intro d hd hdSum hsmall
  let e (n : ℕ) := ∑ a ∈ Finset.HasAntidiagonal.antidiagonal n, d a.1 * p a.2
  obtain ⟨he,heSum,heMass⟩ := perturbation_convolution d p hd hp hdSum hIs
  have heSmall : (∑' n, e n) < 1 := by
    change (∑' n, e n) = (∑' n, d n) * M at heMass
    rw [heMass]
    refine (mul_le_mul_of_nonneg_right hsmall hM).trans_lt ?_
    change (2 * (1 + M))⁻¹ * M < 1
    rw [inv_mul_lt_iff₀ (by positivity)]
    linarith
  obtain ⟨B,hB,hEnv⟩ := logCorrection_envelope (A := A) e he heSum heSmall
  refine ⟨fun n => ‖firstSourceOrdinaryLogCoefficient F₀ n‖ + B n, hs.add hB, ?_⟩
  intro F hF hD n
  let H := (F - F₀) * I
  have hbound (k : ℕ) : ‖coeff k H‖ ≤ e k := by
    rw [show H = (F - F₀) * I from rfl, coeff_mul]
    exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun a _ =>
      (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (hD a.1) (hp a.2)))
  rw [ordinaryLog_perturbation F F₀ I hF h₀ hI]
  exact (norm_add_le _ _).trans (add_le_add le_rfl (hEnv H hbound n))

end TiltedIsing.Impl.RG
