-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.InfraredTorusImageGramBounds
import Mathlib.Tactic

/-! # Direct-period bases and their Euclidean bounds

The basis in Corollary 5.35 [`cor:infrared-torus`] is an additive basis of the period subgroup,
together with its real linear extension. Bounds below are exactly upper
and lower bounds for the scaled basis matrix; no spectral information
is included in this carrier.
-/

public section
open Classical
namespace TiltedIsing.Impl.RG

/-- An actual basis of the integer period subgroup and its real extension
(Corollary 5.35 [`cor:infrared-torus`]). Both maps are isomorphisms on their whole carriers. -/
structure InfraredTorusPeriodBasis (Γ : AddSubgroup (ℤ × ℤ)) where
  period : (ℤ × ℤ) ≃+ Γ
  linear : (ℝ × ℝ) ≃ₗ[ℝ] (ℝ × ℝ)
  integral : ∀ z : ℤ × ℤ,
    linear (z.1, z.2) = ((((period z).val).1 : ℝ), (((period z).val).2 : ℝ))

/-- The two actual direct periods. -/
@[expose] def InfraredTorusPeriodBasis.first {Γ : AddSubgroup (ℤ × ℤ)}
    (P : InfraredTorusPeriodBasis Γ) : Γ := P.period (1, 0)

@[expose] def InfraredTorusPeriodBasis.second {Γ : AddSubgroup (ℤ × ℤ)}
    (P : InfraredTorusPeriodBasis Γ) : Γ := P.period (0, 1)

/-- Euclidean Cauchy–Schwarz in the coordinate convention of the source. -/
theorem infraredMomentumPairing_abs_le (p q : ℝ × ℝ) :
    |momentumPairing p q| ≤ momentumNorm p * momentumNorm q := by
  have hp := Real.sq_sqrt (by positivity : 0 ≤ p.1 ^ 2 + p.2 ^ 2)
  have hq := Real.sq_sqrt (by positivity : 0 ≤ q.1 ^ 2 + q.2 ^ 2)
  change (momentumNorm p) ^ 2 = _ at hp
  change (momentumNorm q) ^ 2 = _ at hq
  apply (sq_le_sq₀ (abs_nonneg _) (mul_nonneg (momentumNorm_nonneg p)
    (momentumNorm_nonneg q))).mp
  rw [sq_abs, mul_pow, hp, hq]
  dsimp [momentumPairing]
  nlinarith [sq_nonneg (p.1 * q.2 - p.2 * q.1)]

/-- Pairing with an actual direct-period basis separates momenta. -/
theorem InfraredTorusPeriodBasis.pairing_injective {Γ : AddSubgroup (ℤ × ℤ)}
    (P : InfraredTorusPeriodBasis Γ) :
    Function.Injective (fun p : ℝ × ℝ =>
      (momentumPairing p (P.first.val.1, P.first.val.2),
        momentumPairing p (P.second.val.1, P.second.val.2))) := by
  intro p q he
  have he₁ := congrArg Prod.fst he
  have he₂ := congrArg Prod.snd he
  dsimp only at he₁ he₂
  let u := P.linear.symm (p - q)
  have hu : u = u.1 • (1, 0) + u.2 • (0, 1) := by ext <;> simp
  have hlin := congrArg P.linear hu
  rw [map_add, map_smul, map_smul, P.linear.apply_symm_apply] at hlin
  have hfirst : P.linear (1, 0) = ((P.first.val.1 : ℝ), (P.first.val.2 : ℝ)) := by
    simpa [first] using P.integral (1, 0)
  have hsecond : P.linear (0, 1) = ((P.second.val.1 : ℝ), (P.second.val.2 : ℝ)) := by
    simpa [second] using P.integral (0, 1)
  rw [hfirst, hsecond] at hlin
  have hx := congrArg Prod.fst hlin
  have hy := congrArg Prod.snd hlin
  change p.1 - q.1 = u.1 * (P.first.val.1 : ℝ) + u.2 * (P.second.val.1 : ℝ) at hx
  change p.2 - q.2 = u.1 * (P.first.val.2 : ℝ) + u.2 * (P.second.val.2 : ℝ) at hy
  have hzero : (p.1 - q.1) ^ 2 + (p.2 - q.2) ^ 2 = 0 := by
    calc
      _ = u.1 * (momentumPairing p (P.first.val.1, P.first.val.2) -
          momentumPairing q (P.first.val.1, P.first.val.2)) +
        u.2 * (momentumPairing p (P.second.val.1, P.second.val.2) -
          momentumPairing q (P.second.val.1, P.second.val.2)) := by
        dsimp [momentumPairing]
        linear_combination (p.1 - q.1) * hx + (p.2 - q.2) * hy
      _ = 0 := by rw [he₁, he₂]; ring
  apply Prod.ext <;> nlinarith [sq_nonneg (p.1 - q.1), sq_nonneg (p.2 - q.2)]

/-- The source's scaled upper basis bound gives the two pairing bounds
used in the actual reciprocal count. -/
theorem InfraredTorusPeriodBasis.pairing_bound {Γ : AddSubgroup (ℤ × ℤ)}
    (P : InfraredTorusPeriodBasis Γ) (B n : ℝ)
    (hupper : ∀ x, momentumNorm (P.linear x) ≤ B * n * momentumNorm x) :
    ∀ p, |momentumPairing p (P.first.val.1, P.first.val.2)| ≤ B * n * momentumNorm p ∧
      |momentumPairing p (P.second.val.1, P.second.val.2)| ≤ B * n * momentumNorm p := by
  have h₁ := hupper (1, 0)
  have h₂ := hupper (0, 1)
  have he₁ := P.integral (1, 0)
  have he₂ := P.integral (0, 1)
  norm_num only [Int.cast_one, Int.cast_zero] at he₁ he₂
  rw [he₁] at h₁
  rw [he₂] at h₂
  norm_num [momentumNorm] at h₁ h₂
  intro p
  constructor
  · exact (infraredMomentumPairing_abs_le _ _).trans
      ((mul_le_mul_of_nonneg_left h₁ (momentumNorm_nonneg p)).trans_eq (by ring))
  · exact (infraredMomentumPairing_abs_le _ _).trans
      ((mul_le_mul_of_nonneg_left h₂ (momentumNorm_nonneg p)).trans_eq (by ring))

/-- A nonzero integer point has Euclidean radius at least one. -/
theorem infraredIntegerRadius_one_le (z : ℤ × ℤ) (hz : z ≠ 0) :
    1 ≤ momentumNorm (z.1, z.2) := by
  have hcoord : z.1 ≠ 0 ∨ z.2 ≠ 0 := by
    by_contra h
    push Not at h
    exact hz (Prod.ext h.1 h.2)
  have ha {a : ℤ} (h : a ≠ 0) : (1 : ℝ) ≤ |(a : ℝ)| := by
    have hi : (1 : ℤ) ≤ |a| := by
      have hp : 0 < |a| := abs_pos.mpr h
      omega
    exact_mod_cast hi
  have hm := momentumProductNorm_le ((z.1 : ℝ), (z.2 : ℝ))
  rcases hcoord with h | h
  · exact (ha h).trans ((le_max_left _ _).trans hm)
  · exact (ha h).trans ((le_max_right _ _).trans hm)

/-- The lower scaled basis bound supplies actual period separation.
Together with the counting result this derives the normalized grid mass.
-/
theorem InfraredTorusPeriodBasis.separation {Γ : AddSubgroup (ℤ × ℤ)}
    (P : InfraredTorusPeriodBasis Γ) (b n : ℝ) (hb : 0 ≤ b) (hn : 0 ≤ n)
    (hlower : ∀ x, b * n * momentumNorm x ≤ momentumNorm (P.linear x)) :
    ∀ γ : Γ, γ.val ≠ 0 → b * n ≤ momentumNorm (γ.val.1, γ.val.2) := by
  intro γ hγ
  let z := P.period.symm γ
  have hz : z ≠ 0 := by
    intro h
    have hh : γ = 0 := by rw [← P.period.apply_symm_apply γ]; change P.period z = 0; simp [h]
    exact hγ (congrArg Subtype.val hh)
  have h := hlower ((z.1 : ℝ), (z.2 : ℝ))
  rw [P.integral z] at h
  have he : P.period z = γ := P.period.apply_symm_apply γ
  rw [he] at h
  exact (le_mul_of_one_le_right (mul_nonneg hb hn) (infraredIntegerRadius_one_le z hz)).trans h

end TiltedIsing.Impl.RG
