-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PureLocalTaylorJetCarry
import TiltedIsing.Impl.RG.JetKernelCarry
import Mathlib.Tactic

/-! # Valence reserve under dyadic transport

The connected BBF estimate measures its output at a smaller valence
base. Field scaling restores the input base at the next shell. This
estimate is for transport of the nonlinear terms, without requiring
that the interaction already satisfies the Taylor support condition.
-/

public section

open scoped ENNReal

namespace TiltedIsing.Impl.Reference.SiteCluster

open TiltedIsing.Impl.Grassmann TiltedIsing.Impl.RG

/-- The dyadic valence comparison for a single coefficient. The
factor four comes from the change in the inverse scale-one area. -/
theorem rootedJetActivity_halve_valence_factor_le (s : ℝ) (hs : 0 < s)
    (c : ℂ) (hc : ‖c‖ ≤ 96 / 95) (ρ : ℝ) (hρ : 0 ≤ ρ) (n m : ℕ) :
    ‖c ^ (n / 2)‖ * ((s / 2) ^ ((n : ℝ) / 2 - 2) * (s / 2) ^ m) * ρ ^ n ≤
      4 * (s ^ ((n : ℝ) / 2 - 2) * s ^ m) * (7 * ρ / 8) ^ n := by
  let q : ℝ := 96 / 95
  have hq : 1 ≤ q := by norm_num [q]
  have hc' : ‖c ^ (n / 2)‖ ≤ q ^ n := by
    rw [norm_pow]
    exact (pow_le_pow_left₀ (norm_nonneg _) hc _).trans
      (pow_le_pow_right₀ hq (Nat.div_le_self _ _))
  have hbase : q * (1 / 2 : ℝ) ^ (1 / (2 : ℝ)) ≤ 7 / 8 := by
    rw [← Real.sqrt_eq_rpow]
    apply (le_of_pow_le_pow_left₀ two_ne_zero (by norm_num : (0 : ℝ) ≤ 7 / 8))
    rw [mul_pow, Real.sq_sqrt (by norm_num)]
    norm_num [q]
  have hpow : q ^ n * (1 / 2 : ℝ) ^ ((n : ℝ) / 2) * ρ ^ n ≤ (7 * ρ / 8) ^ n := by
    rw [show (n : ℝ) / 2 = (1 / 2 : ℝ) * n by ring,
      Real.rpow_mul_natCast (by norm_num : (0 : ℝ) ≤ 1 / 2), ← mul_pow, ← mul_pow]
    exact pow_le_pow_left₀ (by positivity) (by
      calc
        _ ≤ (7 / 8 : ℝ) * ρ := mul_le_mul_of_nonneg_right hbase hρ
        _ = _ := by ring) _
  have hsdiv : (s / 2) ^ ((n : ℝ) / 2 - 2) =
      4 * (1 / 2 : ℝ) ^ ((n : ℝ) / 2) * s ^ ((n : ℝ) / 2 - 2) := by
    rw [show s / 2 = (1 / 2 : ℝ) * s by ring, Real.mul_rpow (by norm_num) hs.le,
      Real.rpow_sub (by norm_num : (0 : ℝ) < 1 / 2), Real.rpow_two]
    ring
  have hder : (s / 2) ^ m ≤ s ^ m :=
    pow_le_pow_left₀ (by positivity) (div_le_self hs.le (by norm_num)) _
  calc
    _ ≤ q ^ n * ((s / 2) ^ ((n : ℝ) / 2 - 2) * s ^ m) * ρ ^ n :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul hc' (mul_le_mul_of_nonneg_left hder (by positivity))
          (by positivity) (by positivity)) (by positivity)
    _ = 4 * (s ^ ((n : ℝ) / 2 - 2) * s ^ m) *
        (q ^ n * (1 / 2 : ℝ) ^ ((n : ℝ) / 2) * ρ ^ n) := by rw [hsdiv]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hpow (by positivity)

/-- At the next scale a polynomial bounded at valence base (7ρ/8)
is bounded at base (ρ), with a factor four from the dimensionless area
normalization. The spatial weights may decrease and the ratio may vary
in the near-unit disc. -/
theorem rootedJetActivity_halve_valence_le {d : ℕ} {s : ℝ} (hs : 0 < s)
    (ζ : ℂ) (hζ : ‖ζ - 1‖ ≤ 1 / 96) {ρ : ℝ} (hρ : 0 ≤ ρ)
    (order : Fin (2 * d) → ℕ) (w w' : Finset (Fin (2 * d)) → ℝ≥0∞)
    (hw : ∀ S, w' S ≤ w S) (Y : Algebra d) (g : Fin (2 * d)) :
    rootedJetActivity (s / 2) order (fun S => ENNReal.ofReal (ρ ^ S.card) * w' S)
        (siteRescaleEven ζ⁻¹ Y) g ≤
      4 * rootedJetActivity s order (fun S => ENNReal.ofReal ((7 * ρ / 8) ^ S.card) * w S) Y g := by
  classical
  have hrepr (S : Finset (Fin (2 * d))) :
      (monomialBasis d).coord S (siteRescaleEven ζ⁻¹ Y) =
        (ζ⁻¹) ^ (S.card / 2) * (monomialBasis d).coord S Y := by
    have h : ((monomialBasis d).coord S).comp (siteRescaleEven ζ⁻¹) =
        (ζ⁻¹) ^ (S.card / 2) • (monomialBasis d).coord S := by
      apply (monomialBasis d).ext
      intro T
      simp only [LinearMap.comp_apply, siteRescaleEven, Module.Basis.constr_basis,
        LinearMap.smul_apply, map_smul, Module.Basis.coord_apply, Module.Basis.repr_self,
        smul_eq_mul, Finsupp.single_apply]
      split_ifs with hST <;> simp [hST]
    exact LinearMap.congr_fun h Y
  unfold rootedJetActivity
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun S _ => ?_
  rw [← Module.Basis.coord_apply, hrepr, norm_mul]
  let n := S.card
  let m := ∑ x ∈ S, order x
  let B := ‖(monomialBasis d).coord S Y‖
  have hfactor := mul_le_mul_of_nonneg_left
    (rootedJetActivity_halve_valence_factor_le s hs ζ⁻¹ (jetCarry_inverse_norm_le ζ hζ) ρ hρ n m)
    (norm_nonneg ((monomialBasis d).coord S Y))
  let X := ‖ζ⁻¹ ^ (n / 2)‖ * B * ((s / 2) ^ ((n : ℝ) / 2 - 2) * (s / 2)^m)
  let Z := B * (s ^ ((n : ℝ) / 2 - 2) * s^m)
  have hX : 0 ≤ X := by dsimp [X, B]; positivity
  have hZ : 0 ≤ Z := by dsimp [Z, B]; positivity
  have hcoef : X * ρ^n ≤ 4 * (Z * (7 * ρ / 8)^n) := by
    dsimp only [X, Z]
    convert hfactor using 1 <;> ring
  rw [← Module.Basis.coord_apply]
  change ENNReal.ofReal X * (ENNReal.ofReal (ρ ^ n) * w' S) ≤
    4 * (ENNReal.ofReal Z * (ENNReal.ofReal ((7 * ρ / 8) ^ n) * w S))
  calc
    _ = ENNReal.ofReal (X * ρ^n) * w' S := by rw [ENNReal.ofReal_mul hX, mul_assoc]
    _ ≤ ENNReal.ofReal (4 * (Z * (7 * ρ / 8)^n)) * w S :=
      mul_le_mul' (ENNReal.ofReal_le_ofReal hcoef) (hw S)
    _ = _ := by
      rw [ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 4), ENNReal.ofReal_mul hZ]
      simp only [ENNReal.ofReal_ofNat, mul_assoc]

end TiltedIsing.Impl.Reference.SiteCluster

namespace TiltedIsing.Impl.Reference.GMT20Parameters

open TiltedIsing.Impl.RG TiltedIsing.Impl.Grassmann SiteCluster

/-- The diameter activity of the unmodified nonlinear terms gains its
valence reserve from the dyadic scale change. -/
theorem taylorJetDiameterPhysicalActivity_halve_valence_le {L : ℝ} (hL : 0 < L) (N k : ℕ)
    {κ ρ : ℝ} (hκ : 0 ≤ κ) (hρ : 0 ≤ ρ) (ζ : ℂ) (hζ : ‖ζ - 1‖ ≤ 1 / 96)
    (Y : Algebra (taylorJetDim N)) (g : Fin (2 * taylorJetDim N)) :
    taylorJetDiameterPhysicalActivity L N (k+1) κ ρ (siteRescaleEven ζ⁻¹ Y) g ≤
      4 * taylorJetDiameterPhysicalActivity L N k κ (7 * ρ / 8) Y g := by
  unfold taylorJetDiameterPhysicalActivity
  rw [show (((2 : ℝ)^(k+1))⁻¹) = (((2 : ℝ)^k)⁻¹) / 2 by rw [pow_succ, mul_inv, div_eq_mul_inv]]
  exact rootedJetActivity_halve_valence_le (by positivity) ζ hζ hρ _ _ _
    (taylorJetDiameterWeight_succ_le hL N k hκ) Y g

end TiltedIsing.Impl.Reference.GMT20Parameters
