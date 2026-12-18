-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17NativeChargedReturnMass
import all TiltedIsing.Impl.Reference.GMT17NativeChargedConnected
import TiltedIsing.Impl.Reference.GMT17PureLocalGaussianBridge
import TiltedIsing.Impl.Reference.GMT17PureLocalGradientPhase
import Mathlib.Tactic

/-! # Field rescaling in the native charged moment

The weight of a degree-`k` output under field normalization is the
factor `c ^ (k / 2)` from the same homogeneous input degree.
-/

public section

namespace TiltedIsing.Impl.Reference.GMT17Native

open TwoBlock TiltedIsing.Impl.Grassmann SiteCluster

private theorem coord_nativeChargedInput_rescaleEven (n : ℕ) (c : ℂ) (V : Alg (pairCount n))
    (U : Finset (Fin (2 * (2 * pairCount n)))) :
    (monomialBasis (2 * pairCount n)).coord U (nativeChargedInput n (rescaleEven c V)) =
      c ^ (U.card / 2) * (monomialBasis (2 * pairCount n)).coord U (nativeChargedInput n V) := by
  let b := basis (pairCount n)
  let f := ((monomialBasis (2 * pairCount n)).coord U).comp (nativeChargedInput n).toLinearMap
  change (f.comp (rescaleEven c)) V = (c ^ (U.card / 2) • f) V
  apply LinearMap.congr_fun
  refine b.ext fun S => ?_
  have hx : rescaleEven c (b S) = c ^ (S.card / 2) • b S :=
    Module.Basis.constr_basis b ℂ _ S
  simp only [LinearMap.comp_apply, hx, map_smul, LinearMap.smul_apply]
  by_cases hS : S.card = U.card
  · rw [hS]
  · have hzero : f (b S) = 0 := by
      change (monomialBasis (2 * pairCount n)).coord U (nativeChargedInput n (basis _ S)) = 0
      rw [basis_eq_ιMulti_self, nativeChargedInput, ExteriorAlgebra.map_apply_ιMulti]
      exact coord_ιMulti_eq_zero_of_card_ne _ (Ne.symm hS)
    rw [hzero, smul_zero, smul_zero]

/-- A field factor of norm at most two can be paid from a doubled
input degree weight. The same pinned generator and moment are used. -/
theorem nativeChargedInput_rescale_mass_le (n : ℕ) {R : ℝ} (hR : 0 ≤ R)
    {c : ℂ} (hc : ‖c‖ ≤ 2) (g : Fin (2 * (2 * pairCount n))) (V : Alg (pairCount n)) :
    rootedSpatialMass (nativeGeneratorPosition n) g R (nativeChargedInput n (rescaleEven c V)) ≤
      rootedSpatialMass (nativeGeneratorPosition n) g (2 * R) (nativeChargedInput n V) := by
  unfold rootedSpatialMass
  refine Finset.sum_le_sum fun S _ => ?_
  by_cases hg : g ∈ S
  · simp only [hg, ite_true, coord_nativeChargedInput_rescaleEven, norm_mul, norm_pow, mul_pow]
    have hb : ‖c‖ ^ (S.card / 2) ≤ (2 : ℝ) ^ S.card :=
      (pow_le_pow_left₀ (norm_nonneg _) hc _).trans
        (pow_le_pow_right₀ (by norm_num) (Nat.div_le_self _ _))
    have hw : 0 ≤ R ^ S.card * supportDiameterWeight (nativeGeneratorPosition n) S :=
      mul_nonneg (pow_nonneg hR _) (supportDiameterWeight_nonneg _ _)
    calc
      _ ≤ (2 : ℝ) ^ S.card *
          ‖(monomialBasis (2 * pairCount n)).coord S (nativeChargedInput n V)‖ *
          (R ^ S.card * supportDiameterWeight (nativeGeneratorPosition n) S) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hb (norm_nonneg _)) hw
      _ = _ := by ring
  · simp [hg]

end TiltedIsing.Impl.Reference.GMT17Native
