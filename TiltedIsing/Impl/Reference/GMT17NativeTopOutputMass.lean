-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17NativeChargedReturnMass
public import TiltedIsing.Impl.Reference.GMT17NativeTopMoment
import all TiltedIsing.Impl.Reference.GMT17NativeTopConnected
import all TiltedIsing.Impl.Reference.GMT17NativeConnectedSeries
import TiltedIsing.Impl.Reference.GMT17PureLocalGradientPhase
import TiltedIsing.Impl.RG.FirstSourcesRepeatedLogarithm
import Mathlib.Tactic

/-! # First spatial moment of the full generated top potential

The charged connected orders are summed after projection and re-lift.
The scalar subtraction in (6.51) has zero mass at every nonempty
external anchor. This estimate keeps all exterior degrees for the
next integration.
-/

public section

namespace TiltedIsing.Impl.Reference.GMT17Native

open TwoBlock TiltedIsing.Impl.RG TiltedIsing.Impl.Grassmann SiteCluster Filter
open scoped ENNReal

/-- The real rooted mass agrees with the extended nonnegative mass
in the anchored connected-order estimate. -/
theorem ofReal_nativeRootedSpatialMass (n : ℕ) (g : Fin (2 * (2 * pairCount n)))
    {R : ℝ} (hR : 0 ≤ R) (V : Algebra (2 * pairCount n)) :
    ENNReal.ofReal (rootedSpatialMass (nativeGeneratorPosition n) g R V) =
      ∑ S : Finset (Fin (2 * (2 * pairCount n))),
        ENNReal.ofReal (if g ∈ S then ‖(monomialBasis (2 * pairCount n)).coord S V‖ *
          R ^ S.card else 0) * nativeSupportMoment n S := by
  unfold rootedSpatialMass
  rw [ENNReal.ofReal_sum_of_nonneg]
  · refine Finset.sum_congr rfl fun S _ => ?_
    by_cases hs : g ∈ S
    · simp only [hs, ite_true, ← mul_assoc, nativeSupportMoment, supportDiameterWeight]
      rw [ENNReal.ofReal_mul (mul_nonneg
        (norm_nonneg ((monomialBasis (2 * pairCount n)).coord S V)) (pow_nonneg hR S.card))]
      congr 4
      ext y
      simp only [Finset.mem_coe, Finset.mem_image]

    · simp [hs]
  · intro S _
    split_ifs
    · exact mul_nonneg (norm_nonneg _) (mul_nonneg (pow_nonneg hR _)
        (supportDiameterWeight_nonneg _ _))
    · exact le_rfl

private theorem rootedSpatialMass_sub_scalar {d : ℕ} {X : Type*} [PseudoMetricSpace X]
    (p : Fin (2 * d) → X) (g : Fin (2 * d)) (R : ℝ) (V : Algebra d) (a : ℂ) :
    rootedSpatialMass p g R (V - algebraMap ℂ (Algebra d) a) =
      rootedSpatialMass p g R V := by
  unfold rootedSpatialMass
  refine Finset.sum_congr rfl fun S _ => ?_
  by_cases hs : g ∈ S
  · have he : S ≠ ∅ := fun h => by simp [h] at hs
    simp only [hs, ite_true, map_sub]
    have hm : algebraMap ℂ (Algebra d) a = a • monomialBasis d ∅ := by
      rw [monomialBasis_empty, Algebra.algebraMap_eq_smul_one]
    rw [hm, map_smul]
    simp [Module.Basis.coord_apply, Module.Basis.repr_self, he]
  · simp [hs]

private theorem rootedSpatialMass_basisTsum_le {d : ℕ} {X : Type*} [PseudoMetricSpace X]
    (p : Fin (2 * d) → X) (g : Fin (2 * d)) {R : ℝ} (hR : 0 ≤ R) (Y : ℕ → Algebra d) :
    ENNReal.ofReal (rootedSpatialMass p g R (basisTsum (monomialBasis d) Y)) ≤
      ∑' k, ENNReal.ofReal (rootedSpatialMass p g R (Y k)) := by
  let w (S : Finset (Fin (2 * d))) :=
    if g ∈ S then R ^ S.card * supportDiameterWeight p S else 0
  have hw (S : Finset (Fin (2 * d))) : 0 ≤ w S := by
    unfold w
    split_ifs
    · exact mul_nonneg (pow_nonneg hR _) (supportDiameterWeight_nonneg _ _)
    · exact le_rfl
  have he (V : Algebra d) : ENNReal.ofReal (rootedSpatialMass p g R V) =
      ∑ S : Finset (Fin (2 * d)), ENNReal.ofReal ‖(monomialBasis d).coord S V‖ *
        ENNReal.ofReal (w S) := by
    rw [rootedSpatialMass, ENNReal.ofReal_sum_of_nonneg]
    · refine Finset.sum_congr rfl fun S _ => ?_
      rw [← ENNReal.ofReal_mul (norm_nonneg _)]
      simp [w, mul_ite]
    · intro S _
      simpa [w, mul_ite] using mul_nonneg (norm_nonneg ((monomialBasis d).coord S V)) (hw S)
  simp only [he, coord_basisTsum]
  refine (Finset.sum_le_sum fun S _ => mul_le_mul' (ofReal_norm_tsum_le _) le_rfl).trans_eq ?_
  simp only [← ENNReal.tsum_mul_right]
  let f (S : Finset (Fin (2 * d))) (k : ℕ) :=
    ENNReal.ofReal ‖(monomialBasis d).coord S (Y k)‖ * ENNReal.ofReal (w S)
  exact (tsum_fintype (f := fun S => ∑' k, f S k)).symm.trans
    (ENNReal.tsum_comm.trans (tsum_congr fun k => tsum_fintype (f := fun S => f S k)))

private theorem nativeLogSum_charged_eq (n j : ℕ) (V : Alg (pairCount n))
    (hsum : ∀ U, Summable fun k => ‖(basis (pairCount n)).coord U
      (nativeLogCoefficient n j V k)‖) :
    nativeChargedInput n (nativeLogSum n j V) =
      basisTsum (monomialBasis (2 * pairCount n))
        (fun k => nativeChargedInput n (nativeLogCoefficient n j V k)) := by
  have he : nativeLogSum n j V =
      basisTsum (basis (pairCount n)) (nativeLogCoefficient n j V) := rfl
  rw [he]
  simpa only [AlgHom.toLinearMap_apply] using
    (map_basisTsum (basis (pairCount n)) (monomialBasis (2 * pairCount n))
      (nativeChargedInput n).toLinearMap (nativeLogCoefficient n j V) hsum)

private theorem topOutput_mass_eq_sum (n : ℕ) (v : ℝ) (R : ℝ)
    (g : Fin (2 * (2 * pairCount n)))
    (hsum : ∀ U, Summable fun k => ‖(basis (pairCount n)).coord U
      (nativeLogCoefficient n 0 (barePotential n v) k)‖) :
    rootedSpatialMass (nativeGeneratorPosition n) g R (nativeChargedInput n (finitePotential n v 1)) =
      rootedSpatialMass (nativeGeneratorPosition n) g R
        (basisTsum (monomialBasis (2 * pairCount n))
          (fun k => nativeChargedInput n (nativeLogCoefficient n 0 (barePotential n v) k))) := by
  let V := barePotential n v
  let F := nativeChargedInput n
  let M := rootedSpatialMass (nativeGeneratorPosition n) g R
  have hbare : scalarPart V = 0 := barePotential_lowCoord n v ∅ (by simp)
  have hstep : finitePotential n v 1 =
      nativeLogSum n 0 V - algebraMap ℂ (Alg (pairCount n)) (scalarPart (nativeLogSum n 0 V)) :=
    (finitePotential_one n v).trans (shellIntegral_connected_of_summable n 0 V hbare hsum).2
  have hl : M (F (finitePotential n v 1)) = M (F (nativeLogSum n 0 V)) := by
    rw [hstep, map_sub, AlgHom.commutes]
    exact rootedSpatialMass_sub_scalar _ g R _ _
  exact hl.trans (congrArg M (nativeLogSum_charged_eq n 0 V hsum))

private theorem topOutput_order_mass_le (n : ℕ) (v : ℝ) {R : ℝ} (hR : 1 ≤ R)
    (g : Fin (2 * (2 * pairCount n))) (k : ℕ) :
    ENNReal.ofReal (rootedSpatialMass (nativeGeneratorPosition n) g R
      (nativeChargedInput n (nativeLogCoefficient n 0 (barePotential n v) k))) ≤
      ∑ S : Finset (Fin (2 * (2 * pairCount n))),
        ENNReal.ofReal (if retainedChargedSlot (genSite g) ∈ S then
          ‖(monomialBasis (2 * pairCount n)).coord S
            (siteLogCoefficient (nativeChargedCovariance n (finiteCovariance n 0 0))
              (nativeChargedInput n (barePotential n v)) k)‖ * (2 * R) ^ S.card else 0) *
          nativeSupportMoment n S := by
  rw [nativeLogCoefficient_eq_charged, ratio_bare, preparedPotential_bare_eq]
  refine (ENNReal.ofReal_le_ofReal (nativeChargedInput_return_mass_le n hR g _)).trans_eq ?_
  exact ofReal_nativeRootedSpatialMass n _ (by positivity) _

private theorem ofReal_geometric_tsum (B : ℝ) (hB : 0 ≤ B) :
    (∑' k : ℕ, ENNReal.ofReal (B * (1 / 2 : ℝ) ^ k)) = ENNReal.ofReal (2 * B) := by
  have hs : Summable (fun k : ℕ => B * (1 / 2 : ℝ) ^ k) :=
    (summable_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)).mul_left _
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun k => by positivity) hs,
    tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
  norm_num only [one_div, inv_inv, show 1 - 1 / 2 = (1 / 2 : ℝ) by norm_num]
  rw [mul_comm B 2]

/-- On a period-independent interval, the actual first generated
potential has a rooted spatial moment with any prescribed fixed
exterior-degree weight. -/
theorem topOutput_charged_mass {R : ℝ} (hR : 1 ≤ R) :
    ∃ B r : ℝ, 0 ≤ B ∧ 0 < r ∧ ∀ v : ℝ, |v| < r → ∀ᶠ n : ℕ in atTop,
      ∀ g : Fin (2 * (2 * pairCount n)),
        rootedSpatialMass (nativeGeneratorPosition n) g R
          (nativeChargedInput n (finitePotential n v 1)) ≤ B * |v| := by
  obtain ⟨B, r₁, hB, hr₁, hmass⟩ := topChargedLog_order_moment_reserve_bound
    (lam := 2 * R) (by linarith)
  obtain ⟨r₀, hr₀, hvac⟩ := topVacuum_ne
  refine ⟨2 * B, min r₀ r₁, by positivity, lt_min hr₀ hr₁, ?_⟩
  intro v hv
  filter_upwards [hvac v (hv.trans_le (min_le_left ..))] with n hn
  intro g
  rw [topOutput_mass_eq_sum n v R g hn.1]
  apply (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp
  refine (rootedSpatialMass_basisTsum_le _ g (by linarith) _).trans ?_
  let a (k : ℕ) := ENNReal.ofReal (rootedSpatialMass (nativeGeneratorPosition n) g R
    (nativeChargedInput n (nativeLogCoefficient n 0 (barePotential n v) k)))
  have h0 : a 0 = 0 := by
    simp [a, nativeLogCoefficient, firstSourceOrdinaryLogCoefficient, rootedSpatialMass]
  change (∑' k, a k) ≤ _
  rw [tsum_eq_zero_add' (f := a) ENNReal.summable, h0, zero_add, mul_assoc]
  refine (ENNReal.tsum_le_tsum (fun k => (topOutput_order_mass_le n v hR g (k + 1)).trans
    (hmass n v (hv.trans_le (min_le_right ..)) k (retainedChargedSlot (genSite g))))).trans_eq ?_
  exact ofReal_geometric_tsum (B * |v|) (by positivity)

end TiltedIsing.Impl.Reference.GMT17Native
