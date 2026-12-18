-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17NativePlaneTopTreeMoment
public import TiltedIsing.Impl.Reference.GMT17NativePlaneTopDatumReindex
import all TiltedIsing.Impl.Reference.GMT17NativePlaneTopBareMass
import Mathlib.Tactic

/-! # From a Wick datum to the positive plane tree mass

After the connected Pfaffian has been estimated, the bare input
normalization stays in the vertex activities. All range phases and
the external shuffle are unit factors. The remaining rooted weights
are bounded by the moment of the full support union.
-/

@[expose] public section

namespace TiltedIsing.Impl.Reference.GMT17Native

open Classical TiltedIsing.Impl.RG
open scoped ENNReal

/-- Support of all fields in a single insertion of a Wick datum. -/
noncomputable def planeTopDatumSupport {s m : ℕ} (D : PlaneWickDatum s m)
    (w : Fin (2 * (m + 1)) → Leg) (i : Fin s) : Finset Leg :=
  Finset.univ.image fun j : Fin (2 * (D.degree i + 1)) => planeDatumLeg D w ⟨i, j⟩

private theorem planeTopDatum_external_mem_union {s m : ℕ} (D : PlaneWickDatum s m)
    (w : Fin (2 * (m + 1)) → Leg) (j : Fin (2 * (m + 1))) :
    w j ∈ Finset.univ.biUnion (planeTopDatumSupport D w) := by
  refine Finset.mem_biUnion.mpr ⟨(D.external j).1, Finset.mem_univ _, ?_⟩
  refine Finset.mem_image.mpr ⟨(D.external j).2, Finset.mem_univ _, ?_⟩
  exact planeDatumLeg_external D w j

/-- The quadratic probe spends at most the moment of the union,
including the contracted sites. -/
theorem planeTopKineticWeight_norm_le_support {s : ℕ} (r : Position) (D : PlaneWickDatum s 0) :
    ‖planeTopKineticWeight r‖ ≤
      planeTopSupportMoment (Finset.univ.biUnion (planeTopDatumSupport D (planeTopKineticProbe r))) := by
  let U := Finset.univ.biUnion (planeTopDatumSupport D (planeTopKineticProbe r))
  let p : Leg → ℝ × ℝ := realPosition ∘ Prod.fst
  have h0 : realPosition 0 ∈ U.image p :=
    Finset.mem_image.mpr ⟨(0, 0), planeTopDatum_external_mem_union D (planeTopKineticProbe r) 0, rfl⟩
  have h1 : realPosition (-r) ∈ U.image p :=
    Finset.mem_image.mpr ⟨(-r, 0), planeTopDatum_external_mem_union D (planeTopKineticProbe r) 1, rfl⟩
  have hdist := Metric.dist_le_diam_of_mem (Finset.finite_toSet _).isBounded
    (SetLike.mem_coe.mpr h0) (SetLike.mem_coe.mpr h1)
  have hnorm : ‖planeTopKineticWeight r‖ ≤ dist (realPosition 0) (realPosition (-r)) := by
    have hd : dist (realPosition 0) (realPosition (-r)) = ‖realPosition r‖ := by
      have hd := planeTopDist_eq ((0, 0) : Leg) (-r, 0)
      simpa only [Prod.fst, zero_sub, neg_neg] using hd
    rw [planeTopKineticWeight, norm_mul, norm_fermiPhase_eq_one, mul_one,
      Complex.norm_intCast, hd, realPosition, Prod.norm_def, Real.norm_eq_abs]
    exact le_max_left _ _
  exact hnorm.trans (hdist.trans (by unfold planeTopSupportMoment; dsimp only [U, p]; linarith))

/-- The quartic weight is unit modulus, so it fits the same support
moment as the kinetic probe. -/
theorem planeTopQuarticWeight_norm_le_support {s : ℕ} (x : PlaneTopQuarticProbe)
    (D : PlaneWickDatum s 1) :
    ‖planeTopQuarticWeight x‖ ≤
      planeTopSupportMoment (Finset.univ.biUnion (planeTopDatumSupport D (planeTopQuarticProbe x))) := by
  have h : ‖(((Equiv.Perm.sign x.2 : ℤ) : ℂ))‖ = 1 := by
    rcases Int.units_eq_one_or (Equiv.Perm.sign x.2) with h | h <;> simp [h]
  simp only [planeTopQuarticWeight, norm_mul, norm_prod, norm_fermiPhase_eq_one,
    Finset.prod_const_one, mul_one, h, planeTopSupportMoment]
  exact le_add_of_nonneg_right Metric.diam_nonneg

/-- The perturbative factorial and the norms of the ordered bare
vertices bound the algebraic factors of the rooted datum. -/
theorem planeTopWeightedWickDatum_norm_le {ι : Type*} {s m : ℕ}
    (a : ℝ) (leg : ι → Fin (2 * (m + 1)) → Leg) (weight : ι → ℂ)
    (x : ι) (D : PlaneWickDatum (s + 1) m) :
    ‖planeTopWeightedWickDatum a leg weight s (x, D)‖ ≤
      ((s + 1).factorial : ℝ)⁻¹ * ‖weight x‖ *
        ‖planeConnectedPfaffian (planeCovariance 0 0) D (leg x)‖ *
        ∏ i, ‖planeBare a (D.degree i) (fun j => planeDatumLeg D (leg x) ⟨i, j⟩)‖ := by
  rw [planeTopWeightedWickDatum, planeRatio_bare, planePrepared_bare]
  unfold planeWickTerm
  split_ifs
  · simp only [mul_zero, norm_zero]
    positivity
  · have hsign : ‖planeExternalSign D‖ = 1 := by
      unfold planeExternalSign
      simp
    have hf : (((2 * (m + 1)).factorial : ℝ))⁻¹ ≤ 1 := by
      apply inv_le_one_of_one_le₀
      exact_mod_cast Nat.succ_le_iff.mpr (Nat.factorial_pos _)
    simp only [norm_mul, norm_inv, norm_prod, Complex.norm_natCast, norm_fermiPhase_eq_one,
      inv_one, Finset.prod_const_one, hsign, mul_one]
    calc
      _ ≤ ‖weight x‖ * ((s + 1).factorial : ℝ)⁻¹ *
          (1 * ‖planeConnectedPfaffian (planeCovariance 0 0) D (leg x)‖ *
            ∏ i, ‖planeBare a (D.degree i) (fun j => planeDatumLeg D (leg x) ⟨i, j⟩)‖) := by
        gcongr
      _ = _ := by ring

/-- The actual weighted datum is bounded by the product of its
ordered bare vertex activities and its positive support-tree sum. -/
theorem planeTopWeightedWickDatum_tree_bound_of_moment :
    ∃ R : ℝ, 1 ≤ R ∧ ∃ M : Position → ℝ, Summable M ∧ (∀ r, 0 ≤ M r) ∧
      ∀ {ι : Type} {s m : ℕ} (a : ℝ) (leg : ι → Fin (2 * (m + 1)) → Leg)
        (weight : ι → ℂ) (x : ι) (D : PlaneWickDatum (s + 1) m),
        let S := planeTopDatumSupport D (leg x)
        ‖weight x‖ ≤ planeTopSupportMoment (Finset.univ.biUnion S) →
        ENNReal.ofReal ‖planeTopWeightedWickDatum a leg weight s (x, D)‖ ≤
          ((s + 1).factorial : ℝ≥0∞)⁻¹ *
            (∏ i, ENNReal.ofReal (R ^ (2 * (D.degree i + 1)) * planeTopSupportMoment (S i) *
              ‖planeBare a (D.degree i) (fun j => planeDatumLeg D (leg x) ⟨i, j⟩)‖)) *
            ∑ T : {T : Finset (ForestPair (Fin (s + 1))) // T ∈ wickSpanningTrees},
              ∏ j : Fin s, firstTreeSupportEdge
                (fun x y => ENNReal.ofReal (M (x.1 - y.1) + M (y.1 - x.1)))
                (S (firstTreeLabelledParent T j)) (S j.succ) := by
  obtain ⟨R, hR, M, hM, hM₀, ht⟩ := planeTopConnectedPfaffian_weighted_tree_bound
  refine ⟨R, hR, M, hM, hM₀, ?_⟩
  intro ι s m a leg weight x D S hweight
  by_cases h : planeWickTerm (planeCovariance 0 0) planeBareUnit (leg x) D = 0
  · simp only [planeTopWeightedWickDatum, planeTopWickTerm_factor, h, mul_zero,
      norm_zero, ENNReal.ofReal_zero, zero_le]
  let W (i : Fin (s + 1)) := ‖planeBare a (D.degree i)
    (fun j => planeDatumLeg D (leg x) ⟨i, j⟩)‖
  let p := ENNReal.ofReal ‖planeConnectedPfaffian (planeCovariance 0 0) D (leg x)‖
  let q := ENNReal.ofReal (planeTopSupportMoment (Finset.univ.biUnion S))
  have hR₀ : 0 ≤ R := zero_le_one.trans hR
  have hs (i) : 0 ≤ planeTopSupportMoment (S i) := by unfold planeTopSupportMoment; positivity
  have hRprod : ENNReal.ofReal (R ^ Fintype.card (PlaneSlot D.degree)) =
      ∏ i, ENNReal.ofReal (R ^ (2 * (D.degree i + 1))) := by
    rw [← ENNReal.ofReal_prod_of_nonneg (fun i _ => pow_nonneg hR₀ _),
      Finset.prod_pow_eq_pow_sum, Fintype.card_sigma]
    simp only [Fintype.card_fin]
  have hfactor : ENNReal.ofReal ‖planeTopWeightedWickDatum a leg weight s (x, D)‖ ≤
      (((s + 1).factorial : ℝ≥0∞)⁻¹) * (p * q) *
        ∏ i, ENNReal.ofReal (W i) := by
    have hb := ENNReal.ofReal_le_ofReal (planeTopWeightedWickDatum_norm_le a leg weight x D)
    refine hb.trans ?_
    rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity),
      ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_inv_of_pos (by positivity),
      ENNReal.ofReal_natCast, ENNReal.ofReal_prod_of_nonneg (fun _ _ => norm_nonneg _)]
    dsimp only [p, q, W]
    rw [mul_assoc (((s + 1).factorial : ℝ≥0∞)⁻¹), mul_comm (ENNReal.ofReal ‖weight x‖)]
    exact mul_le_mul' (mul_le_mul' le_rfl (mul_le_mul' le_rfl (ENNReal.ofReal_le_ofReal hweight))) le_rfl
  refine hfactor.trans ?_
  have htree := ht D (leg x) h
  change p * q ≤ _ at htree
  refine (mul_le_mul' (mul_le_mul' le_rfl htree) le_rfl).trans_eq ?_
  rw [hRprod]
  have hsW (i : Fin (s + 1)) :
      ENNReal.ofReal (R ^ (2 * (D.degree i + 1)) * planeTopSupportMoment (S i) * W i) =
        ENNReal.ofReal (R ^ (2 * (D.degree i + 1))) * ENNReal.ofReal (planeTopSupportMoment (S i)) *
          ENNReal.ofReal (W i) := by
    rw [ENNReal.ofReal_mul (mul_nonneg (pow_nonneg hR₀ _) (hs i)),
      ENNReal.ofReal_mul (pow_nonneg hR₀ _)]
  change _ = (((s + 1).factorial : ℝ≥0∞)⁻¹ *
    ∏ i, ENNReal.ofReal (R ^ (2 * (D.degree i + 1)) * planeTopSupportMoment (S i) * W i)) * _
  simp only [hsW, Finset.prod_mul_distrib]
  ac_rfl

end TiltedIsing.Impl.Reference.GMT17Native
