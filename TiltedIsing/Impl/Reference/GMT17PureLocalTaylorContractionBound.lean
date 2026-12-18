-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PureLocalTaylorContractionSupport
import Mathlib.Tactic

/-! # Small activity of the contracted one-vertex term -/

public section

open scoped ENNReal InnerProductSpace

namespace TiltedIsing.Impl.Reference.SiteCluster

open TiltedIsing.Impl.RG TiltedIsing.Impl.Grassmann

variable {d : ℕ}

local notation "G" => Fin (2 * d)

/-- A support-weighted absolute coefficient sum with one pinned generator. -/
@[expose] noncomputable def pinnedWeightedActivity (lam : ℝ) (sw : Finset G → ℝ≥0∞)
    (Y : Algebra d) (g : G) : ℝ≥0∞ :=
  ∑ V : Finset G, ENNReal.ofReal (‖(monomialBasis d).coord V Y‖ *
    (if g ∈ V then lam ^ V.card else 0)) * sw V

private theorem one_scaled_pinned_le (C : Matrix (Fin d) (Fin d) ℂ)
    (u v : Fin d → CorrectGramSpace) (hgram : ∀ i j, C i j = ⟪u i, v j⟫_ℂ)
    {γ : ℝ} (hu : ∀ i, ‖u i‖ ≤ γ) (hv : ∀ j, ‖v j‖ ≤ γ) (S : Finset G)
    (hS : Even S.card) (g : G) (sw : Finset G → ℝ≥0∞)
    (hm : ∀ V S : Finset G, V.Nonempty → V ⊆ S → sw V ≤ sw S)
    {lam ρ : ℝ} (hlam : 1 ≤ lam) (hρ : lam + max 1 γ ≤ ρ) :
    pinnedWeightedActivity lam sw (siteLogCoefficient C (monomialBasis d S) 1) g ≤
      ENNReal.ofReal (ρ ^ S.card) * sw S := by
  classical
  let U : Fin 1 → Finset G := fun _ => S
  have hcard (T : {T : Finset (ForestPair (Fin 1)) // T ∈ wickSpanningTrees}) : T.val = ∅ := by
    have ht := wickSpanningTrees_card T.property
    rw [Fintype.card_fin] at ht
    exact Finset.card_eq_zero.mp (by omega)
  letI : Subsingleton {T : Finset (ForestPair (Fin 1)) // T ∈ wickSpanningTrees} :=
    ⟨fun x y => Subtype.ext ((hcard x).trans (hcard y).symm)⟩
  have htree : (∑ _ : {T : Finset (ForestPair (Fin 1)) // T ∈ wickSpanningTrees}, (1 : ℝ≥0∞)) ≤ 1 := by
    rw [Finset.sum_const, nsmul_eq_mul, mul_one]
    exact_mod_cast (Finset.card_le_one.mpr fun x _ y _ => Subsingleton.elim x y :
      (Finset.univ : Finset {T : Finset (ForestPair (Fin 1)) // T ∈ wickSpanningTrees}).card ≤ 1)
  have hpow (V : Finset G) : (if g ∈ V then lam ^ V.card else 0) =
      if g ∈ V then lam * lam ^ (V.card - 1) else 0 := by
    by_cases hg : g ∈ V
    · rw [ite_eq_left hg, ite_eq_left hg, ← pow_succ']
      congr
      exact (Nat.sub_add_cancel (Finset.card_pos.mpr ⟨g, hg⟩)).symm
    · simp [hg]
  have h := sum_coord_cumulant_tuple_pinned_spatial_le C u v hgram hu hv U (fun _ => hS) g hlam
    le_rfl sw (fun _ _ => 1) hm (fun _ _ _ _ _ => by
      simp [U])
  have hprod : (∏ o, ((if tupleGen U o = g then lam else lam) + max 1 γ)) ≤ ρ ^ S.card := by
    simp only [ite_self, Finset.prod_const, Finset.card_univ, Fintype.card_fin, Fin.sum_univ_one, U]
    exact pow_le_pow_left₀ (by linarith [le_max_left (1 : ℝ) γ]) hρ _
  unfold pinnedWeightedActivity
  simp_rw [hpow]
  have he : gaussianCovarianceJointCumulant C (fun i => diagSub d (monomialBasis d (U i))) =
      siteLogCoefficient C (monomialBasis d S) 1 := by
    simp [siteLogCoefficient, U]
  rw [he, Fin.prod_univ_one] at h
  refine h.trans ?_
  simpa only [U, Finset.univ_eq_empty, Finset.prod_empty, mul_one] using
    (mul_le_mul' (mul_le_mul' (ENNReal.ofReal_le_ofReal hprod) (le_refl (sw S))) htree)

/-- The rooted activity of the contracted part of one even vertex is
suppressed by the inverse square of any covariance dilation that fits
inside the available valence reserve. -/
theorem pinnedWeightedActivity_one_sub_le (C : Matrix (Fin d) (Fin d) ℂ)
    (u v : Fin d → CorrectGramSpace) (hgram : ∀ i j, C i j = ⟪u i, v j⟫_ℂ)
    {γ : ℝ} (hu : ∀ i, ‖u i‖ ≤ γ) (hv : ∀ j, ‖v j‖ ≤ γ)
    {σ lam ρ : ℝ} (hσ : 1 ≤ σ) (hlam : 1 ≤ lam) (hρ : lam + max 1 (σ * γ) ≤ ρ)
    (sw : Finset G → ℝ≥0∞) (hm : ∀ V S : Finset G, V.Nonempty → V ⊆ S → sw V ≤ sw S)
    (S : Finset G) (hS : Even S.card) (g : G) :
    pinnedWeightedActivity lam sw (siteLogCoefficient C (monomialBasis d S) 1 - monomialBasis d S) g ≤
      ENNReal.ofReal (σ ^ 2)⁻¹ * (if g ∈ S then ENNReal.ofReal (ρ ^ S.card) * sw S else 0) := by
  classical
  let C' := (σ : ℂ)^2 • C
  let u' (i : Fin d) := (σ : ℂ) • u i
  let v' (j : Fin d) := (σ : ℂ) • v j
  have hgram' (i j) : C' i j = ⟪u' i, v' j⟫_ℂ := by
    simp [C', u', v', inner_smul_right, hgram i j, pow_two, mul_assoc, mul_add]
  have hu' i : ‖u' i‖ ≤ σ * γ := by
    rw [show ‖u' i‖ = σ * ‖u i‖ by
      change ‖(σ : ℂ) • u i‖ = _
      rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (zero_le_one.trans hσ)]]
    exact mul_le_mul_of_nonneg_left (hu i) (zero_le_one.trans hσ)
  have hv' j : ‖v' j‖ ≤ σ * γ := by
    rw [show ‖v' j‖ = σ * ‖v j‖ by
      change ‖(σ : ℂ) • v j‖ = _
      rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (zero_le_one.trans hσ)]]
    exact mul_le_mul_of_nonneg_left (hv j) (zero_le_one.trans hσ)
  let b := monomialBasis d
  let Y := siteLogCoefficient C (b S) 1 - b S
  let Z := siteLogCoefficient C' (b S) 1
  by_cases hg : g ∈ S
  · rw [ite_eq_left hg]
    refine le_trans ?_ (mul_le_mul' le_rfl (one_scaled_pinned_le C' u' v' hgram' hu' hv' S hS g sw hm hlam hρ))
    unfold pinnedWeightedActivity
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun V _ => ?_
    by_cases hV : b.coord V Y = 0
    · simp [b, Y] at hV
      simp [hV]
    · obtain ⟨_, hgap⟩ := siteLogCoefficient_one_sub_coord_support C u v hgram hu hv S V hS hV
      have hVb : b.coord V (b S) = 0 := by
        have hn : V ≠ S := by intro h; subst V; omega
        simp [b, Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_eq_of_ne hn]
      have hnorm : ‖b.coord V Y‖ ≤ (σ^2)⁻¹ * ‖b.coord V Z‖ := by
        simp only [Y, map_sub, hVb, sub_zero]
        exact norm_siteLogCoefficient_one_coord_le_of_card_gap C hσ S V hgap
      have hp : 0 ≤ (if g ∈ V then lam^V.card else 0) := by
        split_ifs <;> positivity
      change ENNReal.ofReal (‖b.coord V Y‖ * _) * sw V ≤
        ENNReal.ofReal (σ^2)⁻¹ * (ENNReal.ofReal (‖b.coord V Z‖ * _) * sw V)
      rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity : 0 ≤ (σ^2)⁻¹), ← mul_assoc]
      exact mul_le_mul' (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hnorm hp)) le_rfl
  · rw [ite_eq_right hg, mul_zero]
    unfold pinnedWeightedActivity
    apply le_of_eq
    refine Finset.sum_eq_zero fun V _ => ?_
    by_cases hV : b.coord V Y = 0
    · change ENNReal.ofReal (‖b.coord V Y‖ * _) * sw V = 0
      simp [hV]
    · have hsub := (siteLogCoefficient_one_sub_coord_support C u v hgram hu hv S V hS hV).1
      have h : g ∉ V := fun hv => hg (hsub hv)
      simp [h]

private theorem siteLogCoefficient_one_linear (C : Matrix (Fin d) (Fin d) ℂ)
    (b : ℂ) (Y : Algebra d) :
    siteLogCoefficient C (b • Y) 1 = b • siteLogCoefficient C Y 1 := by
  simp [siteLogCoefficient, gaussianCovarianceJointCumulant, gaussianJointCumulant_singleton,
    externalCovarianceFunctional_doubled]

/-- The same loss of two fields bounds the contracted linear map
on an arbitrary even polynomial, with the input pinned at the same
generator as the output. -/
theorem pinnedWeightedActivity_one_sub_sum_le (C : Matrix (Fin d) (Fin d) ℂ)
    (u v : Fin d → CorrectGramSpace) (hgram : ∀ i j, C i j = ⟪u i, v j⟫_ℂ)
    {γ : ℝ} (hu : ∀ i, ‖u i‖ ≤ γ) (hv : ∀ j, ‖v j‖ ≤ γ)
    {σ lam ρ : ℝ} (hσ : 1 ≤ σ) (hlam : 1 ≤ lam) (hρ : lam + max 1 (σ * γ) ≤ ρ)
    (sw : Finset G → ℝ≥0∞) (hm : ∀ V S : Finset G, V.Nonempty → V ⊆ S → sw V ≤ sw S)
    (Y : Algebra d) (he : ∀ S, (monomialBasis d).repr Y S ≠ 0 → Even S.card) (g : G) :
    pinnedWeightedActivity lam sw (siteLogCoefficient C Y 1 - Y) g ≤
      ENNReal.ofReal (σ ^ 2)⁻¹ * pinnedWeightedActivity ρ sw Y g := by
  classical
  let b := monomialBasis d
  let a (S : Finset G) := b.repr Y S
  let Z (S : Finset G) := siteLogCoefficient C (b S) 1 - b S
  have hY : siteLogCoefficient C Y 1 - Y = ∑ S, a S • Z S := by
    conv_lhs => rw [← b.sum_repr Y]
    rw [siteLogCoefficient_one_sum, ← Finset.sum_sub_distrib]
    simp only [siteLogCoefficient_one_linear, smul_sub, a, Z]
  have htriangle : pinnedWeightedActivity lam sw (∑ S, a S • Z S) g ≤
      ∑ S, ENNReal.ofReal ‖a S‖ * pinnedWeightedActivity lam sw (Z S) g := by
    unfold pinnedWeightedActivity
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_le_sum fun V _ => ?_
    let w := if g ∈ V then lam ^ V.card else 0
    have hw : 0 ≤ w := by dsimp only [w]; split_ifs <;> positivity
    change ENNReal.ofReal (‖b.coord V (∑ S, a S • Z S)‖ * w) * sw V ≤ _
    rw [map_sum]
    refine (mul_le_mul' (ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_right (norm_sum_le _ _) hw)) le_rfl).trans ?_
    rw [Finset.sum_mul, ENNReal.ofReal_sum_of_nonneg (fun S _ => mul_nonneg (norm_nonneg _) hw),
      Finset.sum_mul]
    refine Finset.sum_congr rfl (fun S _ => ?_) |>.le
    rw [map_smul, smul_eq_mul, norm_mul, mul_assoc, ENNReal.ofReal_mul (norm_nonneg _), mul_assoc]
  rw [hY]
  apply htriangle.trans
  unfold pinnedWeightedActivity
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun S _ => ?_
  by_cases hS : a S = 0
  · simp [hS, a, b, Module.Basis.coord_apply]
  · refine (mul_le_mul' le_rfl
      (pinnedWeightedActivity_one_sub_le C u v hgram hu hv hσ hlam hρ sw hm S (he S hS) g)).trans ?_
    have hnorm : ‖b.coord S Y‖ = ‖a S‖ := rfl
    rw [hnorm, ENNReal.ofReal_mul (norm_nonneg _)]
    by_cases hg : g ∈ S
    · simp only [hg, ite_true]
      exact le_of_eq (by ac_rfl)
    · simp [hg]

end TiltedIsing.Impl.Reference.SiteCluster
