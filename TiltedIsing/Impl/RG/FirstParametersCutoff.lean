-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.FirstParametersProfile
import Mathlib.Tactic

/-! # Actual cutoffs for the compiled parameter profile

Nonvacuity at every sufficiently small positive radius, §5.3 [`sec:first-integration`].
The cutoff and the external envelopes use the very same Gevrey profile.
-/

@[expose] public section
open scoped ContDiff
namespace TiltedIsing.Impl.RG
noncomputable section

/-- Translated, rescaled copy of the compiled external profile. -/
def firstParametersBump (d : ℝ) (r : ℝ × ℝ) : ℝ × ℝ → ℝ :=
  fun k => infraredExternalCutoffProfile ((d⁻¹ : ℝ) • (k - r))

lemma firstParametersBump_eq (d : ℝ) (r : ℝ × ℝ) :
    firstParametersBump d r = infraredExternalCutoffProfile ∘ ((d⁻¹ : ℝ) • (ContinuousLinearMap.id ℝ (ℝ × ℝ))) ∘ (fun k => k + (-r)) := by
  funext k; simp [firstParametersBump, sub_eq_add_neg]

lemma firstParametersBump_contDiff (d : ℝ) (r : ℝ × ℝ) : ContDiff ℝ ∞ (firstParametersBump d r) := by
  have := infraredExternalCutoffProfile_contDiff
  unfold firstParametersBump
  exact this.comp (by fun_prop)

lemma firstParametersBump_nonneg (d : ℝ) (r : ℝ × ℝ) (k) : 0 ≤ firstParametersBump d r k := Real.smoothTransition.nonneg _
lemma firstParametersBump_le_one (d : ℝ) (r : ℝ × ℝ) (k) : firstParametersBump d r k ≤ 1 := Real.smoothTransition.le_one _

lemma firstParameters_momentumScale (d : ℝ) (hd : 0 < d) (q : ℝ × ℝ) :
    momentumNorm ((d⁻¹ : ℝ) • q) = momentumNorm q / d := by
  have := momentumNorm_div q d hd
  have e : ((d⁻¹ : ℝ) • q) = (q.1 / d, q.2 / d) := by ext <;> simp [div_eq_inv_mul]
  rw [e, this]

lemma firstParametersBump_zero (d : ℝ) (hd : 0 < d) (r k : ℝ × ℝ) (h : 2 * d ≤ momentumNorm (k - r)) :
    firstParametersBump d r k = 0 := by
  apply infraredExternalCutoffProfile_zero
  rw [firstParameters_momentumScale d hd, le_div_iff₀ hd]; linarith

lemma firstParametersBump_one (d : ℝ) (hd : 0 < d) (r k : ℝ × ℝ) (h : momentumNorm (k - r) ≤ d) :
    firstParametersBump d r k = 1 := by
  apply infraredExternalCutoffProfile_one
  apply (infraredExternal_productNorm_le_momentumNorm _).trans
  rw [firstParameters_momentumScale d hd, div_le_iff₀ hd]
  simpa only [one_mul] using h

lemma firstParametersBump_gevrey (d : ℝ) (hd : 0 < d) (r : ℝ × ℝ) :
    ∃ A R : ℝ, 0 < A ∧ 0 < R ∧ ∀ m k, ‖iteratedFDeriv ℝ m (firstParametersBump d r) k‖ ≤ A * R ^ m * (Nat.factorial m : ℝ) ^ 2 * (d⁻¹) ^ m := by
  obtain ⟨hs, A, R, hA, hR, hjet⟩ := infraredExternalCutoffProfile_gevreyTwo
  refine ⟨A, R, hA, hR, fun m k => ?_⟩
  set L : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) := (d⁻¹ : ℝ) • (ContinuousLinearMap.id ℝ (ℝ × ℝ)) with hL
  have hLn : ‖L‖ ≤ d⁻¹ := by
    calc ‖L‖ ≤ ‖(d⁻¹ : ℝ)‖ * ‖ContinuousLinearMap.id ℝ (ℝ × ℝ)‖ := ContinuousLinearMap.opNorm_smul_le _ _
      _ ≤ d⁻¹ * 1 := by
        apply mul_le_mul _ ContinuousLinearMap.norm_id_le (norm_nonneg _) (by positivity)
        rw [Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hd)]
      _ = d⁻¹ := mul_one _
  have h1 : firstParametersBump d r = fun z => (infraredExternalCutoffProfile ∘ L) (z + (-r)) := by
    funext z; simp [firstParametersBump, hL, sub_eq_add_neg]
  rw [h1, iteratedFDeriv_comp_add_right]
  rw [ContinuousLinearMap.iteratedFDeriv_comp_right L hs (k + -r) (by exact_mod_cast (le_top : (m : ℕ∞) ≤ ⊤))]
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
  have hp : (∏ _i : Fin m, ‖L‖) ≤ (d⁻¹) ^ m := by
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    exact pow_le_pow_left₀ (norm_nonneg _) hLn m
  calc ‖iteratedFDeriv ℝ m infraredExternalCutoffProfile (L (k + -r))‖ * ∏ _i : Fin m, ‖L‖
      ≤ (A * R ^ m * (Nat.factorial m : ℝ) ^ 2) * (d⁻¹) ^ m := by
        apply mul_le_mul (hjet m _) hp (by positivity) (by positivity)
    _ = _ := rfl

/-- Disjointness of the two translated profiles at a sufficiently small radius. -/
theorem firstParameters_profileSeparation (w : LiquidHoneycombWeights)
    (d : ℝ) (hsmall : d ≤ liquidRootAngle₁ w/4) (k : ℝ × ℝ)
    (h : momentumNorm (k-liquidRootPlus w) < 2*d) :
    2*d ≤ momentumNorm (k-liquidRootMinus w) := by
  by_contra hn
  have hminus : momentumNorm (k-liquidRootMinus w) < 2*d := lt_of_not_ge hn
  have hp := (momentumProductNorm_le _).trans_lt h
  have hm := (momentumProductNorm_le _).trans_lt hminus
  have hdist : ‖liquidRootPlus w-liquidRootMinus w‖ < 4*d := by
    calc
      _ = ‖(k-liquidRootMinus w)-(k-liquidRootPlus w)‖ := by congr 1; abel
      _ ≤ ‖k-liquidRootMinus w‖+‖k-liquidRootPlus w‖ := norm_sub_le _ _
      _ < 4*d := by linarith
  have hθ := (liquidRootAngles_mem_Ioo w).1.1
  have hx : |(liquidRootPlus w-liquidRootMinus w).1| ≤
      ‖liquidRootPlus w-liquidRootMinus w‖ := by
    rw [Prod.norm_def]
    exact (Real.norm_eq_abs _ ▸ le_max_left _ _)
  have he : (liquidRootPlus w-liquidRootMinus w).1 = 2*liquidRootAngle₁ w := by
    simp [liquidRootPlus,liquidRootMinus]; ring
  rw [he,abs_of_pos (by positivity)] at hx
  linarith

theorem firstParameters_profileSeparation_reverse (w : LiquidHoneycombWeights)
    (d : ℝ) (hsmall : d ≤ liquidRootAngle₁ w/4) (k : ℝ × ℝ)
    (h : momentumNorm (k-liquidRootMinus w) < 2*d) :
    2*d ≤ momentumNorm (k-liquidRootPlus w) := by
  by_contra hn
  have hh := firstParameters_profileSeparation w d hsmall k (lt_of_not_ge hn)
  linarith

/-- Actual cutoff with the compiled sup-norm plateau profile, at every
sufficiently small prescribed radius and for every liquid slope. -/
def firstParametersCutoff (w : LiquidHoneycombWeights)
    (d : ℝ) (hd : 0 < d) (hsmall : d ≤ liquidRootAngle₁ w/4) : FirstIntegrationCutoff where
  weights := w
  d := ⟨d, hd⟩
  chi := fun k => firstParametersBump d (liquidRootPlus w) k + firstParametersBump d (liquidRootMinus w) k
  chi_smooth := (firstParametersBump_contDiff _ _).add (firstParametersBump_contDiff _ _)
  chi_range := by
    intro k
    refine ⟨add_nonneg (firstParametersBump_nonneg _ _ _) (firstParametersBump_nonneg _ _ _), ?_⟩
    by_cases hp : 2 * d ≤ momentumNorm (k - liquidRootPlus w)
    · rw [firstParametersBump_zero _ hd _ _ hp, zero_add]; exact firstParametersBump_le_one _ _ _
    · push_neg at hp
      rw [firstParametersBump_zero _ hd _ _ (firstParameters_profileSeparation w d hsmall k hp), add_zero]; exact firstParametersBump_le_one _ _ _
  chi_support := by
    intro k hk
    by_contra hcon
    push_neg at hcon
    apply hk
    rw [firstParametersBump_zero _ hd _ _ hcon.1.le, firstParametersBump_zero _ hd _ _ hcon.2.le]; simp
  chi_one := by
    intro k hk
    rcases hk with hk | hk
    · have hd := hd
      rw [firstParametersBump_one _ hd _ _ hk.le, firstParametersBump_zero _ hd _ _ (firstParameters_profileSeparation w d hsmall k (by linarith))]; simp
    · have hd := hd
      rw [firstParametersBump_one _ hd _ _ hk.le, firstParametersBump_zero _ hd _ _ (firstParameters_profileSeparation_reverse w d hsmall k (by linarith))]; simp
  chi_gevrey_two := by
    obtain ⟨A1, R1, hA1, hR1, h1⟩ := firstParametersBump_gevrey d hd (liquidRootPlus w)
    obtain ⟨A2, R2, hA2, hR2, h2⟩ := firstParametersBump_gevrey d hd (liquidRootMinus w)
    refine ⟨A1 + A2 + R1 + R2 + 1, by positivity, fun m k => ?_⟩
    have hm : ((m : ℕ) : WithTop ℕ∞) ≤ ∞ := by exact_mod_cast (le_top : (m : ℕ∞) ≤ ⊤)
    have hsum : iteratedFDeriv ℝ m (fun k => firstParametersBump d (liquidRootPlus w) k + firstParametersBump d (liquidRootMinus w) k) k =
        iteratedFDeriv ℝ m (firstParametersBump d (liquidRootPlus w)) k + iteratedFDeriv ℝ m (firstParametersBump d (liquidRootMinus w)) k :=
      iteratedFDeriv_add_apply ((firstParametersBump_contDiff _ _).of_le hm).contDiffAt ((firstParametersBump_contDiff _ _).of_le hm).contDiffAt
    show ‖iteratedFDeriv ℝ m (fun k => firstParametersBump d (liquidRootPlus w) k + firstParametersBump d (liquidRootMinus w) k) k‖ ≤ _
    rw [hsum]
    refine (norm_add_le _ _).trans ?_
    have e1 := h1 m k
    have e2 := h2 m k
    set X : ℝ := (Nat.factorial m : ℝ) ^ 2 * ((d)⁻¹) ^ m with hX
    have hdp := hd
    have hXnn : 0 ≤ X := by positivity
    set C : ℝ := A1 + A2 + R1 + R2 + 1 with hC
    have hC1 : 1 ≤ C := by linarith
    have hR1C : R1 ≤ C := by linarith
    have hR2C : R2 ≤ C := by linarith
    have p1 : R1 ^ m ≤ C ^ m := pow_le_pow_left₀ hR1.le hR1C m
    have p2 : R2 ^ m ≤ C ^ m := pow_le_pow_left₀ hR2.le hR2C m
    have hCm : 0 ≤ C ^ m := by positivity
    calc _ ≤ A1 * R1 ^ m * (Nat.factorial m : ℝ) ^ 2 * (d⁻¹) ^ m + A2 * R2 ^ m * (Nat.factorial m : ℝ) ^ 2 * (d⁻¹) ^ m := add_le_add e1 e2
      _ = (A1 * R1 ^ m + A2 * R2 ^ m) * X := by rw [hX]; ring
      _ ≤ (A1 * C ^ m + A2 * C ^ m) * X := by gcongr
      _ = (A1 + A2) * C ^ m * X := by ring
      _ ≤ C * C ^ m * X := by gcongr; linarith
      _ = C ^ (m + 1) * (Nat.factorial m : ℝ) ^ 2 * (d⁻¹) ^ m := by rw [hX, pow_succ]; ring

/-- The compiled cutoff has precisely the profile required by the
parameter-node quantifiers; its compatibility condition is nonvacuous. -/
theorem firstParametersCutoff_usesProfile (w : LiquidHoneycombWeights)
    (d : ℝ) (hd : 0 < d) (hsmall : d ≤ liquidRootAngle₁ w/4) :
    FirstParametersUsesProfile (firstParametersCutoff w d hd hsmall) firstParametersProfile := by
  intro k
  simp [firstParametersCutoff, firstParametersProfile, firstParametersBump,
    firstIntegrationExternalCutoffSymbol, firstIntegrationRescaledSymbol]

end
end TiltedIsing.Impl.RG
