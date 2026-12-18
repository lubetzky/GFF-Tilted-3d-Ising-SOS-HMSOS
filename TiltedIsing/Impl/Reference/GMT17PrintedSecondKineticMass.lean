-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PrintedSecondPreparedMass
import all TiltedIsing.Impl.Reference.GMT17NativePlaneTopBareMass
import all TiltedIsing.Impl.Reference.GMT17PrintedTopNativeReadouts
import TiltedIsing.Impl.Reference.GMT17NativePlaneTopProbeMass
import Mathlib.Tactic

/-! # A pinned bound for the localized quadratic subtraction

Only two equal-color legs at nearest-neighbor displacement can
contribute. The stencil is bounded by the first moment of the top
fast successor, uniformly in the pin and in the incoming colors.
-/

@[expose] public section

namespace TiltedIsing.Impl.Reference.GMT17Printed

open Classical GMT17Native TiltedIsing.Impl.RG
open scoped ENNReal

private def stencil : Fin 4 → Position := ![e₁, -e₁, e₂, -e₂]

private theorem differenceWeight_norm_le_one (e x : Position) :
    ‖planeDifferenceWeight e x‖ ≤ 1 := by
  unfold planeDifferenceWeight
  split_ifs <;> norm_num

private theorem kineticKernel_support {K : PlaneKernel} {w : Fin 2 → Leg}
    (h : planeKineticKernel K w ≠ 0) :
    (w 0).2 = (w 1).2 ∧ ∃ k : Fin 4, (w 1).1 - (w 0).1 = stencil k := by
  have hc : (w 0).2 = (w 1).2 := by
    by_contra hne
    exact h (by simp [planeKineticKernel, hne])
  refine ⟨hc, ?_⟩
  by_contra! he
  have h0 := he 0
  have h1 := he 1
  have h2 := he 2
  have h3 := he 3
  change (w 1).1 - (w 0).1 ≠ e₁ at h0
  change (w 1).1 - (w 0).1 ≠ -e₁ at h1
  change (w 1).1 - (w 0).1 ≠ e₂ at h2
  change (w 1).1 - (w 0).1 ≠ -e₂ at h3
  exact h (by simp [planeKineticKernel, hc, planeDifferenceWeight, h0, h1, h2, h3])

private theorem kineticKernel_norm_le (K : PlaneKernel) (w : Fin 2 → Leg)
    {B : ℝ} (hB : 0 ≤ B)
    (hA : ∀ γ, ‖planeKineticA K γ‖ ≤ B) (hV : ∀ γ, ‖planeKineticB K γ‖ ≤ B) :
    ‖planeKineticKernel K w‖ ≤ B := by
  unfold planeKineticKernel
  split_ifs
  · let x := (w 1).1 - (w 0).1
    let A := planeKineticA K (w 0).2 * planeDifferenceWeight e₁ x
    let V := planeKineticB K (w 0).2 * planeDifferenceWeight e₂ x
    change ‖(Complex.I / 2) * (A + V) / _‖ ≤ B
    have hAn : ‖A‖ ≤ B := by
      rw [norm_mul]
      exact (mul_le_mul (hA _) (differenceWeight_norm_le_one _ _) (norm_nonneg _) hB).trans_eq
        (mul_one _)
    have hVn : ‖V‖ ≤ B := by
      rw [norm_mul]
      exact (mul_le_mul (hV _) (differenceWeight_norm_le_one _ _) (norm_nonneg _) hB).trans_eq
        (mul_one _)
    simp only [norm_div, norm_mul, norm_fermiPhase_eq_one, Complex.norm_I, Complex.norm_ofNat,
      one_mul, mul_one, div_one]
    exact (mul_le_mul_of_nonneg_left ((norm_add_le A V).trans (add_le_add hAn hVn))
      (by norm_num : (0 : ℝ) ≤ 1 / 2)).trans_eq (by ring)
  · simpa only [norm_zero] using hB

private theorem stencil_norm (k : Fin 4) : ‖realPosition (stencil k)‖ = 1 := by
  fin_cases k <;> norm_num [stencil, e₁, e₂, realPosition, Prod.norm_def, Real.norm_eq_abs]

private theorem kineticKernel_supportMoment_le {K : PlaneKernel} {w : Fin 2 → Leg}
    (h : planeKineticKernel K w ≠ 0) : planeTopSupportMoment (Finset.univ.image w) ≤ 2 := by
  obtain ⟨_, k, hk⟩ := kineticKernel_support h
  have hnorm : ‖realPosition ((w 1).1 - (w 0).1)‖ = 1 := hk ▸ stencil_norm k
  have hrev : ‖realPosition ((w 0).1 - (w 1).1)‖ = 1 := by
    rw [← planeTopDist_eq (w 0) (w 1), dist_comm, planeTopDist_eq, hnorm]
  refine (planeTopSupportMoment_image_le w).trans ?_
  unfold planeBareWordMoment
  apply Finset.sup'_le
  rintro ⟨i, j⟩ _
  fin_cases i <;> fin_cases j
  · change 1 + ‖realPosition ((w 0).1 - (w 0).1)‖ ≤ 2
    simp [realPosition]
  · change 1 + ‖realPosition ((w 0).1 - (w 1).1)‖ ≤ 2
    norm_num [hrev]
  · change 1 + ‖realPosition ((w 1).1 - (w 0).1)‖ ≤ 2
    norm_num [hnorm]
  · change 1 + ‖realPosition ((w 1).1 - (w 1).1)‖ ≤ 2
    simp [realPosition]

private def stencilWord (g : Leg) (u : Bool × Fin 4) : PlaneTopBareVertex :=
  ⟨0, if u.1 then ![g, (g.1 + stencil u.2, g.2)] else ![(g.1 - stencil u.2, g.2), g]⟩

private theorem kineticWord_in_stencil (g : Leg) (K : PlaneKernel) (V : PlaneTopBareVertex)
    (hg : g ∈ planeTopBareVertexSupport V) (h : planeKineticOnly K V.1 V.2 ≠ 0) :
    V ∈ Finset.univ.image (stencilWord g) := by
  obtain ⟨d, w⟩ := V
  cases d with
  | succ d => exact (h rfl).elim
  | zero =>
    obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hg
    obtain ⟨hc, k, hk⟩ := kineticKernel_support h
    fin_cases i
    · change w 0 = g at hi
      refine Finset.mem_image.mpr ⟨(true, k), Finset.mem_univ _, ?_⟩
      have hw : w 1 = (g.1 + stencil k, g.2) := by
        apply Prod.ext
        · change w 0 = g at hi
          rw [← hi]
          exact (sub_eq_iff_eq_add.mp hk).trans (add_comm _ _)
        · have hiC : (w 0).2 = g.2 := congrArg Prod.snd hi
          exact hc.symm.trans hiC
      change (⟨0, ![g, (g.1 + stencil k, g.2)]⟩ : PlaneTopBareVertex) = ⟨0, w⟩
      congr 1
      funext j
      fin_cases j
      · exact hi.symm
      · exact hw.symm
    · change w 1 = g at hi
      refine Finset.mem_image.mpr ⟨(false, k), Finset.mem_univ _, ?_⟩
      have hw : w 0 = (g.1 - stencil k, g.2) := by
        apply Prod.ext
        · change w 1 = g at hi
          rw [← hi, ← hk]
          abel
        · have hiC : (w 1).2 = g.2 := congrArg Prod.snd hi
          exact hc.trans hiC
      change (⟨0, ![(g.1 - stencil k, g.2), g]⟩ : PlaneTopBareVertex) = ⟨0, w⟩
      congr 1
      funext j
      fin_cases j
      · exact hw.symm
      · exact hi.symm

/-- The local kinetic support budget is uniform in the choice of pin.
At most eight words contribute, one for each orientation and pin slot. -/
theorem planeKineticOnly_pinned_support_mass_le (K : PlaneKernel) (b : ℝ) (hb : 0 ≤ b)
    (p : ℕ) (g : Leg) {B : ℝ} (hB : 0 ≤ B)
    (hA : ∀ γ, ‖planeKineticA K γ‖ ≤ B) (hV : ∀ γ, ‖planeKineticB K γ‖ ≤ B) :
    (∑' S : {S : Finset Leg // g ∈ S}, planeMomentSupportActivity (planeKineticOnly K) b p S.val) ≤
      ENNReal.ofReal (8 * (b ^ 2 * 2 ^ p * B)) := by
  let F := planeWordMomentActivity (planeKineticOnly K) b p
  let S : Finset PlaneTopBareVertex := Finset.univ.image (stencilWord g)
  let C := ENNReal.ofReal (b ^ 2 * 2 ^ p * B)
  have hFS (V : PlaneTopBareVertex) :
      (if g ∈ planeTopBareVertexSupport V then F V else 0) ≤ if V ∈ S then C else 0 := by
    by_cases hg : g ∈ planeTopBareVertexSupport V
    · rw [ite_eq_left hg]
      by_cases hc : planeKineticOnly K V.1 V.2 = 0
      · simp [F, planeWordMomentActivity, hc]
      · rw [ite_eq_left (kineticWord_in_stencil g K V hg hc)]
        obtain ⟨d, w⟩ := V
        cases d with
        | succ d => exact (hc rfl).elim
        | zero =>
          dsimp only [F, C, planeWordMomentActivity, planeKineticOnly]
          have hT : 0 ≤ b ^ 2 * planeTopSupportMoment (planeTopBareVertexSupport ⟨0, w⟩) ^ p := by
            unfold planeTopSupportMoment
            positivity
          rw [← ofReal_norm, ← ENNReal.ofReal_mul hT]
          apply ENNReal.ofReal_le_ofReal
          apply mul_le_mul _ (kineticKernel_norm_le K w hB hA hV) (norm_nonneg _) (by positivity)
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          exact pow_le_pow_left₀ (by unfold planeTopSupportMoment; positivity)
            (kineticKernel_supportMoment_le hc) _
    · simp [hg]
  have hcard : S.card ≤ 8 := by
    unfold S
    exact Finset.card_image_le.trans_eq (by simp)
  calc
    _ = ∑' V, if g ∈ planeTopBareVertexSupport V then F V else 0 := by
      simpa only [planeMomentSupportActivity, F, mul_one] using
        firstTreeSupportActivity_rooted_sum planeTopBareVertexSupport F (fun _ => 1) g
    _ ≤ ∑' V, if V ∈ S then C else 0 := ENNReal.tsum_le_tsum hFS
    _ = (S.card : ℝ≥0∞) * C := by
      rw [tsum_eq_sum (s := S) (fun _ h => ite_eq_right h)]
      rw [Finset.sum_congr rfl (fun V h => ite_eq_left h), Finset.sum_const, nsmul_eq_mul]
    _ ≤ _ := by
      have h₈ : (S.card : ℝ≥0∞) ≤ 8 := by exact_mod_cast hcard
      refine (mul_le_mul' h₈ le_rfl).trans_eq ?_
      rw [← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_mul (by norm_num)]

private theorem kineticSlope_enorm_le (K : PlaneKernel) (γ : Fin 4) (coord : Position → ℤ)
    (hcoord : ∀ r, |(coord r : ℝ)| ≤ ‖realPosition (-r)‖) :
    ‖∑' r, planeSineTerm K γ coord r‖ₑ ≤
      ∑' w : RootedTopWord 0, planeWordMomentActivity K 1 1 ⟨0, w.val⟩ := by
  let f := kineticRootedWord γ
  refine enorm_tsum_le_tsum_enorm.trans ?_
  refine (ENNReal.tsum_le_tsum fun r => ?_).trans
    (ENNReal.tsum_comp_le_tsum_of_injective (kineticRootedWord_injective γ)
      (fun w : RootedTopWord 0 => planeWordMomentActivity K 1 1 ⟨0, w.val⟩))
  have hm : 1 + ‖realPosition (-r)‖ ≤
      planeTopSupportMoment (planeTopBareVertexSupport ⟨0, (f r).val⟩) := by
    unfold planeTopSupportMoment
    apply add_le_add_right
    have hp (i : Fin 2) : realPosition ((f r).val i).1 ∈
        (planeTopBareVertexSupport ⟨0, (f r).val⟩).image (realPosition ∘ Prod.fst) :=
      Finset.mem_image.mpr ⟨(f r).val i, Finset.mem_image_of_mem _ (Finset.mem_univ i), rfl⟩
    have hd := Metric.dist_le_diam_of_mem (Finset.finite_toSet _).isBounded
      (SetLike.mem_coe.mpr (hp 1)) (SetLike.mem_coe.mpr (hp 0))
    rw [dist_eq_norm] at hd
    simpa [f, kineticRootedWord, realPosition] using hd
  have h1 : ‖Complex.I * (coord r : ℂ) * fermiPhase γ r‖ = |(coord r : ℝ)| := by
    simp only [norm_mul, Complex.norm_I, one_mul, norm_fermiPhase_eq_one, mul_one,
      Complex.norm_intCast]
  rw [planeSineTerm, ← ofReal_norm, norm_mul, h1]
  unfold planeWordMomentActivity
  rw [one_pow, one_mul, pow_one, ← ofReal_norm,
    ← ENNReal.ofReal_mul (by unfold planeTopSupportMoment; positivity)]
  exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right
    ((hcoord r).trans ((le_add_of_nonneg_left zero_le_one).trans hm)) (norm_nonneg _))

private theorem secondUnnormalized_slopes_le :
    ∃ r B : ℝ, 0 < r ∧ 0 ≤ B ∧ ∀ (a : ℝ), |bareCoordinate a| ≤ r →
      let U := planeBare a + planeFastContribution 0 (planeBare a)
      (∀ γ, ‖planeKineticA U γ‖ ≤ B * |bareCoordinate a|) ∧
      (∀ γ, ‖planeKineticB U γ‖ ≤ B * |bareCoordinate a|) := by
  obtain ⟨r, B, hr, hB, H⟩ := topFastKernel_weighted_mass_le 1 le_rfl 1
  refine ⟨r, B, hr, hB, ?_⟩
  intro a ha U
  let F := planeFastContribution 0 (planeBare a)
  have hU (γ : Fin 4) (coord : Position → ℤ) : planeSineTerm U γ coord =
      planeSineTerm F γ coord := by
    funext r
    simp [planeSineTerm, planeRootedQuadratic, U, F, planeBare]
  have hF : (∑' w : RootedTopWord 0, planeWordMomentActivity F 1 1 ⟨0, w.val⟩) ≤
      ENNReal.ofReal (B * |bareCoordinate a|) :=
    (ENNReal.le_tsum (f := fun d => ∑' w : RootedTopWord d,
      planeWordMomentActivity F 1 1 ⟨d, w.val⟩) 0).trans (H a ha)
  have h (γ : Fin 4) (coord : Position → ℤ)
      (hcoord : ∀ r, |(coord r : ℝ)| ≤ ‖realPosition (-r)‖) :
      ‖∑' r, planeSineTerm U γ coord r‖ ≤ B * |bareCoordinate a| := by
    rw [hU γ coord]
    apply (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp
    rw [ofReal_norm]
    exact (kineticSlope_enorm_le F γ coord hcoord).trans hF
  exact ⟨fun γ => h γ Prod.fst (fun r => by
      simp only [realPosition, Prod.norm_def, Prod.fst_neg, Prod.snd_neg, Int.cast_neg,
        Real.norm_eq_abs, abs_neg]
      exact le_max_left _ _),
    fun γ => h γ Prod.snd (fun r => by
      simp only [realPosition, Prod.norm_def, Prod.fst_neg, Prod.snd_neg, Int.cast_neg,
        Real.norm_eq_abs, abs_neg]
      exact le_max_right _ _)⟩

/-- At the actual native top successor, the prepared point kernel
has a linear pinned bound at any fixed spatial and field reserve.
The guard on its generated incoming ratio is obtained on the very
same radius in the bare quartic coordinate. -/
theorem secondPreparedKernel_pinned_support_mass_le (b : ℝ) (hb : 1 ≤ b) (p : ℕ) :
    ∃ r C : ℝ, 0 < r ∧ 0 ≤ C ∧ ∀ (a : ℝ), |bareCoordinate a| ≤ r →
      let U := planeBare a + planeFastContribution 0 (planeBare a)
      ‖planeRatio U‖ ≤ 1 / 2 ∧ ∀ g : Leg,
        (∑' S : {S : Finset Leg // g ∈ S},
          planeMomentSupportActivity (planePrepared U) b p S.val) ≤
          ENNReal.ofReal (C * |bareCoordinate a|) := by
  obtain ⟨r₁, C, hr₁, hC, hm⟩ := secondUnnormalizedKernel_pinned_support_mass_le (2 * b) (by linarith) p
  obtain ⟨r₂, B, hr₂, hB, hs⟩ := secondUnnormalized_slopes_le
  let r := min r₁ (min r₂ (1 / (2 * (1 + B))))
  refine ⟨r, C + 8 * ((2 * b) ^ 2 * 2 ^ p * B), by
    exact lt_min hr₁ (lt_min hr₂ (by positivity)), by positivity, ?_⟩
  intro a ha U
  obtain ⟨hA, hV⟩ := hs a (ha.trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hz : ‖planeRatio U‖ ≤ 1 / 2 := by
    rw [planeRatio, norm_mul, norm_neg, Complex.norm_I, one_mul]
    refine (hA 0).trans ?_
    have he := (le_div_iff₀ (show 0 < 2 * (1 + B) by positivity)).mp
      (ha.trans ((min_le_right _ _).trans (min_le_right _ _)))
    nlinarith only [he, abs_nonneg (bareCoordinate a)]
  refine ⟨hz, fun g => (planePrepared_pinned_support_mass_le U b (by linarith) p hz g).trans ?_⟩
  refine (add_le_add (hm a (ha.trans (min_le_left _ _)) g)
    (planeKineticOnly_pinned_support_mass_le U (2 * b) (by linarith) p g (by positivity) hA hV)).trans_eq ?_
  rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
  congr 1
  ring

end TiltedIsing.Impl.Reference.GMT17Printed
