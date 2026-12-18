-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Sector.KSWReferenceSpecialization
public import TiltedIsing.Impl.Sector.KSWProjectTheta

import TiltedIsing.Impl.Sector.KSWBulk
import TiltedIsing.Impl.Sector.KSWWellShaped

/-! # Fixed-reference estimates in project coordinates -/

@[expose] public section

namespace TiltedIsing.KSWDraft

open Filter TiltedIsing.Impl.RG
open scoped Classical

noncomputable section

private theorem norm_inv_sub_one (z : Circle) : ‖(z : ℂ)⁻¹ - 1‖ = ‖(z : ℂ) - 1‖ := by
  rw [inv_eq_one_div, div_sub_one z.coe_ne_zero, norm_div, Circle.norm_coe, div_one,
    norm_sub_rev]

private theorem referenceNodeDistance_ge (T : RGTorusShape) (θ : Circle × Circle) :
    dist θ 1 ≤ nodeDistance (referencePeriodCharacter T θ) := by
  have h : ‖(θ.1 : ℂ) ^ referencePeriodSign T - 1‖ = ‖(θ.1 : ℂ) - 1‖ := by
    unfold referencePeriodSign
    split
    · simp
    · simp only [zpow_neg_one, norm_inv_sub_one]
  rw [nodeDistance]
  change dist θ 1 ≤ Real.sqrt
    (‖(θ.1 : ℂ) ^ referencePeriodSign T - 1‖ ^ 2 + ‖(θ.2 : ℂ) - 1‖ ^ 2)
  have hnorm (z : Circle) : dist z 1 = ‖(z : ℂ) - 1‖ := by
    change dist (z : ℂ) (1 : ℂ) = _
    rw [dist_eq_norm]
  rw [h, Prod.dist_eq, Prod.fst_one, Prod.snd_one, hnorm, hnorm, max_le_iff]
  exact ⟨(Real.le_sqrt (norm_nonneg _) (by positivity)).mpr (le_add_of_nonneg_right (sq_nonneg _)),
    (Real.le_sqrt (norm_nonneg _) (by positivity)).mpr (le_add_of_nonneg_left (sq_nonneg _))⟩

/-- Statement — KSW (5)–(9), pp. 975–976, as used in the proof of Lemma 5.41 [`lem:free-central-sector`]. The finite reference family is fixed before the shape
bound, error tolerance, twist separation and common size threshold. -/
theorem projectReferenceLogEstimate_of_Theorem1Statement (hksw : Theorem1Statement)
    (F : Finset OpenDensitySimplex) (H ε r : ℝ) (hε : 0 < ε) (hr : 0 < r) :
    ∃ N₀ : ℕ, ∀ T : RGTorusShape, N₀ ≤ (T.scale : ℕ) → rgTorusShapeNorm T ≤ H →
      ∀ σ ∈ F, ∀ θ : Circle × Circle, r ≤ dist θ 1 →
        |(∑ z ∈ freeSectorCharacterGrid T θ, freeSectorReferenceLogFactor (freeSectorNodeHessian σ) z) -
          freeSectorVolume T * freeSectorReferenceBulk σ -
          Real.log (freeSectorThetaCorrection θ (freeSectorConformalShape T σ))| ≤ ε := by
  obtain ⟨C, _, hC⟩ := referencePeriods_wellShaped H
  obtain ⟨A, D, hA, hD, hest⟩ := finiteReferenceLogProducts_of_Theorem1Statement hksw
    (F.image freeSectorNodeHessian)
    (by
      intro M hM
      obtain ⟨σ, _, rfl⟩ := Finset.mem_image.mp hM
      exact freeSectorNodeHessian_posDef σ) C
  let B := 2 * max 1 H ^ 2
  have hB : 0 < B := by dsimp [B]; positivity
  obtain ⟨S, hS⟩ := Filter.eventually_atTop.mp
    ((Filter.tendsto_atTop.mp (tendsto_rpow_atTop (by norm_num : 0 < (2 / 5 : ℝ))))
      (A / (2 * ε * r)))
  let X := max (Real.sqrt D) (max 1 S)
  have hX : 0 ≤ X := (Real.sqrt_nonneg _).trans (le_max_left _ _)
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt (Real.sqrt B * X)
  refine ⟨N₀, ?_⟩
  intro T hN hT σ hσ θ hθ
  obtain ⟨hw, hV⟩ := hC T hT
  let E := referencePeriods T
  let V : ℝ := E.det
  let χ := referencePeriodCharacter T θ
  have hVp : 0 < V := Int.cast_pos.mpr (referencePeriods_det_pos T)
  have hscale : (N₀ : ℝ) ≤ (T.scale : ℝ) := by exact_mod_cast hN
  have hmul := pow_le_pow_left₀ (mul_nonneg (Real.sqrt_nonneg B) hX)
    (hN₀.le.trans hscale) 2
  rw [mul_pow, Real.sq_sqrt hB.le] at hmul
  have hXsq : X ^ 2 ≤ V :=
    (mul_le_mul_iff_right₀ hB).1 (hmul.trans hV)
  have hXV : X ≤ Real.sqrt V := (Real.le_sqrt hX hVp.le).mpr hXsq
  have hD' : D ≤ V := by
    have hd := pow_le_pow_left₀ (Real.sqrt_nonneg D) (le_max_left (Real.sqrt D) _ : Real.sqrt D ≤ X) 2
    rw [Real.sq_sqrt hD.le] at hd
    exact hd.trans hXsq
  have hSr : S ≤ Real.sqrt V := ((le_max_right 1 S).trans (le_max_right ..)).trans hXV
  have hχ : unitTorus χ := by
    change ‖(θ.1 : ℂ) ^ referencePeriodSign T‖ = 1 ∧ ‖(θ.2 : ℂ)‖ = 1
    rw [← Circle.coe_zpow]
    exact ⟨Circle.norm_coe _, Circle.norm_coe _⟩
  have hdist : r ≤ nodeDistance χ := hθ.trans (referenceNodeDistance_ge T θ)
  have hrχ : 0 < nodeDistance χ := hr.trans_le hdist
  have hθ₀ : θ ≠ 1 := by
    intro he
    rw [he, dist_self] at hθ
    exact hr.not_ge hθ
  have hh := hest (freeSectorNodeHessian σ) (Finset.mem_image_of_mem _ hσ) E hw hD' χ hχ hrχ
  have hpow : 0 < Real.sqrt V ^ (2 / 5 : ℝ) := Real.rpow_pos_of_pos (Real.sqrt_pos.mpr hVp) _
  have hfrac : A / (Real.sqrt V ^ (2 / 5 : ℝ) * nodeDistance χ) ≤ 2 * ε := by
    apply (div_le_iff₀ (mul_pos hpow hrχ)).mpr
    have hs := (div_le_iff₀ (show 0 < 2 * ε * r by positivity)).mp (hS _ hSr)
    calc
      _ ≤ Real.sqrt V ^ (2 / 5 : ℝ) * (2 * ε * r) := hs
      _ = 2 * ε * (Real.sqrt V ^ (2 / 5 : ℝ) * r) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hdist hpow.le) (by positivity)
  change |Real.log (∏ p ∈ characterGrid E χ, freeSectorReferenceSymbol (freeSectorNodeHessian σ) p) -
    (2 * V * bulk (freeSectorReferenceSymbol (freeSectorNodeHessian σ)) +
      2 * Real.log (xi χ (shape (transformed E (freeSectorNodeHessian σ)))))| ≤
    A / (Real.sqrt V ^ (2 / 5 : ℝ) * nodeDistance χ) at hh
  have hb : V = freeSectorVolume T := referencePeriods_det T
  have ht : xi χ (shape (transformed E (freeSectorNodeHessian σ))) =
      freeSectorThetaCorrection θ (freeSectorConformalShape T σ) := referenceTheta_eq T σ θ
  rw [hb, referenceBulk_eq_ksw, ht] at hh
  rw [referenceLogSum_eq T σ θ hθ₀]
  have hfrac' : A / (Real.sqrt (freeSectorVolume T) ^ (2 / 5 : ℝ) * nodeDistance χ) ≤ 2 * ε := by
    rw [hb] at hfrac
    exact hfrac
  have he := hh.trans hfrac'
  rw [show Real.log (∏ p ∈ characterGrid (referencePeriods T) (referencePeriodCharacter T θ),
        freeSectorReferenceSymbol (freeSectorNodeHessian σ) p) / 2 -
      freeSectorVolume T * freeSectorReferenceBulk σ -
      Real.log (freeSectorThetaCorrection θ (freeSectorConformalShape T σ)) =
    (Real.log (∏ p ∈ characterGrid E χ, freeSectorReferenceSymbol (freeSectorNodeHessian σ) p) -
      (2 * freeSectorVolume T * freeSectorReferenceBulk σ +
        2 * Real.log (freeSectorThetaCorrection θ (freeSectorConformalShape T σ)))) / 2 by
    dsimp [E, χ]
    ring]
  rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  exact (div_le_iff₀ (by norm_num : (0 : ℝ) < 2)).mpr (he.trans_eq (by ring))

end

end TiltedIsing.KSWDraft

end
