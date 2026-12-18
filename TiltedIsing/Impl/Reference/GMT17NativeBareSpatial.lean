-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17NativeSpatialWeight
public import TiltedIsing.Impl.Reference.GMT17NativeBareConnectedInput
import all TiltedIsing.Impl.Reference.GMT17NativeBareChargedLegs
import all TiltedIsing.Impl.Reference.GMT17NativeBareChargedActivity
import TiltedIsing.Impl.Reference.GMT17PureLocalGradientPhase
import TiltedIsing.Impl.Reference.GMT17NativeBareContourMoment
import TiltedIsing.Impl.Reference.GMT17PureLocalTaylorSegment
import TiltedIsing.Impl.Reference.GMT17PureLocalStretchImageRows
import TiltedIsing.Impl.RG.FirstTreesExternalWords
import Mathlib.Tactic

/-! # Native bare input with one spatial moment

A nonzero charged coefficient of a translated bare word is supported
on its projected contour. This controls the quotient diameter by the
length of the contour, which can be paid from a fixed valence reserve.
The estimate includes the physical winding rows.
-/

public section

namespace TiltedIsing.Impl.Reference.GMT17Native

open TwoBlock TiltedIsing.Impl.Grassmann TiltedIsing.Impl.RG GMT20Parameters SiteCluster
open scoped ENNReal

private theorem genSite_chargedIndex {d : ℕ} (b : Bool) (i : Fin d) :
    genSite (chargedIndex b i) = i := by
  cases b
  · simp [chargedIndex, genSite, i.isLt]
  · apply Fin.ext
    simp [chargedIndex, genSite]

private theorem generatorPosition_of_chargedBareLeg (n : ℕ) (x : Position)
    (g : Fin (2 * (2 * pairCount n))) (hg : chargedBareLeg n x g ≠ 0) :
    nativeGeneratorPosition n g = taylorTorusPoint (side n : ℝ) (realPosition x) := by
  classical
  obtain ⟨a, b, he⟩ : ∃ (a : Fin 4) (b : Bool),
        chargedIndex b (externalSlot n (reduceSite n x) a) = g := by
    by_contra! h
    have h' := chargedBareLeg_eval_bound n x g
    simp only [h, ite_false, Finset.sum_const_zero] at h'
    exact hg (norm_le_zero_iff.mp h')
  rw [← he, nativeGeneratorPosition, genSite_chargedIndex]
  have hs : externalSlot n (reduceSite n x) a = nativeFastSiteEquiv n (reduceSite n x, a) :=
    Fin.ext (nativeFastSiteEquiv_val n _ _).symm
  rw [hs]
  change (let y := ((nativeFastSiteEquiv n).symm
      (nativeFastSiteEquiv n (reduceSite n x, a))).1
    taylorTorusPoint (side n : ℝ) (realPosition (liftSite y))) = _
  rw [Equiv.symm_apply_apply, taylorTorusPoint_native_reduce]

private theorem chargedWord_support (n : ℕ) {t : ℕ} (x : Fin t → Position)
    (S : Finset (Fin (2 * (2 * pairCount n))))
    (hS : (monomialBasis (2 * pairCount n)).coord S
      (ExteriorAlgebra.ιMulti ℂ t (fun i => chargedBareLeg n (x i))) ≠ 0) :
    ∀ g ∈ S, ∃ i, nativeGeneratorPosition n g =
      taylorTorusPoint (side n : ℝ) (realPosition (x i)) := by
  classical
  let e i := chargedBareLeg n (x i)
  have hex : ∃ f : Fin t → Fin (2 * (2 * pairCount n)),
      S = Finset.univ.image f ∧ ∀ i, e i (f i) ≠ 0 := by
    by_contra! h
    have h' := firstTreeExternalWord_coord_bound e S
    have hzero (f : Fin t → Fin (2 * (2 * pairCount n))) :
        (∏ i, ‖e i (f i)‖) * (if S = Finset.univ.image f then 1 else 0) = 0 := by
      split_ifs with hf
      · obtain ⟨i, hi⟩ := h f hf
        rw [Finset.prod_eq_zero (Finset.mem_univ i) (by rw [hi, norm_zero]), zero_mul]
      · exact mul_zero _
    simp only [hzero, Finset.sum_const_zero] at h'
    exact hS (norm_le_zero_iff.mp h')
  obtain ⟨f, rfl, hf⟩ := hex
  intro g hg
  obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hg
  exact ⟨i, generatorPosition_of_chargedBareLeg n _ _ (hf i)⟩

private theorem word_diam_le (n : ℕ) {t : ℕ} (x : Fin t → Position)
    (S : Finset (Fin (2 * (2 * pairCount n)))) {D : ℝ} (hD : 0 ≤ D)
    (hpair : ∀ i j, ‖realPosition (x i - x j)‖ ≤ D)
    (hS : (monomialBasis (2 * pairCount n)).coord S
      (ExteriorAlgebra.ιMulti ℂ t (fun i => chargedBareLeg n (x i))) ≠ 0) :
    Metric.diam (↑(S.image (nativeGeneratorPosition n)) : Set (AddCircle (side n : ℝ) × AddCircle (side n : ℝ))) ≤ D := by
  classical
  apply Metric.diam_le_of_forall_dist_le hD
  intro a ha b hb
  obtain ⟨g, hg, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp ha)
  obtain ⟨g', hg', rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hb)
  obtain ⟨i, hi⟩ := chargedWord_support n x S hS g hg
  obtain ⟨j, hj⟩ := chargedWord_support n x S hS g' hg'
  have hL : (0 : ℝ) < side n := by exact_mod_cast NeZero.pos (side n)
  rw [hi, hj, dist_taylorTorusPoint hL]
  refine (quotientRadius_le_norm _ _).trans ?_
  have hpos : realPosition (x j) - realPosition (x i) = realPosition (x j - x i) := by
    apply Prod.ext <;> simp [realPosition]
  rw [hpos]
  exact hpair j i

private theorem word_diam_le_card (n : ℕ) {t : ℕ} (x : Fin t → Position)
    (S : Finset (Fin (2 * (2 * pairCount n))))
    (hpair : ∀ i j, ‖realPosition (x i - x j)‖ ≤ t)
    (hS : (monomialBasis (2 * pairCount n)).coord S
      (ExteriorAlgebra.ιMulti ℂ t (fun i => chargedBareLeg n (x i))) ≠ 0) :
    Metric.diam (↑(S.image (nativeGeneratorPosition n)) : Set (AddCircle (side n : ℝ) × AddCircle (side n : ℝ))) ≤ S.card := by
  have hc : S.card = t := by
    by_contra h
    exact hS (coord_ιMulti_eq_zero_of_card_ne _ h)
  rw [hc]
  exact word_diam_le n x S (by positivity) hpair hS

private theorem bare_diam_le_card (n : ℕ) (v : ℝ) (S : Finset (Fin (2 * (2 * pairCount n))))
    (hS : (monomialBasis (2 * pairCount n)).coord S (nativeChargedInput n (barePotential n v)) ≠ 0) :
    Metric.diam (↑(S.image (nativeGeneratorPosition n)) : Set (AddCircle (side n : ℝ) × AddCircle (side n : ℝ))) ≤ S.card := by
  by_contra! hd
  have hzero {t : ℕ} (x : Site n) (d : Fin t → Position)
      (hpair : ∀ i j, ‖realPosition (d i - d j)‖ ≤ t) :
      (monomialBasis (2 * pairCount n)).coord S
        (ExteriorAlgebra.ιMulti ℂ t (fun i => chargedBareLeg n (liftSite x + d i))) = 0 := by
    by_contra h
    apply not_le_of_gt hd
    apply word_diam_le_card n (fun i => liftSite x + d i) S _ h
    intro i j
    simpa only [add_sub_add_left_eq_sub] using hpair i j
  apply hS
  unfold barePotential bareHigher
  simp only [map_add, map_smul, map_sum]
  have hp (x : Site n) :
      (monomialBasis (2 * pairCount n)).coord S
        (nativeChargedInput n (plaquetteVertex n (liftSite x))) = 0 := by
    rw [plaquetteVertex, nativeChargedInput_map_word]
    apply hzero
    intro i j
    fin_cases i <;> fin_cases j <;>
      norm_num [plaquetteOffset, e₁, e₂, realPosition, Prod.norm_def, Real.norm_eq_abs]
  simp_rw [hp, Finset.sum_const_zero, smul_zero, zero_add]
  apply Finset.sum_eq_zero
  intro dir _
  apply Finset.sum_eq_zero
  intro x _
  apply Finset.sum_eq_zero
  intro k _
  split_ifs
  · rw [contourVertex, map_smul, map_smul, nativeChargedInput_map_word, hzero, smul_zero]
    intro i j
    have h := contourOffset_firstMoment_le dir i j
    have h' : |((contourOffset dir k i - contourOffset dir k j).1 : ℝ)| +
        |((contourOffset dir k i - contourOffset dir k j).2 : ℝ)| ≤ k := by exact_mod_cast h
    simp only [realPosition, Prod.norm_def, Real.norm_eq_abs, Nat.cast_mul, Nat.cast_ofNat]
    have hk₀ : (0 : ℝ) ≤ k := by positivity
    apply max_le
    · linarith [hk₀, abs_nonneg ((contourOffset dir k i - contourOffset dir k j).2 : ℝ)]
    · linarith [hk₀, abs_nonneg ((contourOffset dir k i - contourOffset dir k j).1 : ℝ)]
  · rw [map_zero, map_zero]

/-- The fixed valence reserve absorbs the first diameter moment of the
physical bare interaction. This is uniform in the period, including
the full rows, and does not assume any estimate on a generated potential. -/
theorem nativeCharged_bare_pinned_moment_bound {R : ℝ} (hR : 1 ≤ R) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ (n : ℕ) (v : ℝ), |v| * (4 * R) ^ 2 ≤ 1 →
      ∀ g : Fin (2 * (2 * pairCount n)),
        (∑ S : Finset (Fin (2 * (2 * pairCount n))),
          ENNReal.ofReal (if g ∈ S then
            ‖(monomialBasis (2 * pairCount n)).coord S
              (nativeChargedInput n (barePotential n v))‖ * R ^ S.card else 0) *
            nativeSupportMoment n S) ≤ ENNReal.ofReal (B * |v|) := by
  classical
  have hR₀ : 0 ≤ R := zero_le_one.trans hR
  obtain ⟨B, hB, h⟩ := nativeCharged_bare_rootedDegreeMass_bound
    (R := 2 * R) (by linarith)
  refine ⟨B, hB, fun n v hv g => ?_⟩
  let W := nativeChargedInput n (barePotential n v)
  let f (S : Finset (Fin (2 * (2 * pairCount n)))) :=
    if g ∈ S then ‖(monomialBasis (2 * pairCount n)).coord S W‖ * (2 * R) ^ S.card else 0
  have hf (S) : 0 ≤ f S := by dsimp only [f]; split_ifs <;> positivity
  have ht : |v| * (2 * (2 * R)) ^ 2 ≤ 1 := by convert hv using 1 <;> ring
  refine le_trans ?_ (ENNReal.ofReal_le_ofReal (h n v ht g))
  change _ ≤ ENNReal.ofReal (∑ S, f S)
  rw [ENNReal.ofReal_sum_of_nonneg (fun S _ => hf S)]
  apply Finset.sum_le_sum
  intro S _
  dsimp only [f, nativeSupportMoment]
  split_ifs with hg
  · by_cases hS : (monomialBasis (2 * pairCount n)).coord S W = 0
    · simp [W, hS]
    · rw [← ENNReal.ofReal_mul (by positivity)]
      apply ENNReal.ofReal_le_ofReal
      rw [mul_assoc, mul_pow, mul_comm (2 ^ S.card)]
      apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
      apply mul_le_mul_of_nonneg_left _ (pow_nonneg hR₀ _)
      have hk : S.card + 1 ≤ 2 ^ S.card := Nat.lt_two_pow_self
      have hr : ((S.card + 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ S.card := by exact_mod_cast hk
      exact (add_le_add_right (bare_diam_le_card n v S hS) 1).trans (by
        simpa only [Nat.cast_add, Nat.cast_one, add_comm] using hr)
  · simp

end TiltedIsing.Impl.Reference.GMT17Native
