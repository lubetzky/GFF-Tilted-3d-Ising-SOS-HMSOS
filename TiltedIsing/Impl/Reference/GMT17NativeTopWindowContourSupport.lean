-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17NativeTopWindowContours
public import TiltedIsing.Impl.Reference.GMT17NativeTopWindowSupport
import all TiltedIsing.Impl.Reference.GMT17NativeTopWindowContours
import all TiltedIsing.Impl.Reference.GMT17NativeTopClipping
import all TiltedIsing.Impl.Reference.GMT17NativeKineticMomentBound
import TiltedIsing.Impl.Reference.GMT17PureLocalGradientPhase
import Mathlib.Tactic

/-! # Root confinement for the ordered finite contour expansion -/

public section

namespace TiltedIsing.Impl.Reference.GMT17Native

open TwoBlock TiltedIsing.Impl.Grassmann TiltedIsing.Impl.RG SiteCluster GMT20Parameters
open scoped ENNReal InnerProductSpace

private theorem topFiniteContourDegree_even {n : ℕ} (t : TopFiniteContour n) :
    Even (topFiniteContourDegree t) := by
  rcases t with _ | ⟨b, x, k⟩
  · exact even_two_mul 2
  · exact even_two_mul _

private theorem topFiniteContour_coord_even_of_ne_zero {n : ℕ} (v : ℝ)
    (t : TopFiniteContour n) (U : Finset (Fin (2 * (2 * pairCount n))))
    (h : (monomialBasis (2 * pairCount n)).repr (topFiniteContourWord v t) U ≠ 0) :
    Even U.card := by
  have he : U.card = topFiniteContourDegree t := by
    by_contra hh
    apply h
    rw [topFiniteContourWord, ← Module.Basis.coord_apply, map_smul,
      coord_ιMulti_eq_zero_of_card_ne _ hh, smul_zero]
  exact he.symm ▸ topFiniteContourDegree_even t

/-- A nonzero retained monomial of a contour tuple uses only physical
sites in the original contour union, including when some sites wrap. -/
theorem topContourCumulant_support {n s : ℕ} (v : ℝ)
    (σ : Fin (s + 1) → TopFiniteContour n)
    (S : Finset (Fin (2 * (2 * pairCount n))))
    (hS : (monomialBasis (2 * pairCount n)).coord S
      (siteMixedLogCoefficient (nativeChargedCovariance n (finiteCovariance n 0 0))
        (fun i => topFiniteContourWord v (σ i))) ≠ 0) :
    S.image (nativeGeneratorPosition n) ⊆
      Finset.univ.biUnion (fun i => topFiniteContourSupport (σ i)) := by
  classical
  let C := nativeChargedCovariance n (finiteCovariance n 0 0)
  let b := monomialBasis (2 * pairCount n)
  let W i := topFiniteContourWord v (σ i)
  have h : b.coord S (siteMixedLogCoefficient C W) ≠ 0 := hS
  rw [siteMixedLogCoefficient_eq_sum, map_sum] at h
  obtain ⟨τ, _, hτ⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  rw [map_smul, smul_eq_mul] at hτ
  have hw i : b.repr (W i) (τ i) ≠ 0 :=
    Finset.prod_ne_zero_iff.mp (left_ne_zero_of_mul hτ) i (Finset.mem_univ i)
  have he i : Even (τ i).card := topFiniteContour_coord_even_of_ne_zero v (σ i) _ (hw i)
  have hc := right_ne_zero_of_mul hτ
  rw [siteMixedLogCoefficient, map_smul, smul_eq_mul] at hc
  obtain ⟨γ, _, hγ⟩ := nativeChargedCovariance_gram 0 (ρ := 0) zero_lt_one
  obtain ⟨u, w, hgram, hu, hwi⟩ := hγ n 0 (by simp)
  have hsub : S ⊆ Finset.univ.biUnion τ :=
    coord_cumulant_subset_of_ne_zero C u w hgram hu hwi τ he (right_ne_zero_of_mul hc)
  have hpos (i : Fin (s + 1)) : (τ i).image (nativeGeneratorPosition n) =
      topFiniteContourSupport (σ i) :=
    topFiniteContour_repr_support v (σ i) _ (hw i)
  have him := Finset.image_subset_image (f := nativeGeneratorPosition n) hsub
  rw [Finset.biUnion_image, funext hpos] at him
  exact him

/-- The rooted clipped coefficient uses only contour tuples whose
geometrical support contains the origin. -/
theorem topContourCumulant_root_mem_support {n s : ℕ} (v : ℝ)
    (σ : Fin (s + 1) → TopFiniteContour n)
    (S : Finset (Fin (2 * (2 * pairCount n)))) (a : Fin 4)
    (hroot : chargedExternalLeg n (0, a) ∈ S)
    (hS : (monomialBasis (2 * pairCount n)).coord S
      (siteMixedLogCoefficient (nativeChargedCovariance n (finiteCovariance n 0 0))
        (fun i => topFiniteContourWord v (σ i))) ≠ 0) :
    taylorTorusPoint (side n : ℝ) (realPosition 0) ∈
      Finset.univ.biUnion (fun i => topFiniteContourSupport (σ i)) := by
  classical
  have hpos : nativeGeneratorPosition n (chargedExternalLeg n (0, a)) =
      taylorTorusPoint (side n : ℝ) (realPosition 0) := by
    rw [nativeGeneratorPosition, genSite_chargedExternalLeg, Equiv.symm_apply_apply]
    exact taylorTorusPoint_native_reduce n 0
  rw [← hpos]
  exact topContourCumulant_support v σ S hS (Finset.mem_image_of_mem _ hroot)

/-- A rooted clipped contour tuple has each of its sites in the
centered lattice box, before choosing any integrated or retained legs. -/
theorem centeredContourSite_mem_box_of_clipped {n s N : ℕ} {d : ℝ}
    (σ : Fin (s + 1) → TopFiniteContour n)
    (hroot : taylorTorusPoint (side n : ℝ) (realPosition 0) ∈
      Finset.univ.biUnion (fun i => topFiniteContourSupport (σ i)))
    (hd : d ≤ N)
    (hclip : ENNReal.ofReal (1 + Metric.diam (↑(Finset.univ.biUnion
      (fun i => topFiniteContourSupport (σ i))) :
        Set (AddCircle (side n : ℝ) × AddCircle (side n : ℝ)))) < ENNReal.ofReal (1 + d))
    (i : Fin (s + 1)) (b : Fin (topFiniteContourDegree (σ i))) :
    |(centeredSiteLift (reduceSite n (topFiniteContourSite (σ i) b))).1| ≤ (N : ℤ) ∧
      |(centeredSiteLift (reduceSite n (topFiniteContourSite (σ i) b))).2| ≤ (N : ℤ) := by
  classical
  let g (i : Fin (s + 1)) (j : Fin (topFiniteContourDegree (σ i))) :=
    chargedExternalLeg n (topFiniteContourSite (σ i) j, 0)
  let U := Finset.univ.biUnion fun i => Finset.univ.image (g i)
  let R := insert (chargedExternalLeg n (0, 0)) U
  have hpos (a : Position) :
      nativeGeneratorPosition n (chargedExternalLeg n (a, 0)) =
        taylorTorusPoint (side n : ℝ) (realPosition a) := by
    rw [nativeGeneratorPosition, genSite_chargedExternalLeg, Equiv.symm_apply_apply]
    exact taylorTorusPoint_native_reduce n a
  have hU : U.image (nativeGeneratorPosition n) =
      Finset.univ.biUnion (fun i => topFiniteContourSupport (σ i)) := by
    simp only [U, Finset.biUnion_image, Finset.image_image, Function.comp_def, g, hpos,
      topFiniteContourSupport]
  have hR : R.image (nativeGeneratorPosition n) =
      Finset.univ.biUnion (fun i => topFiniteContourSupport (σ i)) := by
    simp only [R, Finset.image_insert, hU, hpos, Finset.insert_eq_of_mem hroot]
  have him : g i b ∈ R :=
    Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _,
      Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩)
  have hnorm := centeredSiteLift_norm_le_of_anchored_diam n 0 R
    (Finset.mem_insert_self _ _) (g i b) him
  rw [hR] at hnorm
  simp only [g, genSite_chargedExternalLeg, Equiv.symm_apply_apply] at hnorm
  have hdiam := (ENNReal.ofReal_lt_ofReal_iff
    (ENNReal.ofReal_pos.mp (lt_of_le_of_lt bot_le hclip))).mp hclip
  have hle : ‖realPosition (centeredSiteLift (reduceSite n (topFiniteContourSite (σ i) b)))‖ ≤
      (N : ℝ) := hnorm.trans ((by linarith only [hdiam] : _ ≤ d).trans hd)
  rw [Prod.norm_def, max_le_iff, Real.norm_eq_abs, Real.norm_eq_abs] at hle
  simpa only [realPosition, ← Int.cast_abs, ← Int.cast_natCast (R := ℝ), Int.cast_le] using hle

end TiltedIsing.Impl.Reference.GMT17Native
