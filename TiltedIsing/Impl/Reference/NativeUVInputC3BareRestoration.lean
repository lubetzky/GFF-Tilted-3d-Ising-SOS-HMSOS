-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.NativeUVInputC3LiftSigns
public import TiltedIsing.Impl.RG.ReferenceUVTorusSignedRestoration
import TiltedIsing.Impl.RG.ReferenceUVTorusBareLift
import Mathlib.Tactic

/-! # Signed Haar restoration of the Appendix C.3 bare marks -/

@[expose] public section

open MeasureTheory
open scoped BigOperators

namespace TiltedIsing.Impl.Reference

open TiltedIsing.Impl.RG TiltedIsing.Impl.Grassmann

/-- One marked tree density of the actual selected C.3 band coefficient. -/
noncomputable def nativeUVC3BareMarkedDensity
    {r q f : ℕ} (L : ℝ) (hL : 0 < L)
    (v : ReferenceUVSquareTorus L → ℂ) (χ : Fin q → Bool)
    (s : {s // s ∈ referenceUV_bareSelections r q f}) (j : Fin f ⊕ Fin q)
    (h : ℤ) (M : ℕ) (S : Finset (ForestPair (Fin (r+q))))
    (H : ContractionHistory (referenceUV_bareSelectedCoefficient L v χ s j).contractedPairs
      S.toList.length) (x : ReferenceUVBarePositions r q) : ℂ :=
  let A := referenceUV_bareSelectedCoefficient L v χ s j
  referenceUV_markedDensity A.occurrences id id (A.retainedProbes x)
    (nativeUVC3OccurrenceCovariance L hL h M A.blackChirality A.whiteChirality
      (A.blackPosition x) (A.whitePosition x)) A.monomial S H

/-- Each bare density contributes two occurrences at its site. The
contracted endpoint phases therefore give the outgoing character,
with the retained slots counted separately even at equal positions. -/
theorem nativeUVC3BareMarkedDensity_add_siteImages
    {r q f : ℕ} (L : ℝ) (hL : 0 < L)
    (v : ReferenceUVSquareTorus L → ℂ) (χ : Fin q → Bool)
    (s : {s // s ∈ referenceUV_bareSelections r q f}) (j : Fin f ⊕ Fin q)
    (h : ℤ) (M : ℕ) (S : Finset (ForestPair (Fin (r+q))))
    (H : ContractionHistory (referenceUV_bareSelectedCoefficient L v χ s j).contractedPairs
      S.toList.length)
    (x : ReferenceUVBarePositions r q) (a : Fin (2*r+q) → ℤ × ℤ) :
    nativeUVC3BareMarkedDensity L hL v χ s j h M S H
      (fun i => x i + referenceUV_imageDisplacement L (a i)) =
      referenceUV_liftSign (a ∘ referenceUV_bareOutputSites s) *
        nativeUVC3BareMarkedDensity L hL v χ s j h M S H x := by
  let role := referenceUV_bareRole s.val
  let k := firstTreeRoleCount role .fastBlack
  have hs := (Finset.mem_filter.mp s.property).2
  let e := (firstTreeBalancedRoleEnum role hs.1).trans
    (jetKernelOneStepInputEnum (referenceUV_bareDegree r q)).symm
  let site := referenceUV_bareSite ∘ e
  let b := fun i : Fin k => site (Fin.castAdd _ (Fin.castAdd k i))
  let w := fun i : Fin k => site (Fin.castAdd _ (Fin.natAdd k i))
  let B := ∏ i : Fin k, referenceDensityTorusImageSign (a (b i))
  let W := ∏ i : Fin k, referenceDensityTorusImageSign (a (w i))
  let E := ∏ i : Fin f, referenceDensityTorusImageSign
    (a (referenceUV_bareSite (referenceUV_bareRetainedSlot s i)))
  have hprod : B * W * E = 1 := by
    have hp := (Fintype.prod_equiv e _ (fun (z : JetKernelOneStepInputSlots
      (referenceUV_bareDegree r q)) => referenceDensityTorusImageSign
        (a (referenceUV_bareSite z))) (fun _ => rfl)).trans (referenceUV_bareSiteSign_prod a)
    rw [Fin.prod_univ_add, Fin.prod_univ_add] at hp
    have he : (∏ i : Fin (firstTreeRoleCount role .external),
        referenceDensityTorusImageSign (a (site (Fin.natAdd (k+k) i)))) = E := by
      apply Fintype.prod_equiv (finCongr hs.2)
      intro i
      simp only [referenceUV_bareRetainedSlot, Function.comp_apply, site, e,
        Equiv.trans_apply, finCongr_apply, Fin.cast_cast, Fin.cast_eq_self]
      rfl
    change B * W * (∏ i : Fin (firstTreeRoleCount role .external),
      referenceDensityTorusImageSign (a (site (Fin.natAdd (k+k) i)))) = 1 at hp
    rw [he] at hp
    exact hp
  have he : E ^ 2 = 1 := by
    rw [show E ^ 2 =
        ∏ i : Fin f, referenceDensityTorusImageSign
          (a (referenceUV_bareSite (referenceUV_bareRetainedSlot s i))) ^ 2 by
      simp only [E, pow_two, Finset.prod_mul_distrib]]
    simp [referenceUV_imageSign_sq]
  have hsign : B * W = E := by
    calc
      B * W = (B * W) * E ^ 2 := by rw [he, mul_one]
      _ = (B * W * E) * E := by ring
      _ = E := by rw [hprod, one_mul]
  dsimp only [nativeUVC3BareMarkedDensity]
  rw [show referenceUV_liftSign (a ∘ referenceUV_bareOutputSites s) = E from rfl]
  rw [← hsign]
  exact nativeUVC3MarkedDensity_add_images _ _ _ S H L hL h M _ _
    (x ∘ b) (x ∘ w) (a ∘ b) (a ∘ w)

/-- Restoring the common torus translation preserves all relative
covariances and gives the product of the retained image signs. -/
theorem nativeUVC3BareMarkedDensity_restoreLift
    {r q f : ℕ} (L : ℝ) [Fact (0 < L)] (hL : 0 < L)
    (v : ReferenceUVSquareTorus L → ℂ) (χ : Fin q → Bool)
    (s : {s // s ∈ referenceUV_bareSelections r q f}) (j : Fin f ⊕ Fin q)
    (h : ℤ) (M : ℕ) (S : Finset (ForestPair (Fin (r+q))))
    (H : ContractionHistory (referenceUV_bareSelectedCoefficient L v χ s j).contractedPairs
      S.toList.length)
    (p : ReferenceUVSquareTorus L × ReferenceUVBarePositions r q) :
    nativeUVC3BareMarkedDensity L hL v χ s j h M S H (referenceUV_restoreLift L p) =
      referenceUV_liftSign (referenceUV_restoreLiftImages L p ∘ referenceUV_bareOutputSites s) *
        nativeUVC3BareMarkedDensity L hL v χ s j h M S H p.2 := by
  let A := referenceUV_bareSelectedCoefficient L v χ s j
  let t := referenceUV_squareCellLift L p.1
  let y := fun i => p.2 i + t
  let a := referenceUV_restoreLiftImages L p
  have he : referenceUV_restoreLift L p = fun i => y i + referenceUV_imageDisplacement L (a i) :=
    funext (referenceUV_restoreLift_apply_eq_add_image L p)
  rw [he, nativeUVC3BareMarkedDensity_add_siteImages]
  congr 1
  have hc : nativeUVC3OccurrenceCovariance L hL h M A.blackChirality A.whiteChirality
        (A.blackPosition y) (A.whitePosition y) =
      nativeUVC3OccurrenceCovariance L hL h M A.blackChirality A.whiteChirality
        (A.blackPosition p.2) (A.whitePosition p.2) := by
    ext i k
    simp only [nativeUVC3OccurrenceCovariance, Matrix.of_apply]
    split_ifs
    · have hd : A.blackPosition y i - A.whitePosition y k =
          A.blackPosition p.2 i - A.whitePosition p.2 k :=
        add_sub_add_right_eq_sub _ _ _
      rw [hd]
    · rfl
  change referenceUV_markedDensity A.occurrences id id (A.retainedProbes y)
      (nativeUVC3OccurrenceCovariance L hL h M A.blackChirality A.whiteChirality
        (A.blackPosition y) (A.whitePosition y)) A.monomial S H = _
  rw [hc]
  rfl

/-- The C.3 band is a finite sum of continuous Fourier phases. -/
theorem nativeUVC3SpatialBand_continuous (L : ℝ) (hL : 0 < L) (h : ℤ) (M : ℕ) (ω : Bool) :
    Continuous (nativeUVC3SpatialBand L hL h M ω) := by
  unfold nativeUVC3SpatialBand
  refine continuous_const.mul (continuous_finsetSum _ fun k _ => continuous_const.mul ?_)
  apply Complex.continuous_exp.comp
  unfold referenceDensityTorusRawFourierPhase
  fun_prop

/-- The marked density is continuous even where some of its sites coincide. -/
theorem nativeUVC3BareMarkedDensity_continuous
    {r q f : ℕ} [Nonempty (Fin (r+q))]
    (L : ℝ) (hL : 0 < L) (v : ReferenceUVSquareTorus L → ℂ) (χ : Fin q → Bool)
    (s : {s // s ∈ referenceUV_bareSelections r q f}) (j : Fin f ⊕ Fin q)
    (h : ℤ) (M : ℕ) (S : Finset (ForestPair (Fin (r+q)))) (hS : S ∈ wickSpanningTrees)
    (H : ContractionHistory (referenceUV_bareSelectedCoefficient L v χ s j).contractedPairs
      S.toList.length) :
    Continuous (nativeUVC3BareMarkedDensity L hL v χ s j h M S H) := by
  let A := referenceUV_bareSelectedCoefficient L v χ s j
  let C := fun x => nativeUVC3OccurrenceCovariance L hL h M A.blackChirality A.whiteChirality
    (A.blackPosition x) (A.whitePosition x)
  have hc (i k : Fin A.contractedPairs) : Continuous (fun x => C x i k) := by
    have hb : Continuous (fun x => A.blackPosition x i) := continuous_apply _
    have hw : Continuous (fun x => A.whitePosition x k) := continuous_apply _
    simp only [C, nativeUVC3OccurrenceCovariance, Matrix.of_apply]
    split_ifs
    · exact ((nativeUVC3SpatialBand_continuous L hL h M _).comp (hb.sub hw)).neg
    · exact continuous_const
  exact referenceUV_markedDensity_continuous A.occurrences (A.retainedProbes 0)
    A.monomial C hc S hS H

end TiltedIsing.Impl.Reference
