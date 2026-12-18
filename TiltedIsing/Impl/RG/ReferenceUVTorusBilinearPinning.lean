-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferenceUVTorusBilinearCoefficients
public import TiltedIsing.Impl.RG.ReferenceUVTorusRestoredTests
import all TiltedIsing.Impl.RG.ReferenceUVTorusRestoredTests
import Mathlib.Tactic

/-! # Restoring translation for mixed bilinears

The image character depends on the retained occurrences. It is independent
of the two chiralities assigned to a source vertex.
-/

public section

open MeasureTheory
open scoped BigOperators

namespace TiltedIsing.Impl.RG

open Classical Grassmann

/-- A selected marked density transforms by precisely the outgoing
fermion character when each bare site chooses a new image. -/
theorem referenceUV_bilinearMarkedDensity_add_siteImages
    {r q f : ℕ} (L : ℝ) (hL : 0 < L)
    (v : ReferenceUVSquareTorus L → ℂ) (χ : ReferenceUVBilinearChiralities q)
    (s : {s // s ∈ referenceUV_bareSelections r q f}) (j : Fin f ⊕ Fin q)
    (M : ℕ) (h : ℤ) (n : ℕ)
    (S : Finset (ForestPair (Fin (r+q))))
    (H : ContractionHistory (referenceUV_bilinearSelectedCoefficient L v χ s j).contractedPairs
      S.toList.length)
    (x : ReferenceUVBarePositions r q) (a : Fin (2*r+q) → ℤ × ℤ) :
    let A := referenceUV_bilinearSelectedCoefficient L v χ s j
    A.markedDensity L hL M h n S H (fun i => x i + referenceUV_imageDisplacement L (a i)) =
      referenceUV_liftSign (a ∘ Sum.elim
        (referenceUV_bareSite ∘ referenceUV_bareRetainedSlot s) referenceUV_bareSource) *
      A.markedDensity L hL M h n S H x := by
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
  dsimp only [ReferenceUVSelectedCoefficient.markedDensity]
  rw [show referenceUV_liftSign (a ∘ Sum.elim
      (referenceUV_bareSite ∘ referenceUV_bareRetainedSlot s) referenceUV_bareSource) = E from rfl]
  rw [← hsign]
  exact referenceUV_markedDensity_add_images _ _ _ S H L hL M h n _ _
    (x ∘ b) (x ∘ w) (a ∘ b) (a ∘ w)

/-- Restore absolute positions before the marked covariance is
evaluated. The density acquires the character of the output slots. -/
theorem referenceUV_bilinearMarkedDensity_restoreLift
    {r q f : ℕ} (L : ℝ) [Fact (0 < L)] (hL : 0 < L)
    (v : ReferenceUVSquareTorus L → ℂ) (χ : ReferenceUVBilinearChiralities q)
    (s : {s // s ∈ referenceUV_bareSelections r q f}) (j : Fin f ⊕ Fin q)
    (M : ℕ) (h : ℤ) (n : ℕ)
    (S : Finset (ForestPair (Fin (r+q))))
    (H : ContractionHistory (referenceUV_bilinearSelectedCoefficient L v χ s j).contractedPairs
      S.toList.length)
    (p : ReferenceUVSquareTorus L × ReferenceUVBarePositions r q) :
    let A := referenceUV_bilinearSelectedCoefficient L v χ s j
    A.markedDensity L hL M h n S H (referenceUV_restoreLift L p) =
      referenceUV_liftSign (referenceUV_restoreLiftImages L p ∘ referenceUV_bareOutputSites s) *
        A.markedDensity L hL M h n S H p.2 := by
  let A := referenceUV_bilinearSelectedCoefficient L v χ s j
  let t := referenceUV_squareCellLift L p.1
  let y := fun i => p.2 i + t
  let a := referenceUV_restoreLiftImages L p
  have he : referenceUV_restoreLift L p = fun i => y i + referenceUV_imageDisplacement L (a i) :=
    funext (referenceUV_restoreLift_apply_eq_add_image L p)
  change A.markedDensity L hL M h n S H (referenceUV_restoreLift L p) =
    referenceUV_liftSign (a ∘ referenceUV_bareOutputSites s) * A.markedDensity L hL M h n S H p.2
  rw [he, referenceUV_bilinearMarkedDensity_add_siteImages]
  congr 1
  unfold ReferenceUVSelectedCoefficient.markedDensity
  congr 1
  ext i k
  simp only [referenceUV_torusOccurrenceCovariance, Matrix.of_apply]
  split_ifs
  · have hd : A.blackPosition y i - A.whitePosition y k =
        A.blackPosition p.2 i - A.whitePosition p.2 k :=
      add_sub_add_right_eq_sub _ _ _
    rw [hd]
  · rfl

/-- A traced product of phases with the character can be paired on
the full common lift or on the pinned chart. The covariance supplies
exactly the same character, so the tested density is invariant. -/
theorem referenceUV_bilinearMarkedTest_fullLift_eq_area_mul_pinned
    {r q f : ℕ} (L : ℝ) [Fact (0 < L)] (hL : 0 < L)
    (v : ReferenceUVSquareTorus L → ℂ) (χ : ReferenceUVBilinearChiralities q)
    (s : {s // s ∈ referenceUV_bareSelections r q f}) (j : Fin f ⊕ Fin q)
    (M : ℕ) (h : ℤ) (n : ℕ)
    (S : Finset (ForestPair (Fin (r+q))))
    (H : ContractionHistory (referenceUV_bilinearSelectedCoefficient L v χ s j).contractedPairs
      S.toList.length)
    (T : ((Fin f ⊕ Fin q) → ℝ × ℝ) → ℂ)
    (hT : ∀ z t a, T (fun i => z i + t + referenceUV_imageDisplacement L (a i)) =
      referenceUV_liftSign a * T z) :
    let u := referenceUV_bareOutputSites s
    let P := referenceUV_barePotentialDensity (r := r) (q := q) L v
    let D := (referenceUV_bilinearSelectedCoefficient L v χ s j).markedDensity L hL M h n S H
    let F := fun x => T (x ∘ u) * (P x * D x)
    let full := Measure.pi fun _ : Fin (2*r+q) => volume.restrict (Metric.closedBall (0 : ℝ × ℝ) (L/2))
    Integrable F full →
      (∫ x, F x ∂full) = (L : ℂ)^2 * ∫ x, F x ∂referenceUV_bareHaarOnLift L (u j) := by
  dsimp only
  intro hF
  let u := referenceUV_bareOutputSites s
  let P := referenceUV_barePotentialDensity (r := r) (q := q) L v
  let D := (referenceUV_bilinearSelectedCoefficient L v χ s j).markedDensity L hL M h n S H
  let F := fun x => T (x ∘ u) * (P x * D x)
  have hInv (p : ReferenceUVSquareTorus L × ReferenceUVBarePositions r q) :
      F (referenceUV_restoreLift L p) = F p.2 := by
    let a := referenceUV_restoreLiftImages L p ∘ u
    have hP : P (referenceUV_restoreLift L p) = P p.2 :=
      referenceUV_barePotentialDensity_restoreLift L v p
    have hD : D (referenceUV_restoreLift L p) = referenceUV_liftSign a * D p.2 :=
      referenceUV_bilinearMarkedDensity_restoreLift L hL v χ s j M h n S H p
    have ht : T (referenceUV_restoreLift L p ∘ u) = referenceUV_liftSign a * T (p.2 ∘ u) := by
      rw [show referenceUV_restoreLift L p ∘ u =
        fun i => (p.2 ∘ u) i + referenceUV_squareCellLift L p.1 +
          referenceUV_imageDisplacement L (a i) from
        funext fun i => referenceUV_restoreLift_apply_eq_add_image L p (u i)]
      exact hT _ _ _
    change T (referenceUV_restoreLift L p ∘ u) *
      (P (referenceUV_restoreLift L p) * D (referenceUV_restoreLift L p)) = _
    rw [hP, hD, ht]
    calc
      _ = (referenceUV_liftSign a * referenceUV_liftSign a) * F p.2 := by dsimp [F]; ring
      _ = _ := by rw [liftSign_mul_self, one_mul]
  exact referenceUV_integral_fullLift_eq_area_mul_pinned_of_invariant L (u j) F hF hInv

end TiltedIsing.Impl.RG
