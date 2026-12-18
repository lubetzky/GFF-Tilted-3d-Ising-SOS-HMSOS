-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17NativePlaneTopCanonicalSectors
import all TiltedIsing.Impl.Reference.GMT17NativePlaneTopCanonicalSectors
import TiltedIsing.Impl.Reference.GMT17NativePlaneTopContourSummability
import TiltedIsing.Impl.Reference.GMT17NativePlaneTopLeadingOrders
import all TiltedIsing.Impl.Reference.GMT17NativePlaneBareKernels
import Mathlib.Tactic

/-! # Canonical sextic contours in the quadratic quartic coefficient

The two orientations are resolved at this fixed bare degree. Each
orientation has finite rooted placements and its own signed
determinant average. The vertical bond factor remains explicit.
-/

@[expose] public section

namespace TiltedIsing.Impl.Reference.GMT17Native

open Classical

/-- The bare six-slot contour in each of the two orientations. -/
def planeTopSexticOffsets (b : Bool) : PlaneSlot (fun _ : Fin 1 => 2) → Position :=
  fun j => contourOffset b 3 j.2

private noncomputable def planeTopSexticActivity (b : Bool) : ℂ :=
  (-1 / 32 ^ 2 : ℂ) * bondPrefactor b ^ 3

private noncomputable def planeTopSexticPart (b : Bool) : PlaneKernel
  | 2, v => planeTopSexticActivity b * ∑ i : Fin 6,
      planeBareWordKernel (fun j => (v 0).1 - contourOffset b 3 i + contourOffset b 3 j) v
  | _, _ => 0

private theorem planeTopSexticPart_restored (b : Bool) (i : Fin 1) (v : Fin 6 → Leg) :
    planeTopSexticPart b 2 v * (∏ j, fermiPhase (v j).2 (v j).1) =
      planeTopSexticActivity b *
        planeTopRestoredBareContour (fun j => planeTopSexticOffsets b ⟨i, j⟩) 0 v := by
  simp only [planeTopSexticPart, planeTopRestoredBareContour, planeTopSexticOffsets, mul_assoc]

private theorem planeTopSexticPart_sum (v : Fin 6 → Leg) :
    planeBareUnit 2 v = planeTopSexticPart false 2 v + planeTopSexticPart true 2 v := by
  have hunit : bareCoordinate (plaquetteParameter 1) = 1 :=
    bareCoordinate_plaquetteParameter (by norm_num)
  simp only [planeBareUnit, planeBare, hunit, planeBareHigherKernel, Fintype.sum_bool,
    planeTopSexticPart, planeTopSexticActivity, plaquetteActivity, Complex.ofReal_one]
  ring

private theorem sexticLeadingRestricted :
    (∑' x : PlaneTopQuarticProbe, ∑' D : PlaneWickDatum 1 1,
      if D.degree 0 = 2 then planeTopQuarticWeight x *
        planeWickTerm (planeCovariance 0 0) planeBareUnit (planeTopQuarticProbe x) D else 0) =
      ∑' i : PlaneTopQuarticProbe × {D : PlaneWickDatum 1 1 // D.degree = fun _ => 2},
        planeTopQuarticWeight i.1 *
          planeWickTerm (planeCovariance 0 0) planeBareUnit (planeTopQuarticProbe i.1) i.2.val := by
  obtain ⟨ρ, hρ, _, hq⟩ := planeTopReadouts_has_summable_majorants
  have hsum := planeTopSector_summable (m := 1) planeTopQuarticProbe planeTopQuarticWeight
    (s := 0) (k := 2) (fun _ => 2) (by simp) hρ hq
  let f (x : PlaneTopQuarticProbe) (D : PlaneWickDatum 1 1) := planeTopQuarticWeight x *
    planeWickTerm (planeCovariance 0 0) planeBareUnit (planeTopQuarticProbe x) D
  calc
    _ = ∑' x : PlaneTopQuarticProbe, ∑' D : PlaneWickDatum 1 1,
        if D.degree = (fun _ => 2) then f x D else 0 :=
      tsum_congr (fun x => tsum_congr (fun D => if_congr (fixedDegree_one D) rfl rfl))
    _ = _ := planeTopSector_tsum f (fun D => D.degree = fun _ => 2) hsum

private theorem planeTopSexticLeadingPart_hasSum (b : Bool) :
    HasSum (fun i : PlaneTopQuarticProbe × {D : PlaneWickDatum 1 1 // D.degree = fun _ => 2} =>
      planeTopQuarticWeight i.1 * planeWickTerm (planeCovariance 0 0) (planeTopSexticPart b)
        (planeTopQuarticProbe i.1) i.2.val)
    ((24 : ℂ)⁻¹ * planeTopSexticActivity b *
      ∑' q : PlaneTopContourDatum (fun _ : Fin 1 => 2) 1,
        planeTopContourTerm (planeCovariance 0 0) (planeTopSexticOffsets b)
          planeTopOrderedQuarticWeight (fun _ => 1) q) := by
  have hs : Summable (fun q : PlaneTopContourDatum (fun _ : Fin 1 => 2) 1 =>
      planeTopContourTerm (planeCovariance 0 0) (planeTopSexticOffsets b)
        planeTopOrderedQuarticWeight (fun _ => 1) q) :=
    (planeTopContourOne_norm_summable (m := 1) (planeCovariance 0 0) (planeTopSexticOffsets b)
      planeTopOrderedQuarticWeight planeTopOrderedQuarticWeight_zero_of_unpinned).of_norm
  have h := planeTopContourReadout_hasSum_of_summable (s := 0) (m := 1) (degree := fun _ => 2)
    (planeCovariance 0 0) (planeCovariance_skew_of_norm_lt_one 0 (by simp)) (planeTopSexticPart b)
    (planeTopSexticOffsets b) (fun _ => contourOffset_injective b 3)
    (fun _ => planeTopSexticActivity b) (planeTopSexticPart_restored b) (by decide)
    planeTopQuarticProbe planeTopQuarticProbe_injective planeTopQuarticWeight planeTopOrderedQuarticWeight
    planeTopOrderedQuarticWeight_eq planeTopOrderedQuarticWeight_zero_of_not_probe hs
  change HasSum _ ((((2 * (1 + 1)).factorial : ℂ)⁻¹ *
    (∏ _ : Fin 1, planeTopSexticActivity b)) * _) at h
  rw [Fin.prod_univ_one] at h
  norm_num only [show (2 * (1 + 1)).factorial = 24 by decide, Nat.cast_ofNat] at h
  simpa only [one_div] using h

private theorem planeTopSexticWickTerm_split (w : Fin 4 → Leg) (D : PlaneWickDatum 1 1)
    (hD : D.degree = fun _ => 2) :
    planeWickTerm (planeCovariance 0 0) planeBareUnit w D =
      planeWickTerm (planeCovariance 0 0) (planeTopSexticPart false) w D +
      planeWickTerm (planeCovariance 0 0) (planeTopSexticPart true) w D := by
  obtain ⟨degree, e, v⟩ := D
  change degree = (fun _ => 2) at hD
  subst degree
  let D : PlaneWickDatum 1 1 := ⟨fun _ => 2, e, v⟩
  change planeWickTerm (planeCovariance 0 0) planeBareUnit w D = _
  simp only [planeWickTerm, Fin.prod_univ_one]
  split_ifs
  · simp
  · have h : planeBareUnit (D.degree 0) (fun b => planeDatumLeg D w ⟨0, b⟩) =
        planeTopSexticPart false (D.degree 0) (fun b => planeDatumLeg D w ⟨0, b⟩) +
        planeTopSexticPart true (D.degree 0) (fun b => planeDatumLeg D w ⟨0, b⟩) :=
      planeTopSexticPart_sum _
    rw [h]
    ring

/-- The canonical signed sum for the one-contour part of the
actual quadratic quartic coefficient, with both orientations. -/
theorem planeTopSexticEllCoeff_eq_canonical :
    (∑' x : PlaneTopQuarticProbe, ∑' D : PlaneWickDatum 1 1,
      if D.degree 0 = 2 then planeTopQuarticWeight x *
        planeWickTerm (planeCovariance 0 0) planeBareUnit (planeTopQuarticProbe x) D else 0) =
    (∑ b : Bool, (24 : ℂ)⁻¹ * ((-1 / 32 ^ 2 : ℂ) * bondPrefactor b ^ 3) *
      ∑' q : PlaneTopContourDatum (fun _ : Fin 1 => 2) 1,
        planeTopContourTerm (planeCovariance 0 0) (planeTopSexticOffsets b)
          planeTopOrderedQuarticWeight (fun _ => 1) q) := by
  rw [sexticLeadingRestricted, Fintype.sum_bool]
  have h := (planeTopSexticLeadingPart_hasSum true).add (planeTopSexticLeadingPart_hasSum false)
  refine (h.congr_fun (fun i => ?_)).tsum_eq
  rw [planeTopSexticWickTerm_split _ _ i.2.property, mul_add]
  exact add_comm _ _

/-- The quadratic fast quartic readout is the sum of the canonical
sextic and two-plaquette orders, with their outgoing and insertion
normalizations kept explicit. -/
theorem planeTopQuadraticEllCoeff_eq_canonical :
    planeTopQuadraticEllCoeff =
      (∑ b : Bool, (24 : ℂ)⁻¹ * ((-1 / 32 ^ 2 : ℂ) * bondPrefactor b ^ 3) *
        ∑' q : PlaneTopContourDatum (fun _ : Fin 1 => 2) 1,
          planeTopContourTerm (planeCovariance 0 0) (planeTopSexticOffsets b)
            planeTopOrderedQuarticWeight (fun _ => 1) q) +
      ((2 * 16 ^ 2 * 24 : ℂ)⁻¹) *
        ∑' q : PlaneTopContourDatum (fun _ : Fin 2 => 1) 1,
          planeTopContourTerm (planeCovariance 0 0) (planeTopPlaquetteOffsets 1)
            planeTopOrderedQuarticWeight (fun _ => 1) q := by
  obtain ⟨ρ, hρ, _, hq⟩ := planeTopReadouts_has_summable_majorants
  have h1 := planeTopSector_summable (m := 1) planeTopQuarticProbe planeTopQuarticWeight
    (s := 0) (k := 2) (fun _ => 2) (by simp) hρ hq
  have h2 := planeTopSector_summable (m := 1) planeTopQuarticProbe planeTopQuarticWeight
    (s := 1) (k := 2) (fun _ => 1) (by simp) hρ hq
  let X (x : PlaneTopQuarticProbe) := ∑' D : PlaneWickDatum 1 1,
    if D.degree 0 = 2 then planeTopQuarticWeight x *
      planeWickTerm (planeCovariance 0 0) planeBareUnit (planeTopQuarticProbe x) D else 0
  let P (x : PlaneTopQuarticProbe) := ∑' D : PlaneWickDatum 2 1,
    if D.degree 0 = 1 ∧ D.degree 1 = 1 then planeTopQuarticWeight x * (2 : ℂ)⁻¹ *
      planeWickTerm (planeCovariance 0 0) planeBareUnit (planeTopQuarticProbe x) D else 0
  have hX : Summable X :=
    h1.prod.congr fun x => tsum_congr fun D => if_congr (fixedDegree_one D).symm rfl rfl
  have hP : Summable P := by
    refine (h2.prod.mul_left (2 : ℂ)⁻¹).congr fun x => ?_
    rw [← tsum_mul_left]
    apply tsum_congr
    intro D
    dsimp only
    rw [if_congr (fixedDegree_pair D).symm rfl rfl]
    split_ifs <;> ring
  calc
    _ = (∑' x, (X x + P x)) := planeTopQuadraticEllCoeff_eq_sextic_add_pair
    _ = (∑' x, X x) + (∑' x, P x) := hX.tsum_add hP
    _ = _ := congrArg₂ (· + ·) planeTopSexticEllCoeff_eq_canonical planeTopPairEllCoeff_eq_canonical

end TiltedIsing.Impl.Reference.GMT17Native
