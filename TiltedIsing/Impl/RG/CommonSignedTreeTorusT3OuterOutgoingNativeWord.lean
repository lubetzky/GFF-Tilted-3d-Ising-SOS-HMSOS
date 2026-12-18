-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3OuterSiteEmission
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3OuterOutgoingWordMass
import TiltedIsing.Impl.RG.FirstTreesPatchCovariance
import TiltedIsing.Impl.RG.FirstStepFamilyExternalUniform
import Mathlib.Tactic

/-! # Colour balance on the original UV emitted occurrences -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Lozenge

private theorem patternEdgeList_charge_sum {T : RGTorusShape} (es : List (RGTorusEdgeOrbit T)) :
    ((es.flatMap torusFirstTreesPatternEdgeWord).map
      (fun j => if j.2 = 0 then (1 : ℤ) else -1)).sum = 0 := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    simp [List.flatMap_cons, List.map_append, List.sum_append, torusFirstTreesPatternEdgeWord, ih]

/-- The original UV history removes equally many fast occurrences of
each colour from the paired edge words. Its remaining ordered slots
have equal colour counts, even if several original occurrences have
the same quotient position. -/
theorem physicalT3_outerEmittedColour_balanced
    {T : RGTorusShape} {J : Finset (RGTorusEdgeOrbit T)} {k n : ℕ}
    (h : PhysicalTorusOuterHistory J k n) :
    let word := physicalTorusOuterWords h.1
    let label := firstTreeInputSlotLabel word
    let role := firstTreeChoiceRole (fun j => (label j).2 != 0) h.2.1.val
    let colour (i : Fin (physicalT3OuterEmittedDegree h)) :=
      (label (firstTreeRoleExternalSlot role h.2.1.property i)).2
    (Finset.univ.filter (fun i => colour i = 0)).card =
      (Finset.univ.filter (fun i => colour i ≠ 0)).card := by
  intro word label role colour
  let charge (c : Fin 2) : ℤ := if c = 0 then 1 else -1
  have htotal : (∑ i, charge (label i).2) = 0 := by
    let e := firstTreeInputSlotEnum word
    rw [show (∑ i, charge (label i).2) =
      ∑ j : FirstTreeInputSlot word, charge ((word j.1).get j.2).2 from
      Fintype.sum_equiv e _ _ (fun _ => rfl), Fintype.sum_sigma]
    apply Finset.sum_eq_zero
    intro v _
    rw [show (∑ j : Fin (word v).length, charge ((word v).get j).2) =
        ((word v).map (fun u => charge u.2)).sum from
      Fin.sum_univ_fun_getElem (word v) (fun u => charge u.2)]
    exact patternEdgeList_charge_sum (torusFirstTreesInputPattern (h.1 v)).1.toList
  have hB (i : Fin (firstTreeRoleCount role .fastBlack)) :
      charge (label (firstTreeRoleBlackSlot role h.2.1.property i)).2 = -1 := by
    have hc := firstTreeChoiceRole_black_colour (fun j => (label j).2 != 0) h.2.1.val _
      (firstTreeRoleBlackSlot_role role h.2.1.property i)
    simp only [bne_iff_ne] at hc
    simp only [charge, ite_eq_right hc]
  have hW (i : Fin (firstTreeRoleCount role .fastBlack)) :
      charge (label (firstTreeRoleWhiteSlot role h.2.1.property i)).2 = 1 := by
    have hc := firstTreeChoiceRole_white_colour (fun j => (label j).2 != 0) h.2.1.val _
      (firstTreeRoleWhiteSlot_role role h.2.1.property i)
    have he : (label (firstTreeRoleWhiteSlot role h.2.1.property i)).2 = 0 := by simpa using hc
    simp only [charge, he, ite_true]
  have hsplit := Fintype.sum_equiv (firstTreeBalancedRoleEnum role h.2.1.property)
    (fun i => charge (label (firstTreeBalancedRoleEnum role h.2.1.property i)).2)
    (fun i => charge (label i).2) (fun _ => rfl)
  rw [htotal, Fin.sum_univ_add, Fin.sum_univ_add] at hsplit
  change ((∑ i, charge (label (firstTreeRoleBlackSlot role h.2.1.property i)).2) +
      (∑ i, charge (label (firstTreeRoleWhiteSlot role h.2.1.property i)).2)) +
      (∑ i, charge (colour i)) = 0 at hsplit
  simp only [hB, hW, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, mul_neg, mul_one, neg_add_cancel, zero_add] at hsplit
  rw [show (∑ i, charge (colour i)) =
      ((Finset.univ.filter (fun i => colour i = 0)).card : ℤ) -
        ((Finset.univ.filter (fun i => colour i ≠ 0)).card : ℤ) by
      simp [charge, Finset.sum_ite, sub_eq_add_neg]] at hsplit
  omega

/-- Weighted joint mass at a choice of outgoing site and image for each
labelled external occurrence of the original UV history. The normalized
line weights include the signed dual's field units through their moduli. -/
@[expose] noncomputable def physicalT3OuterOutgoingNativeWordMass
    {T : RGTorusShape} (cut : TorusFirstStepCutoff) (a : ℝ) (y : Fin 3 → ℂ) (r : ℝ)
    {J : Finset (RGTorusEdgeOrbit T)} {k n : ℕ} (h : PhysicalTorusOuterHistory J k n)
    (o : (HexCoord ⧸ rgPeriodLattice T.basis) → HexCoord)
    (p : Fin (physicalT3OuterEmittedDegree h) →
      (HexCoord ⧸ rgPeriodLattice T.basis) × torusFirstStepModePeriodLattice T) : ℝ :=
  let word := physicalTorusOuterWords h.1
  let label := firstTreeInputSlotLabel word
  let role := firstTreeChoiceRole (fun j => (label j).2 != 0) h.2.1.val
  let rB := r / Real.sqrt cut.cutoff.d.val
  let rW := r * Real.sqrt cut.cutoff.d.val
  ∏ i, let input := label (firstTreeRoleExternalSlot role h.2.1.property i)
    let x := o (rgBerezinCoordinateIndex T input.1)
    let c := input.2
    let z := o (p i).1
    let γ := (p i).2
    ‖physicalT3OuterOutgoingSiteUnit T y rB rW (decide (c = 0))‖ *
      (firstIntegrationSpatialWeight a (torusFirstStepModeCoordinates (if c = 0 then z - x else x - z) + γ.val) *
        ‖physicalTorusOuterOutgoingImage cut y r c x (z, c = 0) γ‖)

/-- A prescribed weighted planar norm transfers exactly through the
quotient output sites, relative images and colour conversion on a
native UV history. This counts each original occurrence separately. -/
theorem physicalT3_outerOutgoingNativeWord_mass_of_weightedSummable
    {T : RGTorusShape} (cut : TorusFirstStepCutoff) (a : ℝ) (y : Fin 3 → ℂ) (r : ℝ) (hr : r ≠ 0)
    {J : Finset (RGTorusEdgeOrbit T)} {k n : ℕ} (h : PhysicalTorusOuterHistory J k n)
    (o : (HexCoord ⧸ rgPeriodLattice T.basis) → HexCoord)
    (ho : ∀ q, (o q : HexCoord ⧸ rgPeriodLattice T.basis) = q)
    (hf : Summable (fun x => firstIntegrationSpatialWeight a x *
      ‖firstIntegrationExternalKernel cut.cutoff.weights cut.profile.toFun (2 * cut.cutoff.d.val) 0 x‖)) :
    let f := firstIntegrationExternalKernel cut.cutoff.weights cut.profile.toFun (2 * cut.cutoff.d.val) 0
    let row := physicalT3OuterOutgoingNativeWordMass cut a y r h o
    Summable row ∧ (∑' p, row p) = firstStepPlanarWeightedNorm a f ^ physicalT3OuterEmittedDegree h := by
  let word := physicalTorusOuterWords h.1
  let label := firstTreeInputSlotLabel word
  let role := firstTreeChoiceRole (fun j => (label j).2 != 0) h.2.1.val
  let d := physicalT3OuterEmittedDegree h
  let input (i : Fin d) := label (firstTreeRoleExternalSlot role h.2.1.property i)
  let x (i : Fin d) := o (rgBerezinCoordinateIndex T (input i).1)
  let colour (i : Fin d) := (input i).2
  exact physicalT3_outerOutgoingWord_mass_of_weightedSummable cut a hf T y r hr d x colour
    (physicalT3_outerEmittedColour_balanced h) o ho

/-- For the fixed outer profile, the normalized native UV output word
has a spatial bound with constants chosen before the cutoff radius,
weight, torus and twist. The spatial exponent can use any part of the
available scale-dependent reserve. -/
theorem physicalT3_outerOutgoingNativeWord_mass_of_profile (profile : FirstParametersProfile) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ (cut : TorusFirstStepCutoff), cut.profile = profile →
      ∀ a : ℝ, a ≤ c * Real.sqrt (2 * cut.cutoff.d.val) / 2 →
      ∀ (T : RGTorusShape) (y : Fin 3 → ℂ) (r : ℝ), r ≠ 0 →
      ∀ {J : Finset (RGTorusEdgeOrbit T)} {k n : ℕ} (h : PhysicalTorusOuterHistory J k n)
        (o : (HexCoord ⧸ rgPeriodLattice T.basis) → HexCoord)
        (_ho : ∀ q, (o q : HexCoord ⧸ rgPeriodLattice T.basis) = q),
      let row := physicalT3OuterOutgoingNativeWordMass cut a y r h o
      Summable row ∧ (∑' p, row p) ≤ C ^ physicalT3OuterEmittedDegree h := by
  obtain ⟨C, c, hC, hc, hbound⟩ :=
    firstIntegrationExternalKernel_bounds_uniform profile.gevrey profile.support
  refine ⟨C, c, hC, hc, ?_⟩
  intro cut hprofile a ha T y r hr J k n h o ho row
  have hd : 0 < 2 * cut.cutoff.d.val := mul_pos (by norm_num) cut.cutoff.d.property
  have hhalf : 2 * cut.cutoff.d.val ≤ 1 := by linarith [cut.radius_le_half]
  obtain ⟨_, hs, hb⟩ := hbound cut.cutoff.weights (2 * cut.cutoff.d.val) hd hhalf 0 a ha
  have hsum := physicalT3_outerOutgoingNativeWord_mass_of_weightedSummable cut a y r hr h o ho
    (by simpa only [hprofile] using hs)
  refine ⟨hsum.1, ?_⟩
  rw [hsum.2]
  let f := firstIntegrationExternalKernel cut.cutoff.weights cut.profile.toFun (2 * cut.cutoff.d.val) 0
  have hmass : firstStepPlanarWeightedNorm a f ≤ C := by
    change firstIntegrationExternalWeightedL1 a f ≤ C
    simpa only [f, hprofile, Fin.val_zero, pow_zero, mul_one] using hb
  exact pow_le_pow_left₀ (tsum_nonneg (fun _ => mul_nonneg (Real.exp_nonneg _) (norm_nonneg _)))
    hmass _

end TiltedIsing.Impl.RG.Packet3
