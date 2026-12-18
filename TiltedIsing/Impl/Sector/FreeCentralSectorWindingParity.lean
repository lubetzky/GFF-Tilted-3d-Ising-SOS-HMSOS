-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Sector.FreeCentralSectorSignedGrid
public import TiltedIsing.External.HoneycombTorusParitySign

import TiltedIsing.Impl.Lozenge.TorusMatching
import TiltedIsing.Impl.Lozenge.TorusHeight
import TiltedIsing.Impl.RG.TorusFatTransformationLocality

/-! # Height periods and winding parities on the free torus -/

@[expose] public section

namespace TiltedIsing.Impl.RG

open TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Dimers
open scoped BigOperators Classical

noncomputable section

private abbrev Cell (T : RGTorusShape) := HexCoord ⧸ rgPeriodLattice T.basis

private def cellRep (T : RGTorusShape) : Cell T → HexCoord :=
  Function.surjInv (QuotientAddGroup.mk'_surjective (rgPeriodLattice T.basis))

private theorem cellRep_spec (T : RGTorusShape) (q : Cell T) :
    QuotientAddGroup.mk' (rgPeriodLattice T.basis) (cellRep T q) = q :=
  Function.surjInv_eq _ q

private def heightDrift {T : RGTorusShape}
    (m : PeriodicHoneycombMatching (rgPeriodLattice T.basis)) (v : HexCoord) (q : Cell T) : ℤ :=
  matchingHeight m (cellRep T q + v) - matchingHeight m (cellRep T q)

private theorem heightDrift_lift {T : RGTorusShape}
    (m : PeriodicHoneycombMatching (rgPeriodLattice T.basis)) (v x : HexCoord) :
    heightDrift m v (QuotientAddGroup.mk' (rgPeriodLattice T.basis) x) =
      matchingHeight m (x + v) - matchingHeight m x := by
  let q := QuotientAddGroup.mk' (rgPeriodLattice T.basis)
  let y := cellRep T (q x)
  let d := y - x
  have hd : d ∈ rgPeriodLattice T.basis := by
    apply (QuotientAddGroup.eq_zero_iff d).mp
    change q (y - x) = 0
    rw [map_sub, show q y = q x from cellRep_spec T (q x), sub_self]
  change matchingHeight m (y + v) - matchingHeight m y = _
  have hy : x + d = y := by dsimp [d]; abel
  rw [← hy, add_right_comm x d v, matchingHeight_translate m d hd,
    matchingHeight_translate m d hd]
  ring

private def heightDriftSum {T : RGTorusShape}
    (m : PeriodicHoneycombMatching (rgPeriodLattice T.basis)) : HexCoord →+ ℤ where
  toFun v := ∑ q : Cell T, heightDrift m v q
  map_zero' := by simp [heightDrift]
  map_add' u v := by
    let qmap := QuotientAddGroup.mk' (rgPeriodLattice T.basis)
    have h (q : Cell T) :
        heightDrift m (u + v) q = heightDrift m u q + heightDrift m v (q + qmap u) := by
      rw [show q + qmap u = qmap (cellRep T q + u) by rw [map_add, cellRep_spec],
        heightDrift_lift]
      simp only [heightDrift, add_assoc]
      ring
    simp_rw [h, Finset.sum_add_distrib]
    congr 1
    exact Equiv.sum_comp (Equiv.addRight (qmap u)) (heightDrift m v)

private theorem heightDriftSum_period {T : RGTorusShape}
    (m : PeriodicHoneycombMatching (rgPeriodLattice T.basis))
    (v : rgPeriodLattice T.basis) :
    heightDriftSum m v = (Fintype.card (Cell T) : ℤ) * matchingHeight m v := by
  change (∑ q : Cell T, heightDrift m v q) = _
  simp [heightDrift, matchingHeight_translate m v v.2]

private theorem matchingOrientation_eq {T : RGTorusShape} (M : RGTorusPerfectEdgeMatching T)
    (hi : ∀ v, Function.Injective (quotientNeighbor (rgPeriodLattice T.basis) v))
    (v : QuotientHexVertex (rgPeriodLattice T.basis)) :
    (rgTorusPerfectMatchingToHoneycomb M).orientation v =
      rgTorusPerfectMatchingOrientationAt M v :=
  hi v ((rgTorusPerfectMatchingToHoneycomb M).orientation_spec v).symm

private def cellBlackEquiv (T : RGTorusShape) :
    Cell T ≃ RGTorusBlackVertex T where
  toFun q := ⟨(q, true), rfl⟩
  invFun v := v.1.1
  left_inv _ := rfl
  right_inv v := Subtype.ext (Prod.ext rfl v.2.symm)

private theorem sum_black_orientation {T : RGTorusShape}
    (M : RGTorusPerfectEdgeMatching T) (i : Fin 3) :
    (∑ q : Cell T, if rgTorusPerfectMatchingOrientationAt M (q, true) = i then (-1 : ℤ) else 0) =
      -(rgTorusPerfectMatchingOrientationCounts M i : ℤ) := by
  let e := (cellBlackEquiv T).trans (freeSectorEdgeEquiv M)
  calc
    _ = ∑ q : Cell T, if (e q).1.2 = i then (-1 : ℤ) else 0 := rfl
    _ = ∑ a : ↥(M.1), if a.1.2 = i then (-1 : ℤ) else 0 :=
      e.sum_comp (fun a : ↥(M.1) => if a.1.2 = i then (-1 : ℤ) else 0)
    _ = ∑ a ∈ M.1, if a.2 = i then (-1 : ℤ) else 0 :=
      Finset.sum_coe_sort M.1 (fun a => if a.2 = i then (-1 : ℤ) else 0)
    _ = _ := by
      rw [← Finset.sum_filter]
      simp [rgTorusPerfectMatchingOrientationCounts]

private theorem heightDriftSum_coordinates {T : RGTorusShape}
    (M : RGTorusPerfectEdgeMatching T)
    (hi : ∀ v, Function.Injective (quotientNeighbor (rgPeriodLattice T.basis) v)) :
    heightDriftSum (rgTorusPerfectMatchingToPeriodic M hi) (1, 0) =
      -(rgTorusPerfectMatchingOrientationCounts M 0 : ℤ) ∧
    heightDriftSum (rgTorusPerfectMatchingToPeriodic M hi) (0, 1) =
      -(rgTorusPerfectMatchingOrientationCounts M 1 : ℤ) := by
  let m := rgTorusPerfectMatchingToPeriodic M hi
  let h := rgTorusPerfectMatchingToHoneycomb M
  let σ := torusMatchingPerm h
  have hchoice (q : Cell T) (b : Bool) : m.val (cellRep T q, b) = h.orientation (q, b) := by
    change h.orientation (quotientHex (rgPeriodLattice T.basis) (cellRep T q, b)) = _
    rw [show quotientHex (rgPeriodLattice T.basis) (cellRep T q, b) = (q, b) from
      Prod.ext (cellRep_spec T q) rfl]
  constructor
  · change (∑ q : Cell T, heightDrift m (1, 0) q) = _
    simp only [heightDrift, matchingHeight_east, add_sub_cancel_left, matchingEastStep, blackVertex,
      hchoice, h, matchingOrientation_eq M hi]
    exact sum_black_orientation M 0
  · change (∑ q : Cell T, heightDrift m (0, 1) q) = _
    simp only [heightDrift, matchingHeight_north, add_sub_cancel_left, matchingNorthStep, whiteVertex,
      hchoice]
    rw [← Equiv.sum_comp σ (fun q => if h.orientation (q, false) = 1 then (-1 : ℤ) else 0)]
    have hmate (q : Cell T) : h.mate (q, true) = (σ q, false) := by
      apply Prod.ext rfl
      simp [h, rgTorusPerfectMatchingToHoneycomb, quotientNeighbor]
    simp only [← hmate, h.orientation_mate_of_injective hi, h, matchingOrientation_eq M hi]
    exact sum_black_orientation M 1

/-- Averaging the local height increments over a general finite quotient
gives the height period as the transverse pairing with the matching counts. -/
theorem freeSector_heightPeriod_mul_volume {T : RGTorusShape} (M : RGTorusPerfectEdgeMatching T)
    (hi : ∀ v, Function.Injective (quotientNeighbor (rgPeriodLattice T.basis) v))
    (v : rgPeriodLattice T.basis) :
    (Fintype.card (HexCoord ⧸ rgPeriodLattice T.basis) : ℤ) *
        rgTorusPerfectMatchingRootedHeight M hi v =
      -(v.val.1 * (rgTorusPerfectMatchingOrientationCounts M 0 : ℤ)) -
        v.val.2 * (rgTorusPerfectMatchingOrientationCounts M 1 : ℤ) := by
  let m := rgTorusPerfectMatchingToPeriodic M hi
  let F := heightDriftSum m
  have hc := heightDriftSum_coordinates M hi
  change _ * matchingHeight m v = _
  rw [← heightDriftSum_period m v]
  change F v = _
  calc
    F v = F (v.val.1 • ((1, 0) : HexCoord) + v.val.2 • ((0, 1) : HexCoord)) := by
      congr 1
      apply Prod.ext <;> simp
    _ = _ := by
      rw [map_add, map_zsmul, map_zsmul, show F (1, 0) = _ from hc.1, show F (0, 1) = _ from hc.2]
      change v.val.1 * -(rgTorusPerfectMatchingOrientationCounts M 0 : ℤ) +
        v.val.2 * -(rgTorusPerfectMatchingOrientationCounts M 1 : ℤ) = _
      ring

private theorem matchingPermutation_congr {T : RGTorusShape} (M : RGTorusPerfectEdgeMatching T) :
    rgBerezinMatchingPermutation M =
      (rgBerezinCoordinateIndex T).symm.permCongr
        (torusMatchingPerm (rgTorusPerfectMatchingToHoneycomb M)) := by
  let e := rgBerezinCoordinateIndex T
  apply Equiv.ext
  intro b
  rw [rgBerezinMatchingPermutation_apply]
  let a := rgBerezinMatchingEdgeChoice M b
  have ha := rgBerezinMatchingEdgeChoice_spec M b
  have hb : a.1.1 = (e b, true) := by
    apply Prod.ext
    · exact (Equiv.symm_apply_eq e).mp ha.2
    · exact a.1.2
  have hor : rgTorusPerfectMatchingOrientationAt M (e b, true) = a.2 := by
    unfold rgTorusPerfectMatchingOrientationAt
    congr 1
    refine rgTorusPerfectMatching_incident_edge_unique M
      (rgTorusPerfectMatchingIncidentEdge_mem M (e b, true)).1 ha.1
      (rgTorusPerfectMatchingIncidentEdge_mem M (e b, true)).2 ?_
    rw [← hb]
    exact Finset.mem_insert_self _ _
  change e.symm (rgTorusEdgeWhiteEndpoint a).1 =
    e.symm ((quotientNeighbor (rgPeriodLattice T.basis) (e b, true)
      (rgTorusPerfectMatchingOrientationAt M (e b, true))).1)
  rw [hor]
  change e.symm (quotientNeighbor (rgPeriodLattice T.basis) a.1.1 a.2).1 = _
  rw [hb]

private theorem heightPeriod_even_sub_of_winding {T : RGTorusShape}
    (M N : RGTorusPerfectEdgeMatching T)
    (hi : ∀ v, Function.Injective (quotientNeighbor (rgPeriodLattice T.basis) v))
    (hp₁ : Even ((freeSectorMatchingWinding M).1 - (freeSectorMatchingWinding N).1))
    (hp₂ : Even ((freeSectorMatchingWinding M).2 - (freeSectorMatchingWinding N).2))
    (v : rgPeriodLattice T.basis) :
    Even (rgTorusPerfectMatchingRootedHeight M hi v - rgTorusPerfectMatchingRootedHeight N hi v) := by
  let B := T.basis
  let V : ℤ := Fintype.card (Cell T)
  let D : ℤ := B.a * B.d - B.b * B.c
  have hV : V = |D| := by
    have hc := Fintype.card_congr (cellBlackEquiv T)
    have hv := freeSectorVolume_eq_abs_det T
    unfold freeSectorVolume at hv
    rw [← hc] at hv
    exact_mod_cast hv
  have hVne : V ≠ 0 := by
    exact Int.ofNat_ne_zero.mpr Fintype.card_ne_zero
  obtain ⟨j, k, hv⟩ := rgPeriodCoordinates_integer B v v.2
  have hv₁ : B.i₁₁ * (v.val.1 : ℝ) + B.i₁₂ * (v.val.2 : ℝ) = (j : ℝ) := congrArg Prod.fst hv
  have hv₂ : B.i₂₁ * (v.val.1 : ℝ) + B.i₂₂ * (v.val.2 : ℝ) = (k : ℝ) := congrArg Prod.snd hv
  have hvx : v.val.1 = j * B.a + k * B.b := by
    exact_mod_cast (show (v.val.1 : ℝ) = (j : ℝ) * B.a + (k : ℝ) * B.b by
      linear_combination (B.a : ℝ) * hv₁ + (B.b : ℝ) * hv₂ -
        (v.val.1 : ℝ) * B.left₁₁ - (v.val.2 : ℝ) * B.left₁₂)
  have hvy : v.val.2 = j * B.c + k * B.d := by
    exact_mod_cast (show (v.val.2 : ℝ) = (j : ℝ) * B.c + (k : ℝ) * B.d by
      linear_combination (B.c : ℝ) * hv₁ + (B.d : ℝ) * hv₂ -
        (v.val.1 : ℝ) * B.left₂₁ - (v.val.2 : ℝ) * B.left₂₂)
  have hheight (A : RGTorusPerfectEdgeMatching T) :
      V * rgTorusPerfectMatchingRootedHeight A hi v = D *
        (j * (freeSectorMatchingWinding A).2 - k * (freeSectorMatchingWinding A).1) := by
    let p := freeSectorMatchingWinding A
    have hdx : (rgTorusPerfectMatchingOrientationCounts A 1 : ℤ) =
        p.1 * B.a + p.2 * B.b := congrArg Prod.fst (freeSectorMatchingWinding_displacement A)
    have hdy : -(rgTorusPerfectMatchingOrientationCounts A 0 : ℤ) =
        p.1 * B.c + p.2 * B.d := congrArg Prod.snd (freeSectorMatchingWinding_displacement A)
    calc
      _ = v.val.1 * (-(rgTorusPerfectMatchingOrientationCounts A 0 : ℤ)) -
          v.val.2 * (rgTorusPerfectMatchingOrientationCounts A 1 : ℤ) := by
        rw [mul_neg]
        exact freeSector_heightPeriod_mul_volume A hi v
      _ = _ := by rw [hvx, hvy, hdx, hdy]; dsimp [D, p]; ring
  let delta := j * ((freeSectorMatchingWinding M).2 - (freeSectorMatchingWinding N).2) -
    k * ((freeSectorMatchingWinding M).1 - (freeSectorMatchingWinding N).1)
  let dh := rgTorusPerfectMatchingRootedHeight M hi v - rgTorusPerfectMatchingRootedHeight N hi v
  have he : V * dh = D * delta := by
    dsimp [dh, delta]
    linear_combination hheight M - hheight N
  have hd : Even delta := (hp₂.mul_left j).sub (hp₁.mul_left k)
  change Even dh
  by_cases hD : 0 ≤ D
  · rw [abs_of_nonneg hD] at hV
    rw [← hV] at he
    exact (mul_left_cancel₀ hVne he).symm ▸ hd
  · rw [abs_of_neg (lt_of_not_ge hD)] at hV
    have hD' : D = -V := by omega
    rw [hD', neg_mul, ← mul_neg] at he
    exact (mul_left_cancel₀ hVne he).symm ▸ hd.neg

/-- Statement — the parity sign used in the assembly in the proof of Lemma 5.41 [`lem:free-central-sector`]. The parity-sign input gives agreement of the
two determinant signs whenever both relative winding coordinates are even.
The linear change from winding to periods uses the exact signed period
determinant, and works for both orders of the period basis. -/
theorem freeSectorMatchingSign_eq_of_windingParity
    (hparity : HoneycombTorusParitySignInput) {T : RGTorusShape}
    (hi : ∀ v, Function.Injective (quotientNeighbor (rgPeriodLattice T.basis) v))
    (M N : RGTorusPerfectEdgeMatching T)
    (h₁ : Even ((freeSectorMatchingWinding M).1 - (freeSectorMatchingWinding N).1))
    (h₂ : Even ((freeSectorMatchingWinding M).2 - (freeSectorMatchingWinding N).2)) :
    rgBerezinMatchingSign M = rgBerezinMatchingSign N := by
  unfold rgBerezinMatchingSign
  rw [matchingPermutation_congr, matchingPermutation_congr,
    Equiv.Perm.sign_permCongr, Equiv.Perm.sign_permCongr]
  rw [hparity (rgPeriodLattice T.basis) hi
    (rgTorusPerfectMatchingToHoneycomb M) (rgTorusPerfectMatchingToHoneycomb N)
    (heightPeriod_even_sub_of_winding M N hi h₁ h₂)]

/-- The bounded-shape tori have distinct labelled neighbours once the
scale exceeds a constant depending only on the shape bound. -/
theorem freeSectorQuotientNeighbor_injective_of_shape (H : ℝ) :
    ∃ N₀ : ℕ, ∀ (T : RGTorusShape), N₀ ≤ (T.scale : ℕ) → rgTorusShapeNorm T ≤ H →
      ∀ v, Function.Injective (quotientNeighbor (rgPeriodLattice T.basis) v) := by
  let C := max H 1
  have hC : 0 < C := zero_lt_one.trans_le (le_max_right _ _)
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt (6 * C)
  refine ⟨N₀, fun T hN hT v i j hij => ?_⟩
  let qmap := QuotientAddGroup.mk' (rgPeriodLattice T.basis)
  have hq : qmap (honeycombOffset i) = qmap (honeycombOffset j) := by
    have h := congrArg Prod.fst hij
    rcases v with ⟨x, b⟩
    cases b
    · exact neg_injective (add_left_cancel h)
    · exact add_left_cancel h
  let d := honeycombOffset i - honeycombOffset j
  have hd : d ∈ rgPeriodLattice T.basis := by
    apply (QuotientAddGroup.eq_zero_iff d).mp
    change qmap (honeycombOffset i - honeycombOffset j) = 0
    rw [map_sub, hq, sub_self]
  by_contra hne
  have hdne : d ≠ 0 := by
    intro he
    have heq := sub_eq_zero.mp he
    fin_cases i <;> fin_cases j <;> first | exact hne rfl | norm_num [honeycombOffset] at heq
  have hlen : coordinateLength (realHex d - 0) ≤ 2 := by
    fin_cases i <;> fin_cases j <;> norm_num [d, realHex, coordinateLength, honeycombOffset]
  have hu := (periodDistance_comparison true (realHex d) 0).2.trans hlen
  have hl := rgPeriodDistance_lower_of_shape T C hC (hT.trans (le_max_left _ _)) d hd hdne
  have hN' : (N₀ : ℝ) ≤ (T.scale : ℝ) := by exact_mod_cast hN
  have hr : 2 < (T.scale : ℝ) / (3 * C) :=
    (lt_div_iff₀ (by positivity)).mpr (by linarith [hN₀.trans_le hN'])
  exact (not_lt_of_ge (hl.trans hu)) hr

end

end TiltedIsing.Impl.RG

end
