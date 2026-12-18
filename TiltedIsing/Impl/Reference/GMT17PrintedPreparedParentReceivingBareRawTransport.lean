-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentReceivingBareOrderedContraction
public import TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentReceivingBarePrintedAnchor
import all TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentReceivingBareAnchor
import all TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentReceivingPlaquette
import all TiltedIsing.Impl.Reference.GMT17NativePlaneTopOneContourTable
import TiltedIsing.Impl.Reference.GMT17NativePlaneTopTableCorrelation
import Mathlib.Tactic

/-! # The signed raw shell-one contour on both packet carriers -/

public section

namespace TiltedIsing.Impl.Reference.GMT17Printed

open Classical GMT17Native TiltedIsing.Impl.RG TiltedIsing.Impl.Grassmann

private theorem printedBareDirectedDet_packet_summable {m p : ℕ}
    (q : Probe 1 (p + 1)) (B W : Fin m → Position) (R : Fin (p + 1) → Position) :
    Summable (fun t : Position =>
      (Matrix.of fun i j =>
        if chartSiteParity (t + B i) = 0 ∧ chartSiteParity (t + W j) = 1 then
          planeTopPhysicalLine ((t + B i) - (t + W j)) else 0).det *
      ∏ i, chartConstantSiteVector (t + R i) (q.color i) *
        packetAt (q.packet i) (t + R i - chartCellSite (q.color i) 0)) := by
  let M (t : Position) : Matrix (Fin m) (Fin m) ℂ := Matrix.of fun i j =>
    if chartSiteParity (t + B i) = 0 ∧ chartSiteParity (t + W j) = 1 then
      planeTopPhysicalLine ((t + B i) - (t + W j)) else 0
  let Q (t : Position) := ∏ i, chartConstantSiteVector (t + R i) (q.color i) *
    packetAt (q.packet i) (t + R i - chartCellSite (q.color i) 0)
  change Summable (fun t => (M t).det * Q t)
  let c := ∑' p : Position, ‖planeTopPhysicalLine p‖
  have hc : 0 ≤ c := tsum_nonneg fun _ => norm_nonneg _
  let S := (Fintype.card (Equiv.Perm (Fin m)) : ℝ) * c^m
  have hR : Summable (fun t => S * ‖Q t‖) := (bareTranslatedPacket_summable q R).mul_left S
  have hM (t : Position) : ‖(M t).det‖ ≤ S := by
    apply bareMatrix_det_norm_le (M t) c
    intro i j
    simp only [M, Matrix.of_apply]
    split_ifs
    · exact planeTopPhysicalLine_norm_summable.le_tsum _ (fun _ _ => norm_nonneg _)
    · simpa only [norm_zero] using hc
  have hMQ (t : Position) : ‖(M t).det * Q t‖ ≤ S * ‖Q t‖ := by
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (hM t) (norm_nonneg _)
  exact (hR.of_nonneg_of_le (g := fun t => ‖(M t).det * Q t‖) (fun _ => norm_nonneg _) hMQ).of_norm

/-- Before the receiving subtractions, the actual lower-valence unary
fibre is the full printed fast placement value at the same retained
packet, with the external factorial of the chart low form. -/
theorem printedPreparedBare_sum_lowerSector_printedFast (D : InfraredShellData) :
    ∃ r : ℝ, 0 < r ∧ ∀ (a : ℝ), |a| < r →
      ∀ (e : BareEndpoint) (d : ℕ), d < e.degree → ∀ (q : Probe 1 (2 * (d + 1))),
        (∑ i : PrintedPreparedBareUnarySector e d,
          ((printedPreparedTopOutput D a).term (.inr (.inl (i.val, e)))).lowForm (2 * d)
            (preparedParentCellProbe D q)) =
          printedPreparedFibreFactor (2 * (d + 1)) *
            ∑ γ : Fin (2 * (d + 1)) → Fin 4, torusPairing (preparedParentChargeProbe q γ)
              (topPlacementFastSymbol a (fun _ : Fin 1 => e) (fun i : Fin 0 => Fin.elim0 i) d γ) := by
  obtain ⟨r, hr, H⟩ := printedPreparedBare_sum_lowerSector_physicalDet D
  refine ⟨r, hr, ?_⟩
  intro a ha e d hd q
  let m := e.degree - d
  let N := 2 * d + 2
  let n := 2 * (e.degree + 1)
  have hn : m + m + N = n := by dsimp [m, N, n]; omega
  let degree : Fin 1 → ℕ := fun _ => e.degree
  have hSlots : (planeSlots degree).length = m + m + N := by
    have h := congrArg List.length (oneContourIndex_slots e.degree)
    simp only [List.length_map, List.length_finRange] at h
    exact h.trans hn.symm
  let X (t : Position) (i : PlaneSlot degree) := t + e.sites i.2
  let G (t : Position) (i : Fin N) (b : PlaneSlot degree) :=
    chartConstantSiteVector (X t b) (q.color i) *
      packetAt (q.packet i) (X t b - chartCellSite (q.color i) 0)
  let Y (i : Fin (m + m + N)) := (planeSlots degree).get (Fin.cast hSlots.symm i)
  let F (σ : Equiv.Perm (Fin (m + m + N))) (t : Position) :=
    (Matrix.of fun i j : Fin m =>
      let x := X t (Y (σ (Fin.castAdd N (Fin.castAdd m i))))
      let y := X t (Y (σ (Fin.castAdd N (Fin.natAdd m j))))
      if chartSiteParity x = 0 ∧ chartSiteParity y = 1 then planeTopPhysicalLine (x - y) else 0).det *
      ∏ i, G t i (Y (σ (Fin.natAdd (m + m) i)))
  let T (t : Position) :=
    ∑ R : Fin N ↪ PlaneSlot degree, printedPreparedBareUnaryFastWeight e d R * ∏ i, G t i (R i)
  have hPoint (t : Position) :
      (pairNormalization m / (m.factorial : ℂ)^2) *
        ∑ σ, (Equiv.Perm.sign σ : ℂ) * F σ t = T t := by
    have h := printedPreparedBare_physicalDet_eq_orderedSelection degree hSlots (X t) (G t)
    change (pairNormalization m / (m.factorial : ℂ)^2) *
      (∑ σ, (Equiv.Perm.sign σ : ℂ) * F σ t) = _ at h
    refine h.trans ?_
    refine Finset.sum_congr rfl fun R _ => ?_
    let A : PlaneWickDatum 1 d := ⟨degree, R, fun _ => (0, 0)⟩
    have hL := barePrinted_slotLength A
    change (planeSlots degree).length = _ at hL
    rw [hSlots] at hL
    have hl : (planeInternalSlots A).length = m + m := by omega
    have hm : 0 < m := by dsimp [m]; omega
    have hNE : (planeInternalSlots A).isEmpty = false := by
      cases h : planeInternalSlots A with
      | nil => simp [h] at hl; omega
      | cons i l => rfl
    let L := planeInternalSlots A
    change (planeExternalSign A * planePfaffian (fun b c => planeTopPhysicalLine (X t b - X t c))
      L.length L) * (∏ i, G t i (R i)) =
      (if L.isEmpty then 0 else planeExternalSign A *
        planePfaffian (fun b c => planeTopPhysicalLine (e.sites b.2 - e.sites c.2)) L.length L) *
        (∏ i, G t i (R i))
    have hLne : L.isEmpty = false := hNE
    rw [hLne, ite_eq_right Bool.false_ne_true]
    -- Both line occurrences use the same translation.
    have hC (b c : PlaneSlot degree) : X t b - X t c = e.sites b.2 - e.sites c.2 := by
      dsimp [X]
      abel
    have hPair : (fun b c => planeTopPhysicalLine (X t b - X t c)) =
        (fun b c => planeTopPhysicalLine (e.sites b.2 - e.sites c.2)) := by
      funext b c
      rw [hC]
    rw [hPair]
  -- Use the per-permutation anchored majorant for the finite sigma sum.
  have hY (i : Fin (m + m + N)) : (Y i).2 = Fin.cast hn i := by
    have h := oneContourIndex_slots e.degree
    change (planeSlots degree).map (oneContourIndex e.degree) = List.finRange n at h
    have hi : i.val < (List.finRange n).length := by
      rw [List.length_finRange, ← hn]
      exact i.isLt
    have hi' : i.val < ((planeSlots degree).map (oneContourIndex e.degree)).length := by
      rwa [h]
    have he := congrArg (fun L : List (Fin n) => L[i.val]?) h
    rw [List.getElem?_eq_getElem hi', List.getElem?_eq_getElem hi] at he
    have hh := Option.some.inj he
    apply Fin.ext
    simpa only [Y, oneContourIndex, List.getElem_map, List.getElem_finRange,
      List.get_eq_getElem, Fin.val_cast, Equiv.coe_fn_mk] using congrArg Fin.val hh
  let P := (finCongr hn).permCongr
  let F' (σ : Equiv.Perm (Fin n)) (t : Position) :=
    (Matrix.of fun i j : Fin m =>
      let b := t + e.sites (σ (Fin.cast hn (Fin.castAdd N (Fin.castAdd m i))))
      let w := t + e.sites (σ (Fin.cast hn (Fin.castAdd N (Fin.natAdd m j))))
      if chartSiteParity b = 0 ∧ chartSiteParity w = 1 then planeTopPhysicalLine (b - w) else 0).det *
    ∏ i : Fin N,
      let p := t + e.sites (σ (Fin.cast hn (Fin.natAdd (m + m) i)))
      chartConstantSiteVector p (q.color i) * packetAt (q.packet i) (p - chartCellSite (q.color i) 0)
  have hPerm (σ : Equiv.Perm (Fin (m + m + N))) (t : Position) : F σ t = F' (P σ) t := by
    have hP (i : Fin (m + m + N)) : P σ (Fin.cast hn i) = Fin.cast hn (σ i) := by
      simp only [P, Equiv.permCongr_apply, finCongr_apply, finCongr_symm, Fin.cast_cast, Fin.cast_refl]
      rfl
    simp only [F, F', X, G, hY, hP]
  have hSum (σ : Equiv.Perm (Fin (m + m + N))) : Summable (F σ) := by
    exact printedBareDirectedDet_packet_summable (p := 2 * d + 1) q
      (fun i => e.sites (Y (σ (Fin.castAdd N (Fin.castAdd m i)))).2)
      (fun i => e.sites (Y (σ (Fin.castAdd N (Fin.natAdd m i)))).2)
      (fun i => e.sites (Y (σ (Fin.natAdd (m + m) i))).2)
  have hRaw := H a ha e d hd q
  rw [hRaw]
  change (pairNormalization m / ((N.factorial : ℂ) * (m.factorial : ℂ)^2)) *
    (e.activity a * ∑ σ : Equiv.Perm (Fin n), (Equiv.Perm.sign σ : ℂ) * ∑' t, F' σ t) = _
  have hGroup : (∑ σ, (Equiv.Perm.sign σ : ℂ) * ∑' t, F σ t) =
      ∑' t, ∑ σ, (Equiv.Perm.sign σ : ℂ) * F σ t := by
    rw [Summable.tsum_finsetSum (fun σ _ => (hSum σ).mul_left _)]
    simp only [tsum_mul_left]
  have hChange := Fintype.sum_equiv P (fun σ => (Equiv.Perm.sign σ : ℂ) * ∑' t, F σ t)
    (fun σ : Equiv.Perm (Fin n) => (Equiv.Perm.sign σ : ℂ) * ∑' t, F' σ t)
    (fun σ => by
      change (Equiv.Perm.sign σ : ℂ) * (∑' t, F σ t) =
        (Equiv.Perm.sign ((finCongr hn).permCongr σ) : ℂ) * (∑' t, F' (P σ) t)
      rw [Equiv.Perm.sign_permCongr]
      exact congrArg ((Equiv.Perm.sign σ : ℂ) * ·) (tsum_congr (hPerm σ)))
  rw [← hChange, hGroup]
  let printed : ℂ := ∑ γ : Fin N → Fin 4, torusPairing (preparedParentChargeProbe q γ)
    (topPlacementFastSymbol a (fun _ : Fin 1 => e) (fun i : Fin 0 => Fin.elim0 i) d γ)
  have hSigned : (∑' t, e.activity a * T t) = printed := by
    have h : HasSum (fun t => e.activity a * T t) printed := by
      apply (printedPreparedBare_unaryTopFast_hasSum_ordered D a e d q).congr_fun
      intro t
      simp only [T, G, X, add_comm _ (_ : Position)]
      rfl
    exact h.tsum_eq
  let S (t : Position) := ∑ σ, (Equiv.Perm.sign σ : ℂ) * F σ t
  have hIntegral : (pairNormalization m / (m.factorial : ℂ)^2) * ∑' t, S t = ∑' t, T t := by
    rw [← tsum_mul_left]
    exact tsum_congr hPoint
  change (pairNormalization m / ((N.factorial : ℂ) * (m.factorial : ℂ)^2)) *
    (e.activity a * ∑' t, S t) = printedPreparedFibreFactor N * printed
  rw [← hSigned, tsum_mul_left, ← hIntegral, printedPreparedFibreFactor]
  simp only [div_eq_mul_inv, mul_inv_rev]
  ring

end TiltedIsing.Impl.Reference.GMT17Printed
