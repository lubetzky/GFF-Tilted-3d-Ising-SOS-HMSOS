-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentReceivingInheritedContourPrinted
public import TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentReceivingInheritedContourSign
import all TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentReceivingInheritedContourOrdered
import all TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentReceivingInheritedContourPrinted
import all TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentReceivingBareAnchor
import all TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentReceivingBareOrderedContraction
import TiltedIsing.Impl.Reference.GMT17NativeChartSineShellControl
import TiltedIsing.Impl.RG.CommonSignedTreeBoundsKernelShellUnits
import all TiltedIsing.Impl.Reference.GMT17NativePlaneTopOneContourTable
import all TiltedIsing.Impl.Reference.GMT17NativePlaneTopTableCorrelation
import Mathlib.Tactic

/-! # The signed chart and printed contour fast readouts -/

public section

namespace TiltedIsing.Impl.Reference.GMT17Printed

open Classical GMT17Native GMT17NativeShell TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Packet3
open TiltedIsing.Impl.Grassmann
open scoped ENNReal InnerProductSpace

private theorem contourDirectedDet_packet_summable {m p : ℕ}
    (j : ℕ) (z : ℝ) (q : Probe 2 (p + 1)) (B W : Fin m → Position) (R : Fin (p + 1) → Position) :
    Summable (fun t : Position =>
      (Matrix.of fun i k =>
        if chartSiteParity (t + B i) = 0 ∧ chartSiteParity (t + W k) = 1 then
          printedPreparedContourLine j z (t + B i) (t + W k) else 0).det *
      ∏ i, chartConstantSiteVector (t + R i) (q.color i) *
        packetAt (q.packet i) (t + R i - chartCellSite (q.color i) 0)) := by
  let M (t : Position) : Matrix (Fin m) (Fin m) ℂ := Matrix.of fun i k =>
    if chartSiteParity (t + B i) = 0 ∧ chartSiteParity (t + W k) = 1 then
      printedPreparedContourLine j z (t + B i) (t + W k) else 0
  let Q (t : Position) := ∏ i, chartConstantSiteVector (t + R i) (q.color i) *
    packetAt (q.packet i) (t + R i - chartCellSite (q.color i) 0)
  change Summable (fun t => (M t).det * Q t)
  let c := ∑ i : Fin m, ∑ k : Fin m, ‖printedPreparedContourLine j z (B i) (W k)‖
  have hc : 0 ≤ c := Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun k _ => norm_nonneg _
  let S := (Fintype.card (Equiv.Perm (Fin m)) : ℝ) * c^m
  have hR : Summable (fun t => S * ‖Q t‖) := (bareTranslatedPacket_summable q R).mul_left S
  have hM (t : Position) : ‖(M t).det‖ ≤ S := by
    apply bareMatrix_det_norm_le (M t) c
    intro i k
    simp only [M, Matrix.of_apply]
    split_ifs
    · rw [add_comm t (B i), add_comm t (W k), contourLine_translate]
      exact (Finset.single_le_sum (fun l _ => norm_nonneg (printedPreparedContourLine j z (B i) (W l)))
        (Finset.mem_univ k)).trans
        (Finset.single_le_sum (fun l _ => Finset.sum_nonneg
          (fun n _ => norm_nonneg (printedPreparedContourLine j z (B l) (W n)))) (Finset.mem_univ i))
    · simpa only [norm_zero] using hc
  have hMQ (t : Position) : ‖(M t).det * Q t‖ ≤ S * ‖Q t‖ := by
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (hM t) (norm_nonneg _)
  exact (hR.of_nonneg_of_le (g := fun t => ‖(M t).det * Q t‖) (fun _ => norm_nonneg _) hMQ).of_norm

/-- The bare unary sector on a native chart with the physical dressed
entries. The coefficient is the ordered packet factorial and the two
fast ordering factorials. -/
private theorem printedPreparedContour_sum_lowerSector_physicalDet (D : InfraredShellData) {j : ℕ}
    (h : Hist j) (z : ℝ) (hr : KernelChart.z h = (z : ℂ)) (hz : ‖KernelChart.z h‖ ≤ 1 / 2)
    {κ s c₁ cΓ : ℝ}
    (G : JetKernelTreeShellControl ((chartTwoStartUnitCandidate D).pair h) κ s c₁ cΓ)
    (a : ℝ) (e : BareEndpoint) (d : ℕ) (hd : d < e.degree) (q : Probe 2 (2 * (d + 1))) :
      let m := e.degree - d
      let n := 2 * (e.degree + 1)
      let N := 2 * d + 2
      let hN : m + m + N = n := by dsimp [m, n, N]; omega
      let x (σ : Equiv.Perm (Fin n)) (t : Position) (i : Fin (m + m + N)) :=
        t + e.sites (σ (Fin.cast hN i))
      let B (σ : Equiv.Perm (Fin n)) (t : Position) (i : Fin m) :=
        x σ t (Fin.castAdd N (Fin.castAdd m i))
      let W (σ : Equiv.Perm (Fin n)) (t : Position) (i : Fin m) :=
        x σ t (Fin.castAdd N (Fin.natAdd m i))
      let R (σ : Equiv.Perm (Fin n)) (t : Position) (i : Fin N) :=
        x σ t (Fin.natAdd (m + m) i)
      (∑ i : PrintedPreparedBareUnarySector e d,
        (JetKernel.oneStepCanonicalSelf ((chartTwoStartUnitCandidate D).pair h) i.val (printedPreparedBareTerm a e)).lowForm (2 * d)
          (preparedParentCellProbe D q)) =
        (pairNormalization m / ((N.factorial : ℂ) * (m.factorial : ℂ)^2)) *
          (e.activity a * ∑ σ : Equiv.Perm (Fin n), (Equiv.Perm.sign σ : ℂ) *
            ∑' t : Position,
              (Matrix.of fun i k => if chartSiteParity (B σ t i) = 0 ∧
                chartSiteParity (W σ t k) = 1 then printedPreparedContourLine j z (B σ t i) (W σ t k) else 0).det *
                ∏ i, chartConstantSiteVector (R σ t i) (q.color i) *
                  packetAt (q.packet i) (R σ t i - chartCellSite (q.color i) 0)) := by
  intro m n N hN x B W R
  let g := (chartTwoStartUnitCandidate D).pair h
  obtain ⟨T, _, hCov, _⟩ := contourShell_pinnedMajorant g G a e
  have H := printedPreparedContour_sum_lowerSector_physical D (by decide) g G a e d hd q
  refine H.trans (congrArg
    ((pairNormalization m / ((N.factorial : ℂ) * (m.factorial : ℂ)^2)) * ·) ?_)
  let G (b : Fin (m + m) → Fin 4) :=
    (∀ i : Fin m, (b (Fin.castAdd m i)).val % 2 = 0) ∧
    (∀ i : Fin m, (b (Fin.natAdd m i)).val % 2 ≠ 0)
  refine Eq.trans (b := ∑ b, if G b then printedPreparedContourPhysicalChargeSlice D g a e q hN b
    else 0) ?_ (printedPreparedContour_physicalChargeSlice_sum D (by decide) h z hr (hz.trans_lt (by norm_num)) T hCov a e q hN)
  refine Finset.sum_congr rfl fun b _ => ?_
  have hB (i : Fin m) : Fin.append b q.color (Fin.castAdd N (Fin.castAdd m i)) =
      b (Fin.castAdd m i) := Fin.append_left b q.color (Fin.castAdd m i)
  have hW (i : Fin m) : Fin.append b q.color (Fin.castAdd N (Fin.natAdd m i)) =
      b (Fin.natAdd m i) := Fin.append_left b q.color (Fin.natAdd m i)
  change (if (∀ i : Fin m, (Fin.append b q.color (Fin.castAdd N (Fin.castAdd m i))).val % 2 = 0) ∧
      (∀ i : Fin m, (Fin.append b q.color (Fin.castAdd N (Fin.natAdd m i))).val % 2 ≠ 0)
        then printedPreparedContourPhysicalChargeSlice D g a e q hN b else 0) = _
  simp only [hB, hW, G]

/-- At shell one, the raw contour contraction for an arbitrary positive
number of fast pairs has the printed fast placement value of (6.58), with
the external factorial of the chart low form. The incoming field division
of (6.46) acts at the original bare valence. -/
theorem printedPreparedContour_sum_rawSector_printedFast (D : InfraredShellData)
    (a w z : ℝ) (hz : |z| ≤ 1 / 2) (e : BareEndpoint) (d : ℕ)
    (hd : d < e.degree) (q : Probe 2 (2 * (d + 1))) :
    let M : WeightedWord :=
      ⟨e.degree, ⟨rescaleEven z e.degree * e.activity a, fun i => bareFieldAt (e.sites i)⟩⟩
    let s : ShellHistory 1 := ![(bareCoordinate a, 0), (w, z)]
    let g := (chartTwoStartUnitCandidate D).pair (preparedParentCellFiniteHistory s)
    rescaleEven z e.degree *
      (∑ i : PrintedPreparedBareUnarySector e d,
        (JetKernel.oneStepCanonicalSelf g i.val (printedPreparedBareTerm a e)).lowForm (2 * d)
          (preparedParentCellProbe D q)) =
      printedPreparedFibreFactor (2 * (d + 1)) *
      ∑ γ : Fin (2 * (d + 1)) → Fin 4, torusPairing (preparedParentChargeProbe q γ)
        ((contractFastWords 1 z (fun _ : Fin 1 => M)).symbol d γ) := by
  intro M s g
  let h := preparedParentCellFiniteHistory s
  have hr : KernelChart.z h = (z : ℂ) := rfl
  have hguard : ‖KernelChart.z h‖ ≤ 1 / 2 := by
    rw [hr, Complex.norm_real, Real.norm_eq_abs]
    exact hz
  have hz' : ‖(z : ℂ)‖ < 1 := by rw [← hr]; exact hguard.trans_lt (by norm_num)
  obtain ⟨c₁, cΓ, cap, _, _, hcap, H⟩ := chartTwoStartUnit_sineBranchShellControl D
  obtain ⟨S⟩ := H (κ := 0) le_rfl hcap.le (show 1 ≤ 1 by rfl) h hguard
  let ζ : ℂ := 1 + KernelChart.z h
  have hζ : ζ ≠ 0 := GMT17NativeShell.one_add_ne_zero_of_small hguard
  have hζ₂ : ‖ζ‖ ≤ 2 := by
    have hh := norm_add_le (1 : ℂ) (KernelChart.z h)
    rw [norm_one] at hh
    change ‖ζ‖ ≤ 2
    linarith
  have ht := rescalePairing_shellControl S.shell ζ 2 (by norm_num) hζ₂
  rw [(chartTwoStartUnitCandidate D).rescale_oldUnitPair h hζ] at ht
  simp only [zero_mul] at ht
  let G : JetKernelTreeShellControl g 0 (infraredScale D 1) (2 * c₁) (2 * cΓ) := ht
  let L := printedPreparedContourLine 1 z
  have hskew (x y : Position) : L x y = -L y x := contourLine_skew 1 z hz' x y
  have hsame (x y : Position) (hp : chartSiteParity x = chartSiteParity y) : L x y = 0 :=
    contourLine_sameParity D h z hr hz' x y hp
  let c := rescaleEven z e.degree
  have Hdet := printedPreparedContour_sum_lowerSector_physicalDet D h z hr hguard G a e d hd q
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
      if chartSiteParity x = 0 ∧ chartSiteParity y = 1 then L x y else 0).det *
      ∏ i, G t i (Y (σ (Fin.natAdd (m + m) i)))
  let T (t : Position) :=
    ∑ R : Fin N ↪ PlaneSlot degree, printedPreparedContourFastWeight 1 z e d R * ∏ i, G t i (R i)
  have hPoint (t : Position) :
      (pairNormalization m / (m.factorial : ℂ)^2) *
        ∑ σ, (Equiv.Perm.sign σ : ℂ) * F σ t = T t := by
    have h := printedPreparedContour_physicalDet_eq_orderedSelection L hskew hsame degree hSlots (X t) (G t)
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
    let fast := planeInternalSlots A
    change (planeExternalSign A * planePfaffian (fun b c => L (X t b) (X t c))
      fast.length fast) * (∏ i, G t i (R i)) =
      (if fast.isEmpty then 0 else planeExternalSign A *
        planePfaffian (fun b c => L (e.sites b.2) (e.sites c.2)) fast.length fast) *
        (∏ i, G t i (R i))
    have hLne : fast.isEmpty = false := hNE
    rw [hLne, ite_eq_right Bool.false_ne_true]
    -- Both line occurrences use the same translation.
    have hPair : (fun b c => L (X t b) (X t c)) =
        (fun b c => L (e.sites b.2) (e.sites c.2)) := by
      funext b c
      dsimp only [X, L]
      rw [add_comm t (e.sites b.2), add_comm t (e.sites c.2), contourLine_translate]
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
      if chartSiteParity b = 0 ∧ chartSiteParity w = 1 then L b w else 0).det *
    ∏ i : Fin N,
      let p := t + e.sites (σ (Fin.cast hn (Fin.natAdd (m + m) i)))
      chartConstantSiteVector p (q.color i) * packetAt (q.packet i) (p - chartCellSite (q.color i) 0)
  have hPerm (σ : Equiv.Perm (Fin (m + m + N))) (t : Position) : F σ t = F' (P σ) t := by
    have hP (i : Fin (m + m + N)) : P σ (Fin.cast hn i) = Fin.cast hn (σ i) := by
      simp only [P, Equiv.permCongr_apply, finCongr_apply, finCongr_symm, Fin.cast_cast, Fin.cast_refl]
      rfl
    simp only [F, F', X, G, hY, hP]
  have hSum (σ : Equiv.Perm (Fin (m + m + N))) : Summable (F σ) := by
    exact contourDirectedDet_packet_summable (p := 2 * d + 1) 1 z q
      (fun i => e.sites (Y (σ (Fin.castAdd N (Fin.castAdd m i)))).2)
      (fun i => e.sites (Y (σ (Fin.castAdd N (Fin.natAdd m i)))).2)
      (fun i => e.sites (Y (σ (Fin.natAdd (m + m) i))).2)
  rw [Hdet]
  change c * ((pairNormalization m / ((N.factorial : ℂ) * (m.factorial : ℂ)^2)) *
    (e.activity a * ∑ σ : Equiv.Perm (Fin n), (Equiv.Perm.sign σ : ℂ) * ∑' t, F' σ t)) = _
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
    ((contractFastWords 1 z (fun _ : Fin 1 => M)).symbol d γ)
  have hSigned : (∑' t, (c * e.activity a) * T t) = printed := by
    have h : HasSum (fun t => (c * e.activity a) * T t) printed := by
      apply (printedPreparedContour_rawFast_hasSum_ordered D a z e d q).congr_fun
      intro t
      simp only [T, G, X, add_comm _ (_ : Position)]
      rfl
    exact h.tsum_eq
  let S (t : Position) := ∑ σ, (Equiv.Perm.sign σ : ℂ) * F σ t
  have hIntegral : (pairNormalization m / (m.factorial : ℂ)^2) * ∑' t, S t = ∑' t, T t := by
    rw [← tsum_mul_left]
    exact tsum_congr hPoint
  change c * ((pairNormalization m / ((N.factorial : ℂ) * (m.factorial : ℂ)^2)) *
    (e.activity a * ∑' t, S t)) = printedPreparedFibreFactor N * printed
  rw [← hSigned, tsum_mul_left, ← hIntegral, printedPreparedFibreFactor]
  simp only [div_eq_mul_inv, mul_inv_rev]
  ring

/-- The one-pair inherited fast shell-one fibre uses only the raw contour. -/
theorem printedPreparedContour_sum_onePair_printedFast (D : InfraredShellData)
    (a w z : ℝ) (hz : |z| ≤ 1 / 2) (e : BareEndpoint) (d : ℕ)
    (hd : d + 1 = e.degree) (he : 2 ≤ e.degree)
    (p : ShellTree.Positions 0 ⟨0, fun _ => e⟩) (q : Probe 2 (2 * (d + 1))) :
    let s : ShellHistory 1 := ![(bareCoordinate a, 0), (w, z)]
    let g := (chartTwoStartUnitCandidate D).pair (preparedParentCellFiniteHistory s)
    rescaleEven z e.degree *
      (∑ i : PrintedPreparedBareUnarySector e d,
        (JetKernel.oneStepCanonicalSelf g i.val (printedPreparedBareTerm a e)).lowForm (2 * d)
          (preparedParentCellProbe D q)) =
      printedPreparedFibreFactor (2 * (d + 1)) *
      ∑ γ : Fin (2 * (d + 1)) → Fin 4, torusPairing (preparedParentChargeProbe q γ)
        ((preparedInheritedUnaryFastWords a s ⟨0, fun _ => e⟩ p).symbol d γ) := by
  intro s g
  have h (γ : Fin (2 * (d + 1)) → Fin 4) :
      (preparedInheritedUnaryFastWords a s
        (⟨0, fun _ => e⟩ : ShellTree 0) p).symbol d γ =
      (contractFastWords 1 z (fun _ : Fin 1 =>
        (⟨e.degree, ⟨rescaleEven z e.degree * e.activity a, fun i => bareFieldAt (e.sites i)⟩⟩ :
          WeightedWord))).symbol d γ :=
    funext (preparedInheritedContour_fastSymbol_onePair a w z e he d hd p γ)
  simp_rw [h]
  exact printedPreparedContour_sum_rawSector_printedFast D a w z hz e d (by omega) q

end TiltedIsing.Impl.Reference.GMT17Printed
