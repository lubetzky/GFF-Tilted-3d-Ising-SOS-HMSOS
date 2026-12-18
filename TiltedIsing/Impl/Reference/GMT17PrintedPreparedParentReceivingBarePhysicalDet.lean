-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentReceivingBareChargeRows
public import TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentReceivingPlaquetteFastLine
import all TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentReceivingBareAnchor
import all TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentChartDeterminant
import Mathlib.Tactic

/-! # Physical determinant of a bare unary contour -/

public section

namespace TiltedIsing.Impl.Reference.GMT17Printed

open Classical GMT17Native TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Packet3 TiltedIsing.Impl.Grassmann

private theorem det_sum_fastColors {m : ℕ} (F : Fin m → Fin m → Fin 4 → Fin 4 → ℂ) :
    (∑ a : Fin m → Fin 4, ∑ b : Fin m → Fin 4,
      (Matrix.of fun i j => F i j (a i) (b j)).det) =
    (Matrix.of fun i j => ∑ α : Fin 4, ∑ β : Fin 4, F i j α β).det := by
  let L := (Matrix.detRowAlternating (n := Fin m) (R := ℂ)).toMultilinearMap
  have hr (b : Fin m → Fin 4) :
      (∑ a : Fin m → Fin 4, (Matrix.of fun i j => F i j (a i) (b j)).det) =
        (Matrix.of fun i j => ∑ α : Fin 4, F i j α (b j)).det := by
    calc
      _ = L (fun i => ∑ α : Fin 4, fun j => F i j α (b j)) :=
        (L.map_sum (g := fun i (α : Fin 4) j => F i j α (b j))).symm
      _ = _ := congrArg L (funext fun i => funext fun j => by
        simp only [Finset.sum_apply, Matrix.of_apply])
  have hc :
      (∑ b : Fin m → Fin 4, (Matrix.of fun i j => ∑ α : Fin 4, F i j α (b j)).det) =
        (Matrix.of fun i j => ∑ β : Fin 4, ∑ α : Fin 4, F i j α β).det := by
    have H : (∑ b : Fin m → Fin 4,
        (Matrix.of fun i j => ∑ α : Fin 4, F i j α (b j)).transpose.det) =
        (Matrix.of fun i j => ∑ β : Fin 4, ∑ α : Fin 4, F i j α β).transpose.det := by
      calc
        _ = L (fun j => ∑ β : Fin 4, fun i => ∑ α : Fin 4, F i j α β) :=
          (L.map_sum (g := fun j (β : Fin 4) i => ∑ α : Fin 4, F i j α β)).symm
        _ = _ := congrArg L (funext fun j => funext fun i => by
          simp only [Finset.sum_apply, Matrix.transpose_apply, Matrix.of_apply])
    simpa only [Matrix.det_transpose] using H
  rw [Finset.sum_comm]
  simp_rw [hr]
  rw [hc]
  congr 1
  ext i j
  simpa only [Matrix.of_apply] using (Finset.sum_comm (f := fun β α : Fin 4 => F i j α β))

private theorem topDirectedPoint_eq_zero (D : InfraredShellData) (x y : Position)
    (α β : Fin 4) (h : ¬ (α.val % 2 = 0 ∧ β.val % 2 = 1)) :
    ((chartTwoStartUnitCandidate D).pair (fun _ : Fin 1 => (0, 0))).value
      (chartZeroJetSite α (chartSiteCell x)) (chartZeroJetSite β (chartSiteCell y)) = 0 :=
  chartPoint_pairing_zero_of_not_black_white D (fun _ : Fin 1 => (0, 0))
    (α, chartSiteCell x) (β, chartSiteCell y) h

/-- The directed entry on the original bare occurrences, after summing its
two restored charges. Outside the black-to-white orientation the directed
entry vanishes. The full skew line is `planeTopPhysicalLine`. -/
theorem printedPreparedBare_topDirectedLine_eq (D : InfraredShellData) (x y : Position) :
    let g := ((chartTwoStartUnitCandidate D).pair (fun _ : Fin 1 => (0, 0))).value
    (∑ α : Fin 4, ∑ β : Fin 4, chartConstantSiteVector x α * chartConstantSiteVector y β *
      g (chartZeroJetSite α (chartSiteCell x)) (chartZeroJetSite β (chartSiteCell y))) =
      if chartSiteParity x = 0 ∧ chartSiteParity y = 1 then planeTopPhysicalLine (x - y) else 0 := by
  intro g
  split_ifs with h
  · rw [← printedPreparedBare_topFastLine_eq D x y]
    refine Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun β _ => ?_
    by_cases hx : α.val % 2 = 0
    · have hz := topDirectedPoint_eq_zero D y x β α (fun hc => by omega)
      simp only [g, hz, sub_zero]
    · have hz : chartConstantSiteVector x α = 0 := by
        apply ite_eq_right
        rw [h.1]
        exact fun he => hx (by exact_mod_cast he.symm)
      simp only [hz, zero_mul]
  · apply Finset.sum_eq_zero
    intro α _
    apply Finset.sum_eq_zero
    intro β _
    by_cases hc : α.val % 2 = 0 ∧ β.val % 2 = 1
    · by_cases hx : chartSiteParity x = ((α.val % 2 : ℕ) : ℤ)
      · by_cases hy : chartSiteParity y = ((β.val % 2 : ℕ) : ℤ)
        · exact (h ⟨by simpa only [hc.1, Nat.cast_zero] using hx,
            by simpa only [hc.2, Nat.cast_one] using hy⟩).elim
        · rw [show chartConstantSiteVector y β = 0 from ite_eq_right hy, mul_zero, zero_mul]
      · rw [show chartConstantSiteVector x α = 0 from ite_eq_right hx, zero_mul, zero_mul]
    · dsimp only [g]
      rw [topDirectedPoint_eq_zero D x y α β hc, mul_zero]

private theorem retained_packet_mul_weight (D : InfraredShellData) {p : ℕ}
    (q : Probe 1 (p + 1)) (i : Fin (p + 1)) (x : Position) :
    chartConstantSiteVector x (q.color i) *
        (preparedParentCellProbe D q).jetValue i (q.color i, JetMultiIndex.zero)
          (chartSiteCell x) =
      chartConstantSiteVector x (q.color i) *
        packetAt (q.packet i) (x - chartCellSite (q.color i) 0) := by
  by_cases h : chartSiteParity x = (((q.color i).val % 2 : ℕ) : ℤ)
  · rw [bareAnchor_packet_value D q i _ x rfl h]
  · rw [show chartConstantSiteVector x (q.color i) = 0 from ite_eq_right h, zero_mul, zero_mul]

/-- Collapse the fast charge sum at one joint placement. Both determinant
blocks and the external packet still refer to the same physical sites. -/
theorem printedPreparedBare_chargeDet_at_placement (D : InfraredShellData) {m p : ℕ}
    (q : Probe 1 (p + 1)) (x : Fin (m + m + (p + 1)) → Position) :
    let xB (i : Fin m) := x (Fin.castAdd (p + 1) (Fin.castAdd m i))
    let xW (i : Fin m) := x (Fin.castAdd (p + 1) (Fin.natAdd m i))
    let xR (i : Fin (p + 1)) := x (Fin.natAdd (m + m) i)
    let C (i : Fin (p + 1)) := chartConstantSiteVector (xR i) (q.color i) *
      packetAt (q.packet i) (xR i - chartCellSite (q.color i) 0)
    let g := ((chartTwoStartUnitCandidate D).pair (fun _ : Fin 1 => (0, 0))).value
    let G (i j : Fin m) (α β : Fin 4) :=
      g (chartZeroJetSite α (chartSiteCell (xB i))) (chartZeroJetSite β (chartSiteCell (xW j)))
    (∑ b : Fin (m + m) → Fin 4, if
      (∀ i : Fin m, (b (Fin.castAdd m i)).val % 2 = 0) ∧
      (∀ i : Fin m, (b (Fin.natAdd m i)).val % 2 ≠ 0) then
        ((Matrix.of fun i j => G i j (b (Fin.castAdd m i)) (b (Fin.natAdd m j))).det *
          ∏ i, (preparedParentCellProbe D q).jetValue i (q.color i, JetMultiIndex.zero)
            (chartSiteCell (xR i))) *
          ∏ i, chartConstantSiteVector (x i) (Fin.append b q.color i)
      else 0) =
      (Matrix.of fun i j => if chartSiteParity (xB i) = 0 ∧ chartSiteParity (xW j) = 1 then
          planeTopPhysicalLine (xB i - xW j) else 0).det * ∏ i, C i := by
  intro xB xW xR C g G
  let F (i j : Fin m) (α β : Fin 4) :=
    chartConstantSiteVector (xB i) α * chartConstantSiteVector (xW j) β * G i j α β
  let E := (Equiv.arrowCongr (finSumFinEquiv : Fin m ⊕ Fin m ≃ _) (Equiv.refl (Fin 4))).symm.trans
    (Equiv.sumArrowEquivProdArrow (Fin m) (Fin m) (Fin 4))
  have hdet (b : Fin (m + m) → Fin 4) :
      (Matrix.of fun i j => F i j ((E b).1 i) ((E b).2 j)).det =
        ((∏ i, chartConstantSiteVector (xB i) ((E b).1 i)) *
          ∏ i, chartConstantSiteVector (xW i) ((E b).2 i)) *
        (Matrix.of fun i j => G i j ((E b).1 i) ((E b).2 j)).det := by
    have he : (Matrix.of fun i j => F i j ((E b).1 i) ((E b).2 j)) =
        (Matrix.of fun i j => chartConstantSiteVector (xW j) ((E b).2 j) *
          (Matrix.of fun i j => chartConstantSiteVector (xB i) ((E b).1 i) *
            G i j ((E b).1 i) ((E b).2 j)) i j) := by
      ext i j
      simp only [F, Matrix.of_apply]
      ring
    rw [he, Matrix.det_mul_row]
    have hc := Matrix.det_mul_column (fun i => chartConstantSiteVector (xB i) ((E b).1 i))
      (Matrix.of fun i j => G i j ((E b).1 i) ((E b).2 j))
    simp only [Matrix.of_apply] at hc
    rw [hc]
    ring
  have hterm (b : Fin (m + m) → Fin 4) :
      (if (∀ i : Fin m, ((E b).1 i).val % 2 = 0) ∧ (∀ i : Fin m, ((E b).2 i).val % 2 ≠ 0)
        then ((Matrix.of fun i j => G i j ((E b).1 i) ((E b).2 j)).det *
          ∏ i, (preparedParentCellProbe D q).jetValue i (q.color i, JetMultiIndex.zero)
            (chartSiteCell (xR i))) * ∏ i, chartConstantSiteVector (x i) (Fin.append b q.color i)
        else 0) = (Matrix.of fun i j => F i j ((E b).1 i) ((E b).2 j)).det * ∏ i, C i := by
    let A := Matrix.of fun i j => G i j ((E b).1 i) ((E b).2 j)
    rw [hdet]
    split_ifs with h
    · rw [Fin.prod_univ_add (a := m + m) (b := p + 1)]
      rw [Fin.prod_univ_add (a := m) (b := m)]
      simp only [Fin.append_left, Fin.append_right]
      change A.det * (∏ i, (preparedParentCellProbe D q).jetValue i
          (q.color i, JetMultiIndex.zero) (chartSiteCell (xR i))) *
        (((∏ i, chartConstantSiteVector (xB i) ((E b).1 i)) *
          ∏ i, chartConstantSiteVector (xW i) ((E b).2 i)) *
          ∏ i, chartConstantSiteVector (xR i) (q.color i)) =
        (((∏ i, chartConstantSiteVector (xB i) ((E b).1 i)) *
          ∏ i, chartConstantSiteVector (xW i) ((E b).2 i)) * A.det) * ∏ i, C i
      have hr : (∏ i, chartConstantSiteVector (xR i) (q.color i)) *
          (∏ i, (preparedParentCellProbe D q).jetValue i (q.color i, JetMultiIndex.zero)
            (chartSiteCell (xR i))) = ∏ i, C i := by
        rw [← Finset.prod_mul_distrib]
        exact Finset.prod_congr rfl fun i _ => retained_packet_mul_weight D q i (xR i)
      rw [← hr]
      ring
    · have hz : A.det = 0 := by
        by_cases hB : ∀ i : Fin m, ((E b).1 i).val % 2 = 0
        · obtain ⟨j, hj⟩ := not_forall.mp (fun hw => h ⟨hB, hw⟩)
          have hj' : ((E b).2 j).val % 2 = 0 := by simpa only [not_not] using hj
          refine Matrix.det_eq_zero_of_column_eq_zero j fun i => ?_
          exact topDirectedPoint_eq_zero D (xB i) (xW j) _ _ (fun hc => by omega)
        · obtain ⟨i, hi⟩ := not_forall.mp hB
          refine Matrix.det_eq_zero_of_row_eq_zero i fun j => ?_
          exact topDirectedPoint_eq_zero D (xB i) (xW j) _ _ (fun hc => hi hc.1)
      change 0 = ((_ * _) * A.det) * _
      rw [hz, mul_zero, zero_mul]
  have hsum : (∑ b : Fin (m + m) → Fin 4,
      (Matrix.of fun i j => F i j ((E b).1 i) ((E b).2 j)).det) =
      (Matrix.of fun i j => if chartSiteParity (xB i) = 0 ∧ chartSiteParity (xW j) = 1 then
        planeTopPhysicalLine (xB i - xW j) else 0).det := by
    calc
      _ = ∑ u : (Fin m → Fin 4) × (Fin m → Fin 4),
          (Matrix.of fun i j => F i j (u.1 i) (u.2 j)).det :=
        Fintype.sum_equiv E _ _ (fun _ => rfl)
      _ = _ := by
        rw [Fintype.sum_prod_type, det_sum_fastColors]
        congr 1
        ext i j
        exact printedPreparedBare_topDirectedLine_eq D (xB i) (xW j)
  rw [← hsum, Finset.sum_mul]
  exact Finset.sum_congr rfl (fun b _ => hterm b)

/-- The sum over fast charge assignments in the actual lower-degree unary
row gives the physical top determinant, with the ordered retained packet
and both starts still inside each signed contour placement. -/
theorem printedPreparedBare_physicalChargeSlice_sum (D : InfraredShellData)
    (a : ℝ) (e : BareEndpoint) {m p : ℕ} (q : Probe 1 (p + 1))
    (hN : m + m + (p + 1) = 2 * (e.degree + 1)) :
    let n := 2 * (e.degree + 1)
    let x (σ : Equiv.Perm (Fin n)) (t : Position) (i : Fin (m + m + (p + 1))) :=
      t + e.sites (σ (Fin.cast hN i))
    let B (σ : Equiv.Perm (Fin n)) (t : Position) (i : Fin m) :=
      x σ t (Fin.castAdd (p + 1) (Fin.castAdd m i))
    let W (σ : Equiv.Perm (Fin n)) (t : Position) (i : Fin m) :=
      x σ t (Fin.castAdd (p + 1) (Fin.natAdd m i))
    let R (σ : Equiv.Perm (Fin n)) (t : Position) (i : Fin (p + 1)) :=
      x σ t (Fin.natAdd (m + m) i)
    (∑ b : Fin (m + m) → Fin 4, if
      (∀ i : Fin m, (b (Fin.castAdd m i)).val % 2 = 0) ∧
      (∀ i : Fin m, (b (Fin.natAdd m i)).val % 2 ≠ 0)
      then printedPreparedBarePhysicalChargeSlice D a e q hN b else 0) =
      e.activity a * ∑ σ : Equiv.Perm (Fin n), (Equiv.Perm.sign σ : ℂ) *
        ∑' t : Position,
          (Matrix.of fun i j => if chartSiteParity (B σ t i) = 0 ∧ chartSiteParity (W σ t j) = 1
            then planeTopPhysicalLine (B σ t i - W σ t j) else 0).det *
          ∏ i, chartConstantSiteVector (R σ t i) (q.color i) *
            packetAt (q.packet i) (R σ t i - chartCellSite (q.color i) 0) := by
  intro n x B W R
  let g := ((chartTwoStartUnitCandidate D).pair (fun _ : Fin 1 => (0, 0))).value
  let α (b : Fin (m + m) → Fin 4) (i : Fin n) := Fin.append b q.color (Fin.cast hN.symm i)
  let β (i : Fin m) : Fin n := Fin.cast hN (Fin.castAdd (p + 1) (Fin.castAdd m i))
  let ω (i : Fin m) : Fin n := Fin.cast hN (Fin.castAdd (p + 1) (Fin.natAdd m i))
  let ρ : Fin (p + 1) ↪ Fin n :=
    ⟨fun i => Fin.cast hN (Fin.natAdd (m + m) i), fun _ _ h => by
      have he := congrArg Fin.val h
      simp only [Fin.val_cast, Fin.val_natAdd, Nat.add_left_cancel_iff] at he
      exact Fin.ext he⟩
  let P (b : Fin (m + m) → Fin 4) (y : Fin n → Position) :=
    (Matrix.of fun i j =>
      g (chartZeroJetSite (α b (β i)) (y (β i))) (chartZeroJetSite (α b (ω j)) (y (ω j)))).det *
      ∏ i, (preparedParentCellProbe D q).jetValue i (α b (ρ i), JetMultiIndex.zero) (y (ρ i))
  let Good (b : Fin (m + m) → Fin 4) :=
    (∀ i : Fin m, (b (Fin.castAdd m i)).val % 2 = 0) ∧
    (∀ i : Fin m, (b (Fin.natAdd m i)).val % 2 ≠ 0)
  let F (b : Fin (m + m) → Fin 4) (σ : Equiv.Perm (Fin n)) (t : Position) :=
    if Good b then P b (fun i => chartSiteCell (t + e.sites (σ i))) *
      ∏ i, chartConstantSiteVector (t + e.sites (σ i)) (α b i) else 0
  have hret (b : Fin (m + m) → Fin 4) (i : Fin (p + 1)) : α b (ρ i) = q.color i := by
    change Fin.append b q.color (Fin.cast hN.symm (Fin.cast hN (Fin.natAdd (m + m) i))) = q.color i
    simp
  have hs (b : Fin (m + m) → Fin 4) (σ : Equiv.Perm (Fin n)) : Summable (F b σ) := by
    by_cases hb : Good b
    · let L (y : Fin n → Position) := (Matrix.of fun i j =>
        g (chartZeroJetSite (α b (β i)) (y (β i))) (chartZeroJetSite (α b (ω j)) (y (ω j)))).det
      obtain ⟨_, T, _, _, hCov, _⟩ := printedPreparedTopBare_pinnedMajorant D
      let C := (Fintype.card (Equiv.Perm (Fin m)) : ℝ) * (T ^ 2) ^ m
      have hC : 0 ≤ C := by dsimp [C]; positivity
      have hL (y : Fin n → Position) : ‖L y‖ ≤ C :=
        bareMatrix_det_norm_le _ (T ^ 2) (fun i j => hCov _ _)
      simpa only [F, P, hb, ite_true, Function.comp_apply] using
        (bareDetPacket_anchor_summable D ρ q (α b) (hret b) (e.sites ∘ σ) L C hC hL)
    · simp only [F, hb, ite_false, summable_zero]
  have hf (b : Fin (m + m) → Fin 4) :
      (if Good b then printedPreparedBarePhysicalChargeSlice D a e q hN b else 0) =
        e.activity a * ∑ σ : Equiv.Perm (Fin n), (Equiv.Perm.sign σ : ℂ) * ∑' t, F b σ t := by
    by_cases hb : Good b
    · rw [ite_eq_left hb]
      simp only [F, hb, ite_true]
      rfl
    · simp only [F, hb, ite_false, tsum_zero, mul_zero, Finset.sum_const_zero]
  change (∑ b, if Good b then printedPreparedBarePhysicalChargeSlice D a e q hN b else 0) = _
  simp_rw [hf]
  rw [← Finset.mul_sum, Finset.sum_comm]
  refine congrArg (e.activity a * ·) (Finset.sum_congr rfl fun σ _ => ?_)
  rw [← Finset.mul_sum, ← Summable.tsum_finsetSum (fun b _ => hs b σ)]
  refine congrArg ((Equiv.Perm.sign σ : ℂ) * ·) (tsum_congr fun t => ?_)
  have h := printedPreparedBare_chargeDet_at_placement D q (x σ t)
  change _ = (Matrix.of fun i j => if chartSiteParity (B σ t i) = 0 ∧
      chartSiteParity (W σ t j) = 1 then planeTopPhysicalLine (B σ t i - W σ t j) else 0).det *
        ∏ i, chartConstantSiteVector (R σ t i) (q.color i) *
          packetAt (q.packet i) (R σ t i - chartCellSite (q.color i) 0) at h
  rw [← h]
  refine Finset.sum_congr rfl fun b _ => ?_
  have hβ (i : Fin m) : α b (β i) = b (Fin.castAdd m i) := by simp [α, β]
  have hω (i : Fin m) : α b (ω i) = b (Fin.natAdd m i) := by simp [α, ω]
  have hprod : (∏ i : Fin n, chartConstantSiteVector (t + e.sites (σ i)) (α b i)) =
      ∏ i : Fin (m + m + (p + 1)), chartConstantSiteVector (x σ t i) (Fin.append b q.color i) :=
    calc
      _ = ∏ i : Fin (m + m + (p + 1)), chartConstantSiteVector (x σ t i) (α b (Fin.cast hN i)) :=
        (Equiv.prod_comp (finCongr hN) _).symm
      _ = _ := Finset.prod_congr rfl fun i _ => by simp [α]
  simp only [F, P, hβ, hω, hret, hprod]
  rfl

/-- The actual bare unary sector of the top output, tested on the next
shell and summed with the physical fast entries. The coefficient is
the ordered packet factorial and the two fast ordering factorials. -/
theorem printedPreparedBare_sum_lowerSector_physicalDet (D : InfraredShellData) :
    ∃ r : ℝ, 0 < r ∧ ∀ (a : ℝ), |a| < r →
      ∀ (e : BareEndpoint) (d : ℕ) (hd : d < e.degree) (q : Probe 1 (2 * (d + 1))),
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
        ((printedPreparedTopOutput D a).term (.inr (.inl (i.val, e)))).lowForm (2 * d)
          (preparedParentCellProbe D q)) =
        (pairNormalization m / ((N.factorial : ℂ) * (m.factorial : ℂ)^2)) *
          (e.activity a * ∑ σ : Equiv.Perm (Fin n), (Equiv.Perm.sign σ : ℂ) *
            ∑' t : Position,
              (Matrix.of fun i j => if chartSiteParity (B σ t i) = 0 ∧
                chartSiteParity (W σ t j) = 1 then planeTopPhysicalLine (B σ t i - W σ t j) else 0).det *
                ∏ i, chartConstantSiteVector (R σ t i) (q.color i) *
                  packetAt (q.packet i) (R σ t i - chartCellSite (q.color i) 0)) := by
  obtain ⟨r, hr, H⟩ := printedPreparedBare_sum_lowerSector_physical D
  refine ⟨r, hr, ?_⟩
  intro a ha e d hd q m n N hN x B W R
  refine (H a ha e d hd q).trans (congrArg
    ((pairNormalization m / ((N.factorial : ℂ) * (m.factorial : ℂ)^2)) * ·) ?_)
  let G (b : Fin (m + m) → Fin 4) :=
    (∀ i : Fin m, (b (Fin.castAdd m i)).val % 2 = 0) ∧
    (∀ i : Fin m, (b (Fin.natAdd m i)).val % 2 ≠ 0)
  refine Eq.trans (b := ∑ b, if G b then printedPreparedBarePhysicalChargeSlice D a e q hN b
    else 0) ?_ (printedPreparedBare_physicalChargeSlice_sum D a e q hN)
  refine Finset.sum_congr rfl fun b _ => ?_
  have hB (i : Fin m) : Fin.append b q.color (Fin.castAdd N (Fin.castAdd m i)) =
      b (Fin.castAdd m i) := Fin.append_left b q.color (Fin.castAdd m i)
  have hW (i : Fin m) : Fin.append b q.color (Fin.castAdd N (Fin.natAdd m i)) =
      b (Fin.natAdd m i) := Fin.append_left b q.color (Fin.natAdd m i)
  change (if (∀ i : Fin m, (Fin.append b q.color (Fin.castAdd N (Fin.castAdd m i))).val % 2 = 0) ∧
      (∀ i : Fin m, (Fin.append b q.color (Fin.castAdd N (Fin.natAdd m i))).val % 2 ≠ 0)
        then printedPreparedBarePhysicalChargeSlice D a e q hN b else 0) = _
  simp only [hB, hW, G]

end TiltedIsing.Impl.Reference.GMT17Printed
