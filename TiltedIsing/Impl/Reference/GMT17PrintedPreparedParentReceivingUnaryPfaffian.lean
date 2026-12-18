-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentReceivingUnaryPointTest
public import TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentReceivingInheritedContourSign
import all TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentReceivingMixedOccurrenceRow
import Mathlib.Tactic

/-! # Recover the signed Pfaffian from a unary child's directed colour rows -/

public section

namespace TiltedIsing.Impl.Reference.GMT17Printed

open Classical GMT17Native TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Packet3 TiltedIsing.Impl.Grassmann

private theorem unaryRestoredComponent_eq_zero_of_ne (D : InfraredShellData)
    (j : ℕ) {n : ℕ} (q : Probe (j + 1) n) (i : Fin n)
    (α : Fin 4) (F : PlaneField) (hα : α ≠ q.color i) :
    preparedParentRestoredCellFieldTest D q 0 i (preparedParentChargeComponent α F) = 0 := by
  have H := preparedParentRetainedComponent_hasSum D j q i α F 0 0
  change HasSum (fun x => preparedParentSampledRetainedComponentValue D j q i α F 0 0 x)
    (preparedParentRestoredCellFieldTest D q (preparedParentCellAnchorEquiv (0, 0)) i
      (preparedParentChargeComponent α F)) at H
  rw [preparedParentCellAnchor_zero] at H
  have he (x : Fin 2 → ℤ) :
      preparedParentSampledRetainedComponentValue D j q i α F 0 0 x = 0 := by
    unfold preparedParentSampledRetainedComponentValue
    simp [preparedParentAnchorCharge, hα]
  simp only [he] at H
  exact H.unique hasSum_zero

private theorem unary_packedCharge_sum {m n : ℕ} (q : Fin n → Fin 4)
    (f : (Fin (m + n) → Fin 4) → ℂ)
    (h : ∀ α, (∃ i, α (Fin.natAdd m i) ≠ q i) → f α = 0) :
    (∑ β : Fin m → Fin 4, f (Fin.append β q)) = ∑ α, f α := by
  let E : ((Fin m → Fin 4) × (Fin n → Fin 4)) ≃ (Fin (m + n) → Fin 4) :=
    (Equiv.sumArrowEquivProdArrow (Fin m) (Fin n) (Fin 4)).symm.trans
      (Equiv.arrowCongr' finSumFinEquiv (Equiv.refl (Fin 4)))
  have hE (a : (Fin m → Fin 4) × (Fin n → Fin 4)) : E a = Fin.append a.1 a.2 := by
    funext i
    refine Fin.addCases (fun k => ?_) (fun k => ?_) i
    · rw [Fin.append_left]
      simp [E, ← finSumFinEquiv_apply_left]
      rfl
    · rw [Fin.append_right]
      simp [E, ← finSumFinEquiv_apply_right]
      rfl
  rw [← E.sum_comp f, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun β _ => ?_
  rw [Finset.sum_eq_single q]
  · rw [hE]
  · intro γ _ hγ
    rw [hE]
    apply h
    obtain ⟨i, hi⟩ : ∃ i, γ i ≠ q i := by
      by_contra! H
      exact hγ (funext H)
    exact ⟨i, by rwa [Fin.append_right]⟩
  · simp

private theorem unary_directedDet_mask {m : ℕ} (B W : Fin m → Fin 4)
    (L : Fin m → Fin m → ℂ) :
    (if (∀ i, (B i).val % 2 = 0) ∧ (∀ i, (W i).val % 2 = 1) then
      (Matrix.of L).det else 0) =
    (Matrix.of fun i k => if (B i).val % 2 = 0 ∧ (W k).val % 2 = 1 then L i k else 0).det := by
  by_cases hb : ∀ i, (B i).val % 2 = 0
  · by_cases hw : ∀ i, (W i).val % 2 = 1
    · simp [hb, hw]
    · obtain ⟨k, hk⟩ := not_forall.mp hw
      rw [ite_eq_right (fun h => hw h.2)]
      symm
      exact Matrix.det_eq_zero_of_column_eq_zero k (fun i => by simp [hk])
  · obtain ⟨i, hi⟩ := not_forall.mp hb
    rw [ite_eq_right (fun h => hb h.1)]
    symm
    exact Matrix.det_eq_zero_of_row_eq_zero i (fun k => by simp [hi])

/-- The directed fast order sum at one inherited unary input point.
After the two fast factorials, the fast complement carries the original
signed Pfaffian while the retained embedding and its cell packets stay
fixed. The charge sum is over the original input occurrences. -/
theorem printedPreparedUnary_directedChargeSum_eq_pfaffianSelection_onProbe {j d m l : ℕ}
    (D : InfraredShellData) (h : Hist (j + 1)) (hz : ‖KernelChart.z h‖ < 1)
    (hlq : 1 ≤ l) (q : Probe l (2 * (d + 1))) (degree : Fin 1 → ℕ)
    (hl : (planeSlots degree).length = m + m + 2 * (d + 1))
    (F : PlaneSlot degree → PlaneField) :
    let N := 2 * (d + 1)
    let M := m + m + N
    let Y (i : Fin M) := (planeSlots degree).get (Fin.cast hl.symm i)
    let b (i : Fin m) := Fin.castAdd N (Fin.castAdd m i)
    let w (i : Fin m) := Fin.castAdd N (Fin.natAdd m i)
    let r (i : Fin N) := Fin.natAdd (m + m) i
    let G (i : Fin N) (p : PlaneField) := preparedParentRestoredCellFieldTest D q 0 i p
    let C := planeFieldCovariance (chartNativeFourierLine (j + 1) (KernelChart.z h))
    (pairNormalization m / (m.factorial : ℂ)^2) *
      (∑ π : Equiv.Perm (Fin M), (π.sign : ℂ) *
        ∑ β : Fin (m + m) → Fin 4,
          if (∀ i : Fin m, (β (Fin.castAdd m i)).val % 2 = 0) ∧
              (∀ i : Fin m, (β (Fin.natAdd m i)).val % 2 = 1) then
            (Matrix.of fun i k => preparedParentSampledFastEntry D h
              (β (Fin.castAdd m i)) (β (Fin.natAdd m k))
              (F (Y (π (b i)))) (F (Y (π (w k))))).det *
              ∏ i, G i (preparedParentChargeComponent (q.color i) (F (Y (π (r i)))))
          else 0) =
    ∑ e : Fin N ↪ PlaneSlot degree, ∑ α : PlaneSlot degree → Fin 4,
      let A : PlaneWickDatum 1 d := ⟨degree, e, fun _ => (0, 0)⟩
      let V (i : PlaneSlot degree) := preparedParentChargeComponent (α i) (F i)
      let fast := planeInternalSlots A
      planeExternalSign A * planePfaffian (fun u v => C (V u) (V v)) fast.length fast *
        ∏ i, G i (V (e i)) := by
  classical
  intro N M Y b w r G C
  let charge (α : Fin M → Fin 4) (π : Equiv.Perm (Fin M)) :=
    (Matrix.of fun i k =>
      let a := α (b i)
      let e := α (w k)
      if a.val % 2 = 0 ∧ e.val % 2 = 1 then
        C (preparedParentChargeComponent a (F (Y (π (b i)))))
          (preparedParentChargeComponent e (F (Y (π (w k)))))
      else 0).det *
      ∏ i, G i (preparedParentChargeComponent (α (r i)) (F (Y (π (r i)))))
  have hχ (π : Equiv.Perm (Fin M)) (β : Fin (m + m) → Fin 4) :
      charge (Fin.append β q.color) π =
        (if (∀ i : Fin m, (β (Fin.castAdd m i)).val % 2 = 0) ∧
            (∀ i : Fin m, (β (Fin.natAdd m i)).val % 2 = 1) then
          (Matrix.of fun i k => preparedParentSampledFastEntry D h
            (β (Fin.castAdd m i)) (β (Fin.natAdd m k))
            (F (Y (π (b i)))) (F (Y (π (w k))))).det *
            ∏ i, G i (preparedParentChargeComponent (q.color i) (F (Y (π (r i)))))
        else 0) := by
    dsimp only [charge, b, w, r]
    simp only [Fin.append_left, Fin.append_right]
    rw [← unary_directedDet_mask (fun i => β (Fin.castAdd m i)) (fun k => β (Fin.natAdd m k))]
    split_ifs with hb
    · congr 2
      ext i k
      exact ((preparedParentChargeFastEntry_hasSum D (Nat.succ_pos j) h hz
        _ _ (hb.1 i) (hb.2 k) _ _).tsum_eq).symm
    · exact zero_mul _
  have hpack (π : Equiv.Perm (Fin M)) :
      (∑ β : Fin (m + m) → Fin 4, charge (Fin.append β q.color) π) = ∑ α, charge α π := by
    refine unary_packedCharge_sum q.color (fun α => charge α π) ?_
    intro α hα
    obtain ⟨i, hi⟩ := hα
    have hzero : G i (preparedParentChargeComponent (α (r i)) (F (Y (π (r i))))) = 0 := by
      cases l with
      | zero => omega
      | succ k => exact unaryRestoredComponent_eq_zero_of_ne D k q i _ _ hi
    have hprod : (∏ k, G k (preparedParentChargeComponent (α (r k)) (F (Y (π (r k)))))) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ i) hzero
    simp only [charge, hprod, mul_zero]
  let EY : Fin M ≃ PlaneSlot degree :=
    (finCongr hl.symm).trans (List.Nodup.getEquivOfForallMemList (planeSlots degree)
      (planeSlots_nodup degree) (fun b => planeSlots_mem b))
  let E (π : Equiv.Perm (Fin M)) := Equiv.arrowCongr' (π.trans EY) (Equiv.refl (Fin 4))
  have hE (π : Equiv.Perm (Fin M)) (α : PlaneSlot degree → Fin 4) :
      (E π).symm α = α ∘ Y ∘ π := rfl
  have hreindex (π : Equiv.Perm (Fin M)) :
      (∑ α : Fin M → Fin 4, charge α π) =
        ∑ α : PlaneSlot degree → Fin 4, charge (α ∘ Y ∘ π) π := by
    simpa only [hE] using (E π).symm.sum_comp (fun α => charge α π) |>.symm
  have hsum : (∑ π : Equiv.Perm (Fin M), (π.sign : ℂ) *
      ∑ α : PlaneSlot degree → Fin 4, charge (α ∘ Y ∘ π) π) =
      ∑ α : PlaneSlot degree → Fin 4, ∑ π : Equiv.Perm (Fin M),
        (π.sign : ℂ) * charge (α ∘ Y ∘ π) π := by
    simp_rw [Finset.mul_sum]
    exact Finset.sum_comm
  simp_rw [← hχ, hpack, hreindex]
  rw [hsum, Finset.mul_sum]
  rw [Finset.sum_comm (s := (Finset.univ : Finset (Fin N ↪ PlaneSlot degree)))]
  refine Finset.sum_congr rfl fun α _ => ?_
  let X := Fin 4 × PlaneField
  let polarity (u : X) : ℤ := ((u.1.val % 2 : ℕ) : ℤ)
  let V (i : PlaneSlot degree) := preparedParentChargeComponent (α i) (F i)
  let L (u v : X) := C (preparedParentChargeComponent u.1 u.2) (preparedParentChargeComponent v.1 v.2)
  have hL (u v : X) : L u v = -L v u :=
    preparedParentFoldedFieldCovariance_skew (j + 1) _ hz _ _
  have hsame (u v : X) (hp : polarity u = polarity v) : L u v = 0 := by
    apply preparedParentChargeComponent_pairing_eq_zero_of_same_parity (j + 1) _ hz
    dsimp only [polarity] at hp
    exact_mod_cast hp
  have hp (u : X) : polarity u = 0 ∨ polarity u = 1 := by
    dsimp [polarity]
    omega
  have H := printedPrepared_polarizedDet_eq_orderedSelection polarity L hL hsame hp
    degree hl (fun i => (α i, F i)) (fun i v => G i (V v))
  have hzero (u : X) : polarity u = 0 ↔ u.1.val % 2 = 0 := by
    dsimp only [polarity]
    omega
  have hone (u : X) : polarity u = 1 ↔ u.1.val % 2 = 1 := by
    dsimp only [polarity]
    omega
  simpa only [charge, Function.comp_apply, hzero, hone, L, V, Y, b, w, r] using H

/-- The directed fast order sum at one inherited unary input point.
After the two fast factorials, the fast complement carries the original
signed Pfaffian while the retained embedding and its cell packets stay
fixed. The charge sum is over the original input occurrences. -/
theorem printedPreparedUnary_directedChargeSum_eq_pfaffianSelection {j d m : ℕ}
    (D : InfraredShellData) (h : Hist (j + 1)) (hz : ‖KernelChart.z h‖ < 1)
    (q : Probe (j + 2) (2 * (d + 1))) (degree : Fin 1 → ℕ)
    (hl : (planeSlots degree).length = m + m + 2 * (d + 1))
    (F : PlaneSlot degree → PlaneField) :
    let N := 2 * (d + 1)
    let M := m + m + N
    let Y (i : Fin M) := (planeSlots degree).get (Fin.cast hl.symm i)
    let b (i : Fin m) := Fin.castAdd N (Fin.castAdd m i)
    let w (i : Fin m) := Fin.castAdd N (Fin.natAdd m i)
    let r (i : Fin N) := Fin.natAdd (m + m) i
    let G (i : Fin N) (p : PlaneField) := preparedParentRestoredCellFieldTest D q 0 i p
    let C := planeFieldCovariance (chartNativeFourierLine (j + 1) (KernelChart.z h))
    (pairNormalization m / (m.factorial : ℂ)^2) *
      (∑ π : Equiv.Perm (Fin M), (π.sign : ℂ) *
        ∑ β : Fin (m + m) → Fin 4,
          if (∀ i : Fin m, (β (Fin.castAdd m i)).val % 2 = 0) ∧
              (∀ i : Fin m, (β (Fin.natAdd m i)).val % 2 = 1) then
            (Matrix.of fun i k => preparedParentSampledFastEntry D h
              (β (Fin.castAdd m i)) (β (Fin.natAdd m k))
              (F (Y (π (b i)))) (F (Y (π (w k))))).det *
              ∏ i, G i (preparedParentChargeComponent (q.color i) (F (Y (π (r i)))))
          else 0) =
    ∑ e : Fin N ↪ PlaneSlot degree, ∑ α : PlaneSlot degree → Fin 4,
      let A : PlaneWickDatum 1 d := ⟨degree, e, fun _ => (0, 0)⟩
      let V (i : PlaneSlot degree) := preparedParentChargeComponent (α i) (F i)
      let fast := planeInternalSlots A
      planeExternalSign A * planePfaffian (fun u v => C (V u) (V v)) fast.length fast *
        ∏ i, G i (V (e i)) := by
  exact printedPreparedUnary_directedChargeSum_eq_pfaffianSelection_onProbe D h hz (by omega) q degree hl F

end TiltedIsing.Impl.Reference.GMT17Printed
