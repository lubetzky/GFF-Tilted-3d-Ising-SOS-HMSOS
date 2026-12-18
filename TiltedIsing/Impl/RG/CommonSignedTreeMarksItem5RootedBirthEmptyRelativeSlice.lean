-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5RootedBirthEmptySelectedMajorant

/-! # Complete-label sum of the selected empty request -/

@[expose] public section

open Classical
open scoped ENNReal

namespace TiltedIsing.Impl.RG.Packet3.Item5BranchPlacementLabel

open Item5InputComponent

/-- Label price before the degree factorial and engineering factor.
Only the old regular predecessor contributes to the ratio term. -/
noncomputable def emptyBirthRelativeLabelSlice {D : KernelChart} {j n : ℕ}
    (X : Item5PrimitivePrefix D) (H K : Hist j) (F : Item5Cutoff) (κ τ R : ℝ)
    (keep : List (Option ℕ) → Prop) (kind : Item5InputComponent)
    (l : Fin n → JetLeg) : ENNReal :=
  ENNReal.ofReal (birthLocalLabelSlice D H K κ R keep kind l) +
    if kind = .regular then
      ENNReal.ofReal (18 * ‖KernelChart.z K - KernelChart.z H‖) *
        ENNReal.ofReal (Item5OrdinaryRow.regularActivitySlice
          (emptyBirthPredecessorRows X j F τ keep) κ (infraredScale D.shell j) n l)
    else 0

/-- The original color mask, field pivot and signed displacement charge
survive the position sum of a selected empty request. The same
degree allowance then covers the local and ratio contributions. -/
theorem emptyBirthRelativeMass_pinned_sum_le {D : KernelChart} {j r q n : ℕ}
    (X : Item5PrimitivePrefix D) (H K : Hist (j + 1))
    (Γ Γ' : CoefficientRgEdge → Fin 2 → Fin 2 → ℂ)
    (hζ : 1 + KernelChart.z H ≠ 0) (hξ : 1 + KernelChart.z K ≠ 0)
    (hζmax : ‖1 + KernelChart.z H‖ ≤ 2)
    (a : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + n))
    (mask : (i : Fin (r + 1)) → (Fin (a.words i).length → JetLeg) → Prop)
    (i : Fin (r + 1)) (hi : 2 ≤ (a.words i).length)
    (p : Fin (a.words i).length) (kind : Item5InputComponent)
    (α : Fin (q + q + n) → JetLeg) (F : Item5Cutoff) (κ τ b R : ℝ) (hb : 0 < b) (hR : 0 ≤ R)
    (keep : List (Option ℕ) → Prop) :
    let s := infraredScale D.shell (j + 1)
    let A := emptyBirthPredecessorRows X (j + 1) F τ keep
    let ζ := 1 + KernelChart.z H
    let t := (a.words i).length
    let l := α ∘ (a.words i).get
    let V := Item5CenteredState.localState D
    let L := (item5CenteredChild a mask (V.component H Γ [] kind) i (fun h => (α h, 0))).1
    Item5OrdinaryRow.mass A κ b s s < ⊤ →
      ENNReal.ofReal (L.elim 1 (fun _ => R)) *
        (∑' x : {x : Fin t → Pt // x p = 0},
          emptyBirthRelativeMass X H K Γ Γ' a mask i kind α x.val F κ τ keep) ≤
        ‖ζ⁻¹ ^ (t / 2)‖ₑ * (ENNReal.ofReal ((17 / 16 : ℝ) ^ t) *
          if mask i l then emptyBirthRelativeLabelSlice X H K F κ τ R keep kind l else 0) := by
  intro s A ζ t l V L hfin
  let N := ‖ζ⁻¹ ^ (t / 2)‖ₑ
  let S := ENNReal.ofReal ((17 / 16 : ℝ) ^ t)
  let C := ENNReal.ofReal (L.elim 1 (fun _ => R))
  let B := ENNReal.ofReal (18 * ‖KernelChart.z K - KernelChart.z H‖)
  let Q := ENNReal.ofReal (Item5OrdinaryRow.regularActivitySlice A κ s t l)
  let W (x : Fin t → Pt) :=
    ENNReal.ofReal (s ^ jetWordOrder l * Real.exp (κ * wickSpatialLength (wickSpatialSites s x)))
  let G (x : Fin t → Pt) :=
    let z := item5CentresForChild a i α (fun k => (l k, x k))
    if keep [] then ‖(item5CenteredChild a mask (V.component K Γ' [] kind) i z).2 -
      (item5CenteredChild a mask (V.component H Γ [] kind) i z).2‖ₑ else 0
  let w := Item5AddressFamily.allSegmentsWeight D τ keep
  let A₀ (x : Fin t → Pt) := (X.addressRemainder (j + 1) ⟨[], t, l, x⟩).cutoffMass F w
  let J := {x : Fin t → Pt // x p = 0}
  have hS : 1 ≤ S := by
    rw [← ENNReal.ofReal_one]
    apply ENNReal.ofReal_le_ofReal
    exact one_le_pow₀ (by norm_num)
  have hloc :
      C * (∑' x : J, W x.val * G x.val) ≤
        N * (if mask i l then ENNReal.ofReal (birthLocalLabelSlice D H K κ R keep kind l) else 0) :=
    item5_birthLocal_pinned_sum_le H K Γ Γ' hζ hξ hζmax a mask i hi p kind α κ b R hb hR keep
  have hratio :
      C * (∑' x : J, W x.val *
        (if kind = .regular ∧ mask i l then (B * S * N) * A₀ x.val else 0)) ≤
        N * (S * if mask i l then (if kind = .regular then B * Q else 0) else 0) := by
    by_cases hm : mask i l
    · by_cases hc : kind = .regular
      · have hC : C = 1 := by simp [C, L, hc, Item5CenteredState.component, item5CenteredChild]
        simp only [hC, hc, hm, and_self, ite_true, one_mul]
        simp_rw [mul_left_comm (W _), ENNReal.tsum_mul_left]
        have hsum : (∑' x : J, W x.val * A₀ x.val) = Q :=
          emptyBirthPredecessor_pinned_sum X (j + 1) F κ τ b hb keep hi p l hfin
        rw [hsum]
        exact le_of_eq (by ac_rfl)
      · simp [hc]
    · simp [hm]
  change C * (∑' x : J, W x.val * (G x.val +
      if kind = .regular ∧ mask i l then (B * S * N) * A₀ x.val else 0)) ≤ _
  simp_rw [mul_add (W _)]
  rw [ENNReal.tsum_add, mul_add]
  have hloc' := hloc.trans (mul_le_mul_right
    (le_mul_of_one_le_left' hS :
      (if mask i l then ENNReal.ofReal (birthLocalLabelSlice D H K κ R keep kind l) else 0) ≤
        S * (if mask i l then ENNReal.ofReal (birthLocalLabelSlice D H K κ R keep kind l) else 0)) N)
  refine (add_le_add hloc' hratio).trans_eq ?_
  rw [← mul_add, ← mul_add]
  change N * (S * ((if mask i l then
    ENNReal.ofReal (birthLocalLabelSlice D H K κ R keep kind l) else 0) +
    if mask i l then (if kind = .regular then B * Q else 0) else 0)) =
      N * (S * if mask i l then emptyBirthRelativeLabelSlice X H K F κ τ R keep kind l else 0)
  by_cases hm : mask i l <;>
    simp only [hm, ite_true, ite_false, emptyBirthRelativeLabelSlice, B, Q, A, s, t, add_zero]

end TiltedIsing.Impl.RG.Packet3.Item5BranchPlacementLabel
