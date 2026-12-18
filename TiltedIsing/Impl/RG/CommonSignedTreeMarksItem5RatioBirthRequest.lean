-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5InheritedBranchRequests

import Mathlib.Tactic

/-! # The primitive ratio birth at the selected Wick child -/

public section

open Classical
open scoped ENNReal

namespace TiltedIsing.Impl.RG.Packet3

private theorem norm_sub_pow_le_of_bounds {x y : ℂ} {R D : ℝ} (hR : 0 ≤ R)
    (hx : ‖x‖ ≤ R) (hy : ‖y‖ ≤ R) (hD : ‖x - y‖ ≤ D) (k : ℕ) :
    ‖x ^ (k + 1) - y ^ (k + 1)‖ ≤ (k + 1 : ℝ) * R ^ k * D := by
  induction k with
  | zero => simpa only [Nat.zero_add, Nat.cast_zero, zero_add, pow_one, pow_zero, one_mul] using hD
  | succ k ih =>
    have hsplit :
        x ^ (k + 2) - y ^ (k + 2) = (x ^ (k + 1) - y ^ (k + 1)) * x +
          y ^ (k + 1) * (x - y) := by
      rw [show k + 2 = (k + 1) + 1 from rfl, pow_succ x, pow_succ y]
      ring
    rw [show k.succ + 1 = k + 2 from rfl, hsplit]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_mul, norm_pow]
    have hD₀ := (norm_nonneg _).trans hD
    have h₁ := mul_le_mul ih hx (norm_nonneg _) (by positivity : 0 ≤ (k + 1 : ℝ) * R ^ k * D)
    have h₂ := mul_le_mul (pow_le_pow_left₀ (norm_nonneg y) hy (k + 1)) hD (norm_nonneg _)
      (pow_nonneg hR _)
    refine (add_le_add h₁ h₂).trans_eq ?_
    push_cast
    rw [pow_succ R k]
    ring

/-- A change in the incoming prescribed normalizer costs one ratio
difference and one degree factor. The bound includes the zero degree
and zero difference without dividing by either activity. -/
theorem item5_norm_invPower_sub_le {x y : ℂ} (hx : x ≠ 0) (hy : y ≠ 0)
    {R : ℝ} (hR : 0 ≤ R) (hIx : ‖x⁻¹‖ ≤ R) (hIy : ‖y⁻¹‖ ≤ R) (k : ℕ) :
    ‖x⁻¹ ^ k - y⁻¹ ^ k‖ ≤ (k : ℝ) * R ^ (k + 1) * ‖x - y‖ := by
  have he : x⁻¹ - y⁻¹ = (y - x) * x⁻¹ * y⁻¹ := by
    field_simp
  have hdiff : ‖x⁻¹ - y⁻¹‖ ≤ R ^ 2 * ‖x - y‖ := by
    calc
      _ = ‖x - y‖ * (‖x⁻¹‖ * ‖y⁻¹‖) := by
        rw [he, norm_mul, norm_mul, norm_sub_rev y x, mul_assoc]
      _ ≤ ‖x - y‖ * (R * R) :=
        mul_le_mul_of_nonneg_left (mul_le_mul hIx hIy (norm_nonneg _) hR) (norm_nonneg _)
      _ = _ := by rw [pow_two, mul_comm]
  cases k with
  | zero => simp
  | succ k =>
    refine (norm_sub_pow_le_of_bounds hR hIx hIy hdiff k).trans_eq ?_
    rw [Nat.cast_succ, show k.succ + 1 = k + 2 from rfl, pow_add R k 2]
    ring

/-- The second request on the original marked child is the incoming
ratio birth. The complete label's gate acts on both scalar weights,
while the recursive occurrence and its segment weights are unchanged. -/
theorem Item5CenteredAddress.cutoffMass_ratioBirthRequest_le
    {D : KernelChart} {r q n j : ℕ}
    {a : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + n)} {e : SourceWord}
    (addr : Item5CenteredAddress a e) (H H' : Hist j)
    (Γ Γ' : CoefficientRgEdge → Fin 2 → Fin 2 → ℂ)
    (mask : (i : Fin (r + 1)) → (Fin (a.words i).length → JetLeg) → Prop)
    (l : Fin n → JetLeg) (x : Fin n → Pt) (k : Fin (r + 1)) (hk : addr.2.2.2.2 = .inl k)
    (old new marked : Item5RemainderSlot → Item5AddressFamily)
    (F : Item5Cutoff) (w : List (Option ℕ) → List Item5WickLink → List (Pt × Pt) → ENNReal)
    {R : ℝ} (hR : 0 ≤ R) (hζ : 1 + KernelChart.z H ≠ 0) (hζ' : 1 + KernelChart.z H' ≠ 0)
    (hI : ‖(1 + KernelChart.z H)⁻¹‖ ≤ R) (hI' : ‖(1 + KernelChart.z H')⁻¹‖ ≤ R) :
    let slot := addr.childSlot l x k
    let requests := addr.childRequests (D := D) H H' Γ Γ' mask l x k
    have hlen : 1 < requests.length := by
      simp only [requests, Item5CenteredAddress.childRequests, hk, ite_true, List.length_cons,
        List.length_nil]
      decide
    (Item5ChildRequest.addressFamily old new marked none (requests.get ⟨1, hlen⟩)).cutoffMass F w ≤
      ENNReal.ofReal (((slot.degree / 2 : ℕ) : ℝ) * R ^ (slot.degree / 2 + 1) *
        ‖KernelChart.z H' - KernelChart.z H‖) * (old slot).cutoffMass F w := by
  intro slot requests hlen
  let ok := addr.2.2.2.1 k (Finset.mem_univ k) = .regular ∧ mask k slot.legs
  let weight (G : Hist j) := if ok then (1 + KernelChart.z G)⁻¹ ^ (slot.degree / 2) else 0
  have hrequest : requests.get ⟨1, hlen⟩ = .oldRemainder slot (weight H' - weight H) := by
    simp only [requests, Item5CenteredAddress.childRequests, hk, ite_true, slot, weight, ok,
      List.get_eq_getElem, List.getElem_cons_succ, List.getElem_cons_zero]
  rw [hrequest]
  change ((old slot).scale (weight H' - weight H)).cutoffMass F w ≤ _
  rw [Item5AddressFamily.cutoffMass_scale]
  apply mul_le_mul_left
  by_cases hok : ok
  · rw [show weight H' = _ from ite_eq_left hok, show weight H = _ from ite_eq_left hok, ← ofReal_norm]
    have he : (1 + KernelChart.z H') - (1 + KernelChart.z H) = KernelChart.z H' - KernelChart.z H := by
      ring
    exact ENNReal.ofReal_le_ofReal ((item5_norm_invPower_sub_le hζ' hζ hR hI' hI _).trans_eq
      (congrArg (fun z : ℂ => _ * ‖z‖) he))
  · simp only [weight, hok, ite_false, sub_self, enorm_zero, zero_le]

end TiltedIsing.Impl.RG.Packet3
