-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.LastModeMovingUltravioletAnchoredRows
import Mathlib.Tactic

/-! # Absolute mass of the moving ultraviolet words -/

public section

namespace TiltedIsing.Impl.Transfer

open RG Lozenge Grassmann
open scoped Classical ENNReal

local notation "Q[" Γ "]" => (ℤ × ℤ) ⧸ Γ

/-- The first surviving site fixes the translating origin uniquely.
Regrouping the signed words costs at most their absolute mass, with one
sum over the two flavours at each surviving slot. The distance weight
can be evaluated on the original tuple if it is translation invariant. -/
theorem lastMode_ultravioletAnchoredMass_le
    (Γ : AddSubgroup (ℤ × ℤ)) [Fintype Q[Γ]] {d : ℕ}
    (b : Fin (2 * d) → Bool) (x : Fin (2 * d) → Q[Γ])
    (c : Finset (Fin (2 * d)) → ℂ) (n : ℕ)
    (W : (Fin (n + 2) → Q[Γ]) → ℝ) (hW : ∀ z, 0 ≤ W z)
    (hshift : ∀ z (t : Q[Γ]), W (fun j => z j + t) = W z) :
    (∑ a : Fin (n + 2) → JetLeg, ∑ z : Fin (n + 1) → Q[Γ],
      W (Fin.cons 0 z) *
        ‖lastModeUltravioletMeanRows Γ (lastMode_ultravioletGroupedSiteRows b x c)
          n a (Fin.cons 0 z)‖) ≤
    (Fintype.card Q[Γ] : ℝ)⁻¹ *
      ∑ U : Finset (Fin (2 * d)),
        if h : U.card = n + 2 then
          ∑ _w : Fin (n + 2) → Fin 2, W (x ∘ U.orderEmbOfFin h) * ‖c U‖
        else 0 := by
  let q : ℝ := (Fintype.card Q[Γ] : ℝ)⁻¹
  let zt (z : Fin (n + 1) → Q[Γ]) (t : Q[Γ]) := fun j =>
    (Fin.cons 0 z : Fin (n + 2) → Q[Γ]) j + t
  let M (a : Fin (n + 2) → JetLeg) (z : Fin (n + 1) → Q[Γ]) (t : Q[Γ])
      (U : Finset (Fin (2 * d))) :=
    if h : U.card = n + 2 then
      let e := U.orderEmbOfFin h
      ∑ w : Fin (n + 2) → Fin 2,
        if ultravioletWordLabels e b w = a ∧ x ∘ e = zt z t then
          W (Fin.cons 0 z) * ‖c U‖ else 0
    else 0
  have hnorm (a : Fin (n + 2) → JetLeg) (z : Fin (n + 1) → Q[Γ]) (t : Q[Γ]) :
      W (Fin.cons 0 z) * ‖lastMode_ultravioletGroupedSiteRows b x c n a (zt z t)‖ ≤
        ∑ U, M a z t U := by
    unfold lastMode_ultravioletGroupedSiteRows
    apply (mul_le_mul_of_nonneg_left (norm_sum_le _ _) (hW _)).trans
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro U _
    by_cases h : U.card = n + 2
    · simp only [M, dite_eq_left h]
      apply (mul_le_mul_of_nonneg_left (norm_sum_le _ _) (hW _)).trans
      rw [Finset.mul_sum]
      apply Finset.sum_le_sum
      intro w _
      split_ifs <;> simp
    · simp [M, h]
  have hcollapse (U : Finset (Fin (2 * d))) :
      (∑ a, ∑ z, ∑ t, M a z t U) =
        if h : U.card = n + 2 then
          ∑ _w : Fin (n + 2) → Fin 2, W (x ∘ U.orderEmbOfFin h) * ‖c U‖
        else 0 := by
    by_cases h : U.card = n + 2
    · simp only [M, dite_eq_left h]
      let e := U.orderEmbOfFin h
      have hsingle (w : Fin (n + 2) → Fin 2) :
          (∑ a : Fin (n + 2) → JetLeg, ∑ z : Fin (n + 1) → Q[Γ], ∑ t : Q[Γ],
            if ultravioletWordLabels e b w = a ∧ x ∘ e = zt z t then
              W (Fin.cons 0 z) * ‖c U‖ else 0) = W (x ∘ e) * ‖c U‖ := by
        let v := x ∘ e
        let s := v 0
        let y : Fin (n + 1) → Q[Γ] := fun j => v j.succ - s
        have hzt (z) (t) : v = zt z t ↔ z = y ∧ t = s := by
          constructor
          · intro he
            have ht : t = s := by simpa [s, zt] using (congrFun he 0).symm
            refine ⟨?_, ht⟩
            funext j
            simpa [y, zt, ht, eq_sub_iff_add_eq] using (congrFun he j.succ).symm
          · rintro ⟨rfl, rfl⟩
            funext j
            refine Fin.cases ?_ (fun i => ?_) j
            · simp [s, zt]
            · simp [zt, y]
        have hweight : W (Fin.cons 0 y) = W v := by
          rw [show v = zt y s from (hzt y s).2 ⟨rfl, rfl⟩]
          exact (hshift (Fin.cons 0 y) s).symm
        simp only [show x ∘ e = v from rfl, hzt, ite_and]
        simp [eq_comm (a := ultravioletWordLabels e b w), hweight]
      simp_rw [Finset.sum_comm (s := (Finset.univ : Finset Q[Γ]))
        (t := (Finset.univ : Finset (Fin (n + 2) → Fin 2)))]
      simp_rw [Finset.sum_comm (s := (Finset.univ : Finset (Fin (n + 1) → Q[Γ])))
        (t := (Finset.univ : Finset (Fin (n + 2) → Fin 2)))]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl (fun w _ => hsingle w)
    · simp [M, h]
  calc
    _ ≤ q * ∑ a, ∑ z, ∑ t, ∑ U, M a z t U := by
      simp only [Finset.mul_sum, q]
      gcongr with a _ z _
      apply (mul_le_mul_of_nonneg_left
        (lastModeUltravioletMeanRows_norm_le Γ _ n a (Fin.cons 0 z)) (hW _)).trans
      calc
        _ = q * ∑ t, W (Fin.cons 0 z) *
              ‖lastMode_ultravioletGroupedSiteRows b x c n a (zt z t)‖ := by
          rw [← Finset.mul_sum]
          dsimp only [q, zt]
          ring
        _ ≤ q * ∑ t, ∑ U, M a z t U := mul_le_mul_of_nonneg_left
          (Finset.sum_le_sum (fun t _ => hnorm a z t)) (by dsimp [q]; positivity)
        _ = _ := by simp only [q, Finset.mul_sum]
    _ = _ := by
      congr 1
      simp_rw [Finset.sum_comm (s := (Finset.univ : Finset Q[Γ]))
        (t := (Finset.univ : Finset (Finset (Fin (2 * d)))))]
      simp_rw [Finset.sum_comm (s := (Finset.univ : Finset (Fin (n + 1) → Q[Γ])))
        (t := (Finset.univ : Finset (Finset (Fin (2 * d)))))]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl (fun U _ => hcollapse U)

end TiltedIsing.Impl.Transfer
