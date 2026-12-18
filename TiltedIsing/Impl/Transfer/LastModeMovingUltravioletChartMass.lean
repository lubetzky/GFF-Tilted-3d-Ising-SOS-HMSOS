-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.LastModeMovingUltravioletAnchoredMass
import Mathlib.Tactic

/-! # Weighted mass of the moving ultraviolet chart -/

public section

namespace TiltedIsing.Impl.Transfer

open RG Lozenge Grassmann
open scoped Classical ENNReal

local notation "Q[" Γ "]" => (ℤ × ℤ) ⧸ Γ

private theorem ultravioletGroupedSiteRows_order_zero
    {Γ : AddSubgroup (ℤ × ℤ)} {d : ℕ}
    (b : Fin (2 * d) → Bool) (x : Fin (2 * d) → Q[Γ])
    (c : Finset (Fin (2 * d)) → ℂ) (n : ℕ)
    (a : Fin (n + 2) → JetLeg) (ha : jetWordOrder a ≠ 0) (z : Fin (n + 2) → Q[Γ]) :
    lastMode_ultravioletGroupedSiteRows b x c n a z = 0 := by
  unfold lastMode_ultravioletGroupedSiteRows
  apply Finset.sum_eq_zero
  intro U _
  split_ifs with h
  swap
  · rfl
  apply Finset.sum_eq_zero
  intro w _
  split_ifs with hw
  · exfalso
    apply ha
    rw [← hw.1]
    simp [jetWordOrder, ultravioletWordLabels, JetMultiIndex.order, JetMultiIndex.zero]
  · rfl

/-- The weighted ultraviolet chart mass is bounded by spatial word mass
per quotient site, with the same engineering weight at every degree.
The site expansion uses only derivative order zero. -/
theorem lastMode_ultravioletChartMass_le
    (Γ : AddSubgroup (ℤ × ℤ)) [Fintype Q[Γ]]
    (τ : Fin 2 → AddChar (ℤ × ℤ) ℂ) (hτ : ∀ w x, ‖τ w x‖ = 1)
    {d : ℕ} (b : Fin (2 * d) → Bool) (x : Fin (2 * d) → Q[Γ])
    (c : Finset (Fin (2 * d)) → ℂ)
    (κ ρ s : ℝ) (hρ : 0 < ρ) (hs : 0 < s) :
    finiteVolumeJetRowNorm Γ (lastModeUltravioletRelativeRows Γ τ
        (lastModeUltravioletMeanRows Γ (lastMode_ultravioletGroupedSiteRows b x c))) κ ρ s ≤
      ∑' n : ℕ, ENNReal.ofReal ((Fintype.card Q[Γ] : ℝ)⁻¹ *
        ∑ U : Finset (Fin (2 * d)),
          if h : U.card = n + 2 then
            (2 : ℝ) ^ (n + 2) *
              ((ρ ^ (n + 2) * s ^ ((n + 2 : ℝ) / 2 - 2)) *
                Real.exp (κ * Real.sqrt (s * finiteVolumeJetDiameter Γ
                  (x ∘ U.orderEmbOfFin h)))) * ‖c U‖
          else 0) := by
  let K := lastMode_ultravioletGroupedSiteRows b x c
  let A := lastModeUltravioletMeanRows Γ K
  let W (n : ℕ) (z : Fin (n + 2) → Q[Γ]) :=
    (ρ ^ (n + 2) * s ^ ((n + 2 : ℝ) / 2 - 2)) *
      Real.exp (κ * Real.sqrt (s * finiteVolumeJetDiameter Γ z))
  have hW (n) (z) : 0 ≤ W n z := by dsimp [W]; positivity
  have hshift (n) (z : Fin (n + 2) → Q[Γ]) (t : Q[Γ]) :
      W n (fun j => z j + t) = W n z := by
    simp only [W, finiteVolumeJetDiameter, add_sub_add_right_eq_sub]
  have hjet (n) (a : Fin (n + 2) → JetLeg) (z : Fin (n + 2) → Q[Γ]) :
      s ^ jetWordOrder a * ‖A n a z‖ = ‖A n a z‖ := by
    by_cases h : jetWordOrder a = 0
    · simp [h]
    · have hz : A n a z = 0 := by
        simp [A, K, lastModeUltravioletMeanRows, ultravioletGroupedSiteRows_order_zero b x c n a h]
      simp [hz]
  rw [lastModeUltravioletRelativeRows_weightedNorm Γ τ hτ _ κ ρ s hρ hs,
    ENNReal.tsum_sigma']
  apply ENNReal.tsum_le_tsum
  intro n
  simp only [tsum_fintype, Fintype.sum_prod_type]
  have hterm (a : Fin (n + 2) → JetLeg) (z : Fin (n + 1) → Q[Γ]) :
      (ρ ^ (n + 2) * s ^ ((n + 2 : ℝ) / 2 - 2)) *
        (s ^ jetWordOrder a *
          Real.exp (κ * Real.sqrt (s * finiteVolumeJetDiameter Γ (Fin.cons 0 z)))) *
        ‖A n a (Fin.cons 0 z)‖ = W n (Fin.cons 0 z) * ‖A n a (Fin.cons 0 z)‖ := by
    calc
      _ = W n (Fin.cons 0 z) * (s ^ jetWordOrder a * ‖A n a (Fin.cons 0 z)‖) := by
        dsimp only [W]
        ring
      _ = _ := by rw [hjet]
  let f (a : Fin (n + 2) → JetLeg) (z : Fin (n + 1) → Q[Γ]) :=
    W n (Fin.cons 0 z) * ‖A n a (Fin.cons 0 z)‖
  have hf a z : 0 ≤ f a z := mul_nonneg (hW _ _) (norm_nonneg _)
  have hinner (a : Fin (n + 2) → JetLeg) :
      (∑ z, ENNReal.ofReal ((ρ ^ (n + 2) * s ^ ((n + 2 : ℝ) / 2 - 2)) *
        (s ^ jetWordOrder a * Real.exp (κ * Real.sqrt (s * finiteVolumeJetDiameter Γ
          (Fin.cons 0 z)))) * ‖A n a (Fin.cons 0 z)‖)) =
        ENNReal.ofReal (∑ z, f a z) := by
    rw [ENNReal.ofReal_sum_of_nonneg (fun z _ => hf a z)]
    exact Finset.sum_congr rfl (fun z _ => congrArg ENNReal.ofReal (hterm a z))
  change (∑ a : Fin (n + 2) → JetLeg, ∑ z : Fin (n + 1) → Q[Γ],
    ENNReal.ofReal ((ρ ^ (n + 2) * s ^ ((n + 2 : ℝ) / 2 - 2)) *
      (s ^ jetWordOrder a * Real.exp (κ * Real.sqrt (s * finiteVolumeJetDiameter Γ
        (Fin.cons 0 z)))) * ‖A n a (Fin.cons 0 z)‖)) ≤ _
  simp only [hinner]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun a _ => Finset.sum_nonneg (fun z _ => hf a z))]
  apply ENNReal.ofReal_le_ofReal
  refine (lastMode_ultravioletAnchoredMass_le Γ b x c n (W n) (hW n) (hshift n)).trans_eq ?_
  congr 1
  apply Finset.sum_congr rfl
  intro U _
  split_ifs with h
  · simp [Finset.sum_const, nsmul_eq_mul, W, mul_assoc]
  · rfl

end TiltedIsing.Impl.Transfer
