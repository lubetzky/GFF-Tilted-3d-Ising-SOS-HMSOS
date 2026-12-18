-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorUVPrincipalCompensatorMass
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorUVLongWindowMass
import Mathlib.Tactic

/-! # A physical cap for the UV receiving-column constant -/

public section

namespace TiltedIsing.Impl.RG.Packet3.PhysicalT3Successor

open TiltedIsing.Impl.RG.Packet3 Transfer

/-- The six onsite compensator coefficients give a uniform column-constant cap when the member
parameter is small relative to the line constant. The two slope coefficients are kept together in
`κ₁`, as required by the receiving-column estimate. -/
theorem uvReceivingColumnConst_le_four_of_compensatorNorm
    (P : PhysicalDispersionSetup) (hs0 : P.s0.val ≤ 1) {c₁ b : ℝ}
    (hc₁ : 0 < c₁) (hb : 0 ≤ b)
    (hy : ‖P.y‖ ≤ b * P.s0.val)
    (hbCap : b ≤ 1 / (256 * (Fintype.card JetMultiIndex : ℝ) * c₁)) :
    let κ₀ := 6 * b * P.s0.val
    let κ₁ := 12 * b * P.s0.val
    2 * ((Fintype.card JetMultiIndex : ℝ) * (c₁ / P.s0.val)) *
        (κ₀ + P.s0.val * κ₁) < 1 ∧
      uvReceivingColumnConst c₁ P.s0.val κ₀ κ₁ ≤ 4 := by
  intro κ₀ κ₁
  let s := P.s0.val
  let N := (Fintype.card JetMultiIndex : ℝ)
  have hs : 0 < s := P.s0.property
  have hN : 0 < N := by
    dsimp [N]
    exact_mod_cast (Fintype.card_pos_iff.mpr ⟨JetMultiIndex.zero⟩)
  have hprod : b * (N * c₁) ≤ 1 / 256 := by
    apply (le_div_iff₀ (by positivity : 0 < 256 * N * c₁)).mp at hbCap
    nlinarith [hbCap]
  have hmass := uvPrincipalCompensatorCoefficient_mass_le P hs0
  have hsingle (w : Fin 2) (a : Option (Fin 2)) :
      ‖lastMode_compensatingJetCoefficient P w a‖ ≤
        ∑ k : Fin 2 × Option (Fin 2),
          ‖lastMode_compensatingJetCoefficient P k.1 k.2‖ := by
    exact Finset.single_le_sum
      (s := Finset.univ)
      (f := fun k : Fin 2 × Option (Fin 2) =>
        ‖lastMode_compensatingJetCoefficient P k.1 k.2‖)
      (fun k hk => norm_nonneg _) (Finset.mem_univ (w, a))
  have hcoeff (w : Fin 2) (a : Option (Fin 2)) :
      ‖lastMode_compensatingJetCoefficient P w a‖ ≤ 6 * (b * s) := by
    calc
      _ ≤ ∑ k : Fin 2 × Option (Fin 2),
            ‖lastMode_compensatingJetCoefficient P k.1 k.2‖ := hsingle w a
      _ ≤ 6 * ‖P.y‖ := hmass
      _ ≤ 6 * (b * s) := mul_le_mul_of_nonneg_left hy (by norm_num)
  have hκ₀ : κ₀ = 6 * (b * s) := by dsimp [κ₀, s]; ring
  have hκ₁ : κ₁ = 12 * (b * s) := by dsimp [κ₁, s]; ring
  have hκ0nonneg : 0 ≤ κ₀ := by rw [hκ₀]; positivity
  have hκ1nonneg : 0 ≤ κ₁ := by rw [hκ₁]; positivity
  have hdenPart : 2 * (N * (c₁ / s)) * (κ₀ + s * κ₁) ≤ 9 / 64 := by
    rw [hκ₀, hκ₁]
    have hinner : 6 * (b * s) + s * (12 * (b * s)) ≤ 18 * (b * s) := by
      have hsSq : s ^ 2 ≤ s := by nlinarith [hs0]
      nlinarith [mul_nonneg hb hs.le]
    calc
      _ ≤ 2 * (N * (c₁ / s)) * (18 * (b * s)) :=
        mul_le_mul_of_nonneg_left hinner (by positivity)
      _ = 36 * (b * (N * c₁)) := by field_simp [hs.ne']; ring
      _ ≤ 9 / 64 := by nlinarith [hprod]
  have hnumPart : 2 * (N * (c₁ / s)) * (κ₀ + κ₁) ≤ 9 / 64 := by
    rw [hκ₀, hκ₁]
    calc
      _ = 2 * (N * (c₁ / s)) * (18 * (b * s)) := by ring
      _ = 36 * (b * (N * c₁)) := by field_simp [hs.ne']; ring
      _ ≤ 9 / 64 := by nlinarith [hprod]
  have hq : 2 * (N * (c₁ / s)) * (κ₀ + s * κ₁) < 1 := by
    linarith [hdenPart]
  have hqpos : 0 < 1 - 2 * (N * (c₁ / s)) * (κ₀ + s * κ₁) := by
    linarith
  have hnum : 1 + 2 * (N * (c₁ / s)) * (κ₀ + κ₁) ≤ 73 / 64 := by
    linarith [hnumPart]
  have hden : 55 / 64 ≤ 1 - 2 * (N * (c₁ / s)) * (κ₀ + s * κ₁) := by
    linarith [hdenPart]
  have hratio :
      (1 + 2 * (N * (c₁ / s)) * (κ₀ + κ₁)) /
        (1 - 2 * (N * (c₁ / s)) * (κ₀ + s * κ₁)) ≤ (73 : ℝ) / 55 := by
    apply (div_le_iff₀ hqpos).2
    nlinarith [hnum, hden]
  have hconst : uvReceivingColumnConst c₁ s κ₀ κ₁ ≤ 4 := by
    unfold uvReceivingColumnConst
    change 2 * ((1 + 2 * (N * (c₁ / s)) * (κ₀ + κ₁)) *
      (1 - 2 * (N * (c₁ / s)) * (κ₀ + s * κ₁))⁻¹) ≤ 4
    rw [← div_eq_mul_inv]
    calc
      2 * ((1 + 2 * (N * (c₁ / s)) * (κ₀ + κ₁)) /
          (1 - 2 * (N * (c₁ / s)) * (κ₀ + s * κ₁))) ≤ 2 * (73 / 55) :=
        mul_le_mul_of_nonneg_left hratio (by norm_num)
      _ ≤ 4 := by norm_num
  refine ⟨?_, hconst⟩
  change 2 * (N * (c₁ / s)) * (κ₀ + s * κ₁) < 1
  exact hq

end TiltedIsing.Impl.RG.Packet3.PhysicalT3Successor
