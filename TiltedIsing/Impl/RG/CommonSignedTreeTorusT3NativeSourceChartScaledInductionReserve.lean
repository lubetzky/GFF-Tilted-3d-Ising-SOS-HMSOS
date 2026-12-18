-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceChartScaledCost
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceMarkedChart

public section

namespace TiltedIsing.Impl.RG

/-- A uniform bulk cost and the scale-zero source mass bound give the
reserves needed by the stopped chart induction. The source cost spends
the area factor before the geometric growth enters the induction. -/
theorem sourcedChart_scaledInductionReserve_of_uniform_caps
    (D : InfraredShellData) (j : ℕ) {Γ : AddSubgroup (ℤ × ℤ)} (plane : SourcedJetChart Γ)
    {Λ bulkCost bulkCap M B K : ℝ} (hΛ : 0 ≤ Λ) (hM : 0 ≤ M)
    (hBulk : bulkCost ≤ bulkCap) (hPlane : ‖plane‖ ≤ (7 / 3 : ℝ) ^ j * M)
    (hReserve : bulkCap + (Λ * infraredScale D 0 ^ 2) * (M + B * K) ≤ 1) :
    let sourceCost := Λ * infraredScale D j ^ 2
    let R := Λ * infraredScale D 0 ^ 2
    0 ≤ sourceCost ∧ sourceCost * (7 / 3 : ℝ) ^ j ≤ R ∧
      bulkCost + sourceCost * ‖plane‖ + R * (B * K) ≤ 1 := by
  intro sourceCost R
  have hCost : 0 ≤ sourceCost := mul_nonneg hΛ (sq_nonneg _)
  have hDecay : (2 : ℝ) ^ (-(j : ℝ) / 2) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (Nat.cast_nonneg j)) (by norm_num))
  have hGrowth : sourceCost * (7 / 3 : ℝ) ^ j ≤ R := by
    have hs := (infraredScale_sq_mul_nativeSourceGrowth_le D j).trans
      (mul_le_of_le_one_right (sq_nonneg _) hDecay)
    exact calc
      _ = Λ * (infraredScale D j ^ 2 * (7 / 3 : ℝ) ^ j) := mul_assoc _ _ _
      _ ≤ R := mul_le_mul_of_nonneg_left hs hΛ
  have hSource : sourceCost * ‖plane‖ ≤ R * M := calc
    _ ≤ sourceCost * ((7 / 3 : ℝ) ^ j * M) := mul_le_mul_of_nonneg_left hPlane hCost
    _ = (sourceCost * (7 / 3 : ℝ) ^ j) * M := (mul_assoc _ _ _).symm
    _ ≤ _ := mul_le_mul_of_nonneg_right hGrowth hM
  exact ⟨hCost, hGrowth, (add_le_add (add_le_add hBulk hSource) le_rfl).trans
    (by simpa only [mul_add, ← add_assoc] using hReserve)⟩

end TiltedIsing.Impl.RG
