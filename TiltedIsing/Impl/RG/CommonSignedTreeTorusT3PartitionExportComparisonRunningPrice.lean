-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3PartitionExportComparisonRunningRows
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3PartitionExportComparisonPreparedDiagonalEarlyFactor
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3PartitionExportComparisonFixedOrdinaryPrice

public section

namespace TiltedIsing.Impl.RG.Packet3

open Weak51

/-- Choose a common ordinary ceiling and running-word allowance for the
running response, the diagonal comparison and the initialized ordinary
prefix. The diagonal's induction factor has already been fixed. -/
theorem s8Stopped_comparisonRunningPrices_of_diagonalFactor
    {F : Family} {W : CoefficientRgCompactLiquidWeightSet} (S : S8Selection F W)
    (C : JetFlowConstants) {Cp L factor : ℝ} (hCp : 0 < Cp)
    (hL : 0 ≤ L) (hFactor : 0 ≤ factor) :
    ∃ b B : ℝ, 0 < b ∧ 0 < B ∧ L * b ≤ 1 / 8 ∧ C.c₁ / C.cΓ * b ≤ 1 / 4 ∧
      (C.c₁ / C.cΓ) / 2 * (b + (Cp / C.c₁ * (S.s.val / 2)) * B) ≤ 1 / 160 ∧
      2 * (Cp / C.cΓ) * (S.s.val / 2 * B) ≤ 1 / 4 ∧
      C.c₁ / C.cΓ * b + (Cp / C.cΓ) * factor * (S.s.val / 2 * B) ≤ 1 / 2 := by
  let s := S.s.val / 2
  let A := C.c₁ / C.cΓ
  let u := Cp / C.c₁ * s
  let v := Cp / C.cΓ * s
  have hA : 0 < A := div_pos C.c₁_pos C.cΓ_pos
  have hs : 0 < s := half_pos S.s.property
  have hu : 0 ≤ u := mul_nonneg (div_pos hCp C.c₁_pos).le hs.le
  have hv : 0 ≤ v := mul_nonneg (div_pos hCp C.cΓ_pos).le hs.le
  let M := 1 + L + A + A * u + 2 * v + v * factor
  have hM : 0 < M := by dsimp only [M]; positivity
  let q := (1 / 160 : ℝ) / M
  have hq : 0 < q := div_pos (by norm_num) hM
  have hMq : M * q = 1 / 160 := by dsimp only [q]; rw [mul_comm M, div_mul_cancel₀ _ hM.ne']
  have cap (a : ℝ) (ha : a ≤ M) : a * q ≤ 1 / 160 :=
    (mul_le_mul_of_nonneg_right ha hq.le).trans_eq hMq
  have hLq := cap L (by dsimp only [M]; nlinarith only [hA.le, hu, hv, mul_nonneg hA.le hu, mul_nonneg hv hFactor])
  have hAq := cap A (by dsimp only [M]; nlinarith only [hL, hv, mul_nonneg hA.le hu, mul_nonneg hv hFactor])
  have hRun := cap (A + A * u) (by dsimp only [M]; nlinarith only [hL, hv, mul_nonneg hv hFactor])
  have hDiag := cap (2 * v) (by dsimp only [M]; nlinarith only [hL, hA.le, mul_nonneg hA.le hu, mul_nonneg hv hFactor])
  have hBoth := cap (A + v * factor) (by dsimp only [M]; nlinarith only [hL, hv, mul_nonneg hA.le hu])
  refine ⟨q, q, hq, hq, by linarith only [hLq], by linarith only [hAq], ?_, ?_, ?_⟩
  · change A / 2 * (q + u * q) ≤ _
    nlinarith only [hRun]
  · change 2 * (Cp / C.cΓ) * (s * q) ≤ _
    rw [show 2 * (Cp / C.cΓ) * (s * q) = (2 * v) * q by dsimp only [v]; ring]
    linarith only [hDiag]
  · change A * q + (Cp / C.cΓ) * factor * (s * q) ≤ _
    rw [show A * q + (Cp / C.cΓ) * factor * (s * q) = (A + v * factor) * q by
      dsimp only [v]; ring]
    linarith only [hBoth]

end TiltedIsing.Impl.RG.Packet3
