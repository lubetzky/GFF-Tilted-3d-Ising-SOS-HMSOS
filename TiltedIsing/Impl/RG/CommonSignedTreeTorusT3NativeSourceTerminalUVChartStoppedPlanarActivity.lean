-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceTerminalUVChartStoppedPlanarDisc
import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceChartScaledCost
import Mathlib.Tactic.Positivity

public section

namespace TiltedIsing.Impl.RG.Packet8NativeTrajectoryAt

open Lozenge Transfer Weak51
open scoped ENNReal

/-- On the pinned word disc, the squared shell scale absorbs the planar growth.
A single cold bulk cap and one source allowance therefore pay the reserved
contraction activity at every regular shell. -/
theorem runningSource_stoppedPlanarActivity_of_wideMass
    {F : Weak51.Family} {β x y : ℝ} {hb : β ∈ (F.D.slice β).betaRange}
    {hx : (x, y) ∈ F.K} {w : LiquidHoneycombWeights} {d : ℝ}
    (T : Packet8NativeTrajectoryAt hb hx w d)
    {E : Finset CoefficientRgEdge} (X : CoefficientRgFiniteSource E)
    {κWide ρ Λ L U M : ℝ} (hΛ : 0 ≤ Λ) (hL : 0 ≤ L) (hM : 0 ≤ M)
    (hSmall : Λ * U + L * infraredScale T.native.shell 0 ^ 2 * M ≤ 1)
    (j : ℕ) :
    let s := infraredScale T.native.shell
    let V := sourceRGSourceFreeInput T.native T.shells T.prescription T.compensated j
    let sites := fun i : Fin (Fintype.card E) =>
      selectedPatchFourierCoord ((Fintype.equivFin E).symm i).val.1
    let field n := sourceRGSourceFieldDifference T.native T.shells T.prescription
      T.compensated T.sourceField j X (n+2)
    let W := planarSourcedJetRowNorm sites field 2 κWide ρ (s j)
    (V.normAt κWide ρ (s j)).toReal ≤ U →
    W ≤ ENNReal.ofReal ((7 / 3 : ℝ) ^ j * M) →
    W < ⊤ ∧ Λ * (V.normAt κWide ρ (s j)).toReal + s j ^ 2 * L * W.toReal ≤ 1 := by
  intro s V sites field W hBulk hMass
  have hW := ENNReal.toReal_le_of_le_ofReal (by positivity) hMass
  have hdecay : (2 : ℝ) ^ (-(j : ℝ) / 2) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos (by norm_num)
      (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (Nat.cast_nonneg _)) (by norm_num))
  have hs : s j ^ 2 * (7 / 3 : ℝ) ^ j ≤ s 0 ^ 2 :=
    (infraredScale_sq_mul_nativeSourceGrowth_le T.native.shell j).trans
      (mul_le_of_le_one_right (sq_nonneg _) hdecay)
  refine ⟨hMass.trans_lt ENNReal.ofReal_lt_top, ?_⟩
  calc
    Λ * (V.normAt κWide ρ (s j)).toReal + s j ^ 2 * L * W.toReal
        ≤ Λ * U + s j ^ 2 * L * ((7 / 3 : ℝ) ^ j * M) :=
      add_le_add (mul_le_mul_of_nonneg_left hBulk hΛ)
        (mul_le_mul_of_nonneg_left hW (mul_nonneg (sq_nonneg _) hL))
    _ = Λ * U + L * (s j ^ 2 * (7 / 3 : ℝ) ^ j) * M := by ring
    _ ≤ Λ * U + L * s 0 ^ 2 * M :=
      add_le_add le_rfl (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hs hL) hM)
    _ ≤ 1 := hSmall

end TiltedIsing.Impl.RG.Packet8NativeTrajectoryAt
