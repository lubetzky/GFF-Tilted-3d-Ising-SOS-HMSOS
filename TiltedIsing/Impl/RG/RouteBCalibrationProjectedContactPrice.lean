-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBPhysicalContactTranslation
public import TiltedIsing.Impl.RG.RouteBLocalMassProjection
public import TiltedIsing.Impl.RG.RouteBReferenceShortLagDensity
import Mathlib.Tactic

/-! # Uniform local source price for the projected calibration run -/

public section

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun

open Dimers Lozenge Packet3 TiltedIsing.Impl.Transfer
open TiltedIsing.Impl.Reference TiltedIsing.Impl.Reference.Packet7R1

/-- At the matched coupling the diagonal density transfer controls the
projected physical contact table at every shell, including all translates
of each edge. The bound is independent of the prefix depth. -/
theorem packet9RouteBProjected_contactPrice_of_selectedDensity
    {F : Family} {β x y d : ℝ} {hb : β ∈ (F.D.slice β).betaRange}
    {hx : (x, y) ∈ F.K} {w : LiquidHoneycombWeights} {ν : StationaryErgodicLozengeLaw}
    {T : Packet8NativeTrajectoryAt hb hx w d} {A : Packet8NativeSelectedMemberAt ν T}
    {ρ σ C : ℝ} {J : Packet8StoppedReferenceAt T.native ρ σ} (hρ : 0 < ρ)
    (S : Packet8NativeSelectedDensityAt A
      (packet7C3ReferenceDensityHistory T.native J.inverse ρ hρ J.field_pos) C)
    (hg : |J.inverse T.quarticLimit| < ρ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ j e v u,
      ‖(packet8NativeRunYPhysical T).withoutLocalMass.source j e v u‖ ≤ B := by
  obtain ⟨M, hM, hRef⟩ := routeBSelected_sourceDensityBound_of_referenceDensityAt hρ S hg
  let B := |C * d| + M
  have hB : 0 ≤ B := add_nonneg (abs_nonneg _) hM
  refine ⟨B, hB, ?_⟩
  intro j e v u
  by_cases h : v = u
  · subst u
    rw [Item5PrescribedExpansion.withoutLocalMass_source_diag]
    rcases j with _ | j
    · exact norm_zero.trans_le hB
    · rcases e with ⟨z, r⟩
      rw [packet8NativeRunYPhysical_source_diag_succ_eq_density]
      let g := J.inverse T.quarticLimit
      let R := packet7C3ReferenceDensityHistory T.native J.inverse ρ hρ J.field_pos
      let q := S.c r v * R.density g (j+1) v
      have hq : ‖q‖ ≤ M := by
        change ‖S.c r v * R.density g (j+1) v‖ ≤ M
        rw [packet7C3ReferenceDensityHistory_density T.native J.inverse hρ J.field_pos hg
          (J.field_real g hg)]
        exact hRef (j+1) r v
      have hPow : (2 : ℝ) ^ (-((j+1 : ℕ) : ℝ) / 32) ≤ 1 :=
        Real.rpow_le_one_of_one_le_of_nonpos (by norm_num)
          (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (Nat.cast_nonneg _)) (by norm_num))
      have hTransfer : ‖T.density (j+1) r v - q‖ ≤ |C*d| :=
        (S.transfer (j+1) r v).trans
          ((mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity)).trans
            ((mul_le_mul_of_nonneg_left hPow (abs_nonneg _)).trans_eq (mul_one _)))
      calc
        ‖T.density (j+1) r v‖ = ‖(T.density (j+1) r v - q) + q‖ := by rw [sub_add_cancel]
        _ ≤ B := (norm_add_le _ _).trans (add_le_add hTransfer hq)
  · rw [Item5PrescribedExpansion.withoutLocalMass_source_of_ne _ _ _ h, norm_zero]
    exact hB

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun
end
