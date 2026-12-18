-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentReceivingTopChargeFibre
import TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentReceivingPacketLimit
import TiltedIsing.Impl.RG.CommonSignedTreeBoundsKernelSineJoinedTrim
import Mathlib.Tactic

/-! # The initial prepared child on the full receiving plateau -/

public section

namespace TiltedIsing.Impl.Reference.GMT17Printed

open GMT17Native TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Packet3
open scoped ENNReal

/-- The actual shell-zero tree fibre, prepared for reception at shell
one, has the same low forms as the sampled printed child on the
entire closed sampling plateau. -/
theorem printedPreparedTopChild_chartFibre_lowEquivalent_sampled (D : InfraredShellData) :
    ∃ r : ℝ, 0 < r ∧ ∀ (a z : ℝ), |a| < r → |z| ≤ 1 / 96 → ∀ (τ : ShellTree 0),
      let S := printedPreparedShellOneSeed D a z
      let w := bareCoordinate a
      let s : ShellHistory 0 := fun _ => (w, 0)
      let C := JetKernel.tsum (fun i : {i : S.Ix // printedPreparedShellOneTree D a z i = τ} =>
        S.term i.val)
      C.LowEquivalent (chartCellSamplingRadius D 1)
        (printedPreparedSampledChildKernel D a 0 s w z (.inr τ)) := by
  obtain ⟨rF, hrF, hF⟩ := printedPreparedTopChild_chartFibre_lowForm_eq_sampled_cellPackets D
  obtain ⟨κ, b, hκ, hb, hM⟩ := printedPreparedShellOneSeed_joinedMass D
  obtain ⟨A, rM, _, hrM, hm⟩ := hM κ b hκ le_rfl le_rfl
  refine ⟨min rF rM, lt_min hrF hrM, ?_⟩
  intro a z ha hz τ S w s C
  let L := printedPreparedSampledChildKernel D a 0 s w z (.inr τ)
  let l := infraredScale D 1
  have hl : 0 < l := div_pos D.dStar.property (by positivity)
  have hb' : 0 < b := zero_lt_one.trans_le hb
  have hmass : (∑' i, (S.term i).normAt κ b l) < ⊤ :=
    ((ENNReal.tsum_le_tsum fun i => wickNormAt_le_joinedNormAt _ _ _ _ hκ.le hl.le).trans
      (hm a z (ha.trans_le (min_le_right _ _)) hz).2.2).trans_lt ENNReal.ofReal_lt_top
  have hC : C.FiniteAt κ b l :=
    (JetKernel.tsum_normAt_le _ _ _ _).trans_lt
      ((ENNReal.tsum_comp_le_tsum_of_injective Subtype.val_injective _).trans_lt hmass)
  have hL : L.FiniteAt 0 b l :=
    printedPreparedSampledChildKernel_finiteAt_zero D a 0 s (by simp [s])
      (by simp [s, dressingDefined]) w z (.inr τ) b l
  intro n φ hφ
  by_cases hn : Even n
  · obtain ⟨d, hd⟩ := hn
    have hd' : n = 2 * d := by omega
    clear hd
    subst n
    have h := printedPrepared_lowForm_eq_of_interior_anchor
      (chartCellSamplingRadius_pos D 1)
      ((chartCellSamplingRadius_lt D 1).trans (by linarith [Real.pi_pos]))
      (fun u => hC.pinned_summable hκ.le hb' hl (2 * d) u)
      (fun u => hL.pinned_summable le_rfl hb' hl (2 * d) u)
      (printedPrepared_symbol_eq_of_cellPackets D (j := 1) (by decide) (2 * d)
        (fun u => hC.pinned_summable hκ.le hb' hl (2 * d) u)
        (fun u => hL.pinned_summable le_rfl hb' hl (2 * d) u)
        (fun p => hF a z (ha.trans_le (min_le_left _ _)) hz τ d p)) φ hφ
    exact h
  · have hn' : ¬ Even (n + 2) := by
      rintro ⟨k, hk⟩
      exact hn ⟨k - 1, by omega⟩
    have hzero (K : JetKernel chartCellFermi) (u : Fin (n + 2) → JetLeg)
        (x : Fin (n + 2) → Position) : K.value (n + 2) u x = 0 :=
      K.support _ _ (fun h => hn' h.2.1) _
    simp only [JetKernel.lowForm, hzero, zero_mul, tsum_zero, Finset.sum_const_zero, mul_zero]

end TiltedIsing.Impl.Reference.GMT17Printed
