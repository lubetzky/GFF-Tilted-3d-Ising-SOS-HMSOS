-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentReceivingInduction
import all TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentDepthMass
import TiltedIsing.Impl.RG.O4ReferenceLaterShellSampledFirstBudget
import Mathlib.Tactic

/-! # Raw mass including the inherited all-slow addresses -/

public section

namespace TiltedIsing.Impl.Reference.GMT17Printed

open GMT17Native TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Packet3
open scoped ENNReal

/-- The chart's full contraction address family, including the carries,
has finite normalized pre-trim mass. This controls the normalization
before either receiving subtraction is evaluated. -/
theorem printedPrepared_rawReceivingMass_of_joinedMass
    (D : InfraredShellData) (l : ℕ) (U : KernelRoots chartCellFermi)
    (g : JetKernelOneStepPairingData chartCellFermi) {κ b c₁ cΓ x : ℝ}
    (S : JetKernelTreeShellControl g (κ * Real.sqrt (Real.sqrt 2)) (infraredScale D l) c₁ cΓ)
    (hκ : 0 ≤ κ) (hb : 0 < b) (ζ : ℂ) (hne : ζ ≠ 0) (hguard : ‖ζ - 1‖ ≤ 1 / 96)
    (hreserve : 1 / Real.sqrt (2 * ‖ζ‖) + 4 * (Real.sqrt cΓ / b) ≤ 1)
    (hx : 0 ≤ x) (hsmall : (c₁ / cΓ) * x ≤ 1)
    (hmass : (∑' i, wickJoinedNormAt (U.term i) κ b (infraredScale D l)) ≤ ENNReal.ofReal x) :
    let O := U.contract g
    let K (v : O.Ix) := (O.term v).normalize ζ
    (∑' v, (wickJoinedReweight (K v) κ (infraredScale D l)).pretrimNorm κ b
      (infraredScale D l)) < ⊤ ∧
      (∑' v, (K v).normAt κ b (infraredScale D (l + 1))) < ⊤ := by
  intro O K
  let s := infraredScale D l
  let t := infraredScale D (l + 1)
  have hs : 0 < s := S.scale_pos
  have ht : 0 < t := div_pos D.dStar.property (by positivity)
  let N (v : O.Ix) := (wickJoinedReweight (K v) κ s).pretrimNorm κ b s
  have hcarry (i : U.Ix) : N (.inl i) ≤ 4 * wickJoinedNormAt (U.term i) κ b s := by
    have hcomm : wickJoinedReweight ((U.term i).normalize ζ) κ s =
        (wickJoinedReweight (U.term i) κ s).normalize ζ := by
      apply JetKernel.ext_value
      funext n α x
      simp only [wickJoinedReweight, JetKernel.normalize]
      ac_rfl
    change (wickJoinedReweight ((U.term i).normalize ζ) κ s).pretrimNorm κ b s ≤ _
    rw [hcomm, ← wickJoinedReweight_normAt _ κ b s hs.le]
    exact o4SampledFullCarry_pretrimNorm_le _ ζ hguard κ b s hb.le hs
  have hcarryMass : (∑' i : U.Ix, N (.inl i)) < ⊤ := by
    refine (ENNReal.tsum_le_tsum hcarry).trans_lt ?_
    rw [ENNReal.tsum_mul_left]
    exact ENNReal.mul_lt_top (by simp) (hmass.trans_lt ENNReal.ofReal_lt_top)
  have hfast := joinedContract_pretrimMass U g S hκ hb ζ hne hguard hreserve hx hmass hsmall
  have hN : (∑' v, N v) < ⊤ := by
    change (∑' v : U.Ix ⊕ PrintedFastIx U.Ix, N v) < ⊤
    rw [ENNReal.summable.tsum_sum ENNReal.summable]
    exact ENNReal.add_lt_top.mpr ⟨hcarryMass, hfast.trans_lt ENNReal.ofReal_lt_top⟩
  refine ⟨hN, (ENNReal.tsum_le_tsum fun v => ?_).trans_lt hN⟩
  refine (wickNormAt_le_joinedNormAt _ _ _ _ hκ ht.le).trans ?_
  rw [show t = s / 2 from infraredScale_succ D l]
  exact wickJoinedNormAt_half_le_reweight_pretrim (K v) κ b s hκ hs

end TiltedIsing.Impl.Reference.GMT17Printed
