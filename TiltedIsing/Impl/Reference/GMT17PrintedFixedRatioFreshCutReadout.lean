-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PrintedFixedRatioFreshSuffixFibre
import all TiltedIsing.Impl.Reference.GMT17PrintedFixedRatioCarryCutReadout
import TiltedIsing.Impl.Reference.GMT17PrintedFixedRatioTerminalReadout
import TiltedIsing.Impl.RG.CommonSignedTreeBoundsKernelSineJoinedTrim
import TiltedIsing.Impl.RG.CommonSignedTreeBoundsKernelSineBranchTuple
import Mathlib.Tactic

/-! # Read the signed fresh-carry difference on the actual terminal contraction -/

public section

namespace TiltedIsing.Impl.Reference.GMT17Printed

open GMT17Native TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Packet3
open scoped ENNReal

/-- Convert the two actual terminal mark masses into a signed readout
difference. The ordinary joined masses justify the two fast series
and the signed finite fibres at every shell. -/
theorem printedFixedRatioFreshCut_fastReadout_sub_le_of_joined (D : InfraredShellData) :
    ∃ cap : ℝ, 0 < cap ∧
    ∀ (a : ℝ) (w z : ℕ → ℝ) (j n : ℕ) {κ b c₁ cΓ x m A Q : ℝ},
      0 < κ → κ ≤ cap → 1 ≤ b → 0 ≤ x → 0 ≤ m → 0 ≤ A → 0 ≤ Q → (c₁ / cΓ) * x ≤ 1 →
      let ζ (l : ℕ) : ℂ := 1 + (z l : ℂ)
      let R := printedFixedRatioFreshCutSides D a w z j
      let M := printedFixedRatioFreshCutDescendants D a w z j
      let g := printedFixedRatioReceivingPair D w z
      (∀ l, ‖ζ l - 1‖ ≤ 1 / 96) →
      (∀ u : ℂ, ‖u - 1‖ ≤ 1 / 96 →
        1 / Real.sqrt (2 * ‖u‖) + 4 * (Real.sqrt cΓ / b) ≤ 1) →
      (∀ d ≤ n, let l := j + 1 + d
        let s := infraredScale D l
        Nonempty (JetKernelTreeShellControl (g l) (κ * Real.sqrt (Real.sqrt 2)) s c₁ cΓ) ∧
        ((∑' i, wickJoinedNormAt ((R l).2.1 i) κ b s) +
          (∑' i, wickJoinedNormAt ((R l).2.2 i) κ b s)) ≤ ENNReal.ofReal x ∧
        (∑' i, wickJoinedNormAt ((M d).2 i) κ b s) ≤ ENNReal.ofReal m) →
      let l := j + 1 + n
      let t := infraredScale D l / 2
      let C := printedFixedRatioTerminalFast (g l) (R l).2.1
      let P := printedFixedRatioTerminalFast (g l) (R l).2.2
      let N := printedFixedRatioTerminalMarks (g l) (R l).2.1 (R l).2.2 (M n).2
      (∑' i, ENNReal.ofReal (((N i).localReadout t).magnitude : ℝ)) ≤ ENNReal.ofReal A →
      (∑' i, ENNReal.ofReal ‖((N i).localReadout t).quartic‖) ≤ ENNReal.ofReal Q →
      let u := (JetKernel.tsum P).localReadout t
      let v := (JetKernel.tsum C).localReadout t
      (∀ ω i, ‖u.slope ω i - v.slope ω i‖ ≤ A) ∧ ‖u.quartic - v.quartic‖ ≤ Q := by
  obtain ⟨cap, hcap, H⟩ := printedFixedRatioFreshCut_terminalFibre_of_finiteAt D
  refine ⟨cap, hcap, ?_⟩
  intro a w z j n κ b c₁ cΓ x m A Q hκ hk hb hx hm hA hQ hsmall ζ R M g hζ hres hData
    l t C P N hScalar hQuartic u v
  have hb₀ : 0 < b := zero_lt_one.trans_le hb
  have hRate : κ ≤ κ * Real.sqrt (Real.sqrt 2) :=
    le_mul_of_one_le_right hκ.le (by norm_num)
  have hRes (u : ℂ) (hu : ‖u - 1‖ ≤ 1 / 96) :
      (2 * ‖u‖) ^ (-(1 / 2 : ℝ)) + 4 * (Real.sqrt cΓ / b) ≤ 1 := by
    rw [Real.rpow_neg (by positivity), ← one_div, ← Real.sqrt_eq_rpow]
    exact hres u hu
  obtain ⟨F⟩ := H a w z j n hκ hk hb₀ hζ hRes (fun d hd => by
    let l := j + 1 + d
    let s := infraredScale D l
    obtain ⟨⟨S⟩, hSide, hM⟩ := hData d hd
    have hs : 0 < s := div_pos D.dStar.property (by positivity)
    have hC : (∑' i, wickJoinedNormAt ((R l).2.1 i) κ b s) < ⊤ :=
      le_self_add.trans_lt (hSide.trans_lt ENNReal.ofReal_lt_top)
    have hP : (∑' i, wickJoinedNormAt ((R l).2.2 i) κ b s) < ⊤ :=
      le_add_self.trans_lt (hSide.trans_lt ENNReal.ofReal_lt_top)
    refine ⟨⟨S.lowerRate hκ.le hRate⟩, fun i => ⟨?_, ?_⟩, fun i => ?_⟩
    · exact (wickNormAt_le_joinedNormAt _ _ _ _ hκ.le hs.le).trans_lt ((ENNReal.le_tsum i).trans_lt hC)
    · exact (wickNormAt_le_joinedNormAt _ _ _ _ hκ.le hs.le).trans_lt ((ENNReal.le_tsum i).trans_lt hP)
    · exact (wickNormAt_le_joinedNormAt _ _ _ _ hκ.le hs.le).trans_lt
        ((ENNReal.le_tsum i).trans_lt (hM.trans_lt ENNReal.ofReal_lt_top)))
  obtain ⟨⟨S⟩, hSide, hM⟩ := hData n le_rfl
  have hOne : ‖(1 : ℂ) - 1‖ ≤ (1 / 96 : ℝ) := by norm_num
  obtain ⟨hC, hP, hN⟩ :=
    printedFixedRatioTerminal_norm_finiteness_of_joined D l S hκ.le hb₀ (hres 1 hOne)
      (R l).2.1 (R l).2.2 (M n).2 hx hm hsmall hSide hM
  let Y : JetKernelTreeNormParameters :=
    ⟨κ, b, t, hb₀, half_pos (div_pos D.dStar.property (by positivity))⟩
  have ht : infraredScale D (l + 1) = t := infraredScale_succ D l
  change (∑' i, (C i).normAt κ b (infraredScale D (l + 1))) < ⊤ at hC
  change (∑' i, (P i).normAt κ b (infraredScale D (l + 1))) < ⊤ at hP
  change ∀ i, (N i).FiniteAt κ b (infraredScale D (l + 1)) at hN
  rw [ht] at hC hP hN
  constructor
  · intro ω i
    let S : JetFlowLocalVector →L[ℂ] (Fin 2 → Fin 2 → ℂ) :=
      (ContinuousLinearMap.fst ℂ _ _).comp (ContinuousLinearMap.snd ℂ _ _)
    let φ : JetFlowLocalVector →L[ℂ] ℂ :=
      (ContinuousLinearMap.proj (R := ℂ) i).comp ((ContinuousLinearMap.proj (R := ℂ) ω).comp S)
    have hMark : (∑' j, ‖φ (jetFlowLocalEncode ((N j).localReadout t))‖ₑ) ≤ ENNReal.ofReal A :=
      (ENNReal.tsum_le_tsum (fun j => by
        rw [← ofReal_norm]
        exact ENNReal.ofReal_le_ofReal (carrySlope_le_magnitude ((N j).localReadout t) ω i))).trans hScalar
    exact (F.readout_sub_le_of_norms Y hκ hb hC hP hN φ A hA hMark).2
  · let φ : JetFlowLocalVector →L[ℂ] ℂ :=
      (ContinuousLinearMap.snd ℂ _ _).comp (ContinuousLinearMap.snd ℂ _ _)
    have hMark : (∑' j, ‖φ (jetFlowLocalEncode ((N j).localReadout t))‖ₑ) ≤ ENNReal.ofReal Q := by
      change (∑' i, ‖((N i).localReadout t).quartic‖ₑ) ≤ _
      simpa only [← ofReal_norm] using hQuartic
    exact (F.readout_sub_le_of_norms Y hκ hb hC hP hN φ Q hQ hMark).2

end TiltedIsing.Impl.Reference.GMT17Printed
