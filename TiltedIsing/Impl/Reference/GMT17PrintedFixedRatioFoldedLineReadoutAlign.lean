-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PrintedFixedRatioFoldedLineFiniteness
public import TiltedIsing.Impl.Reference.GMT17PrintedFixedRatioFoldedLineSuffixMass
public import TiltedIsing.Impl.Reference.GMT17PrintedFixedRatioCarryCutFullReadout
import all TiltedIsing.Impl.Reference.GMT17PrintedFixedRatioCarryCutFastTransport
import all TiltedIsing.Impl.Reference.GMT17PrintedFixedRatioCarryCutSlow
import Mathlib.Tactic

/-! # Ordinary raw outputs of the folded line cuts -/

public section

namespace TiltedIsing.Impl.Reference.GMT17Printed

open GMT17Native TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Packet3
open scoped ENNReal

/-- The slow portion of each folded line cut has the same readout,
given by the shared fresh insertion. Every inherited all-slow root is
irrelevant on the outgoing scale. -/
theorem printedFixedRatioFoldedLineCut_rawReadout_split (D : InfraredShellData) :
    ∃ ε : ℝ, 0 < ε ∧
      ∀ (η : ℝ), 0 ≤ η → η ≤ ε →
      ∀ (a : ℝ) (w z : ℕ → ℝ), |a| ≤ η →
        (∀ k, |w k| ≤ η) → (∀ k, |z k| ≤ 1 / 96) →
      ∀ fresh cut d : ℕ,
        let S := printedFixedRatioFoldedLineCut D a w z fresh cut
        let ζ (k : ℕ) : ℂ := 1 + (z k : ℂ)
        let t := infraredScale D (d + 2)
        jetFlowLocalEncode (S.rawReadout D ζ d) =
          jetFlowLocalEncode ((S.fresh (d + 1)).localReadout t) +
            jetFlowLocalEncode (S.fastReadout D ζ d) := by
  obtain ⟨cap, _, _, hc, _, _, H⟩ := printedFixedRatioFoldedLineCut_finiteData D
  obtain ⟨b, hb, H⟩ := H cap hc le_rfl
  obtain ⟨A, ε, _, hε, _, H⟩ := H b le_rfl
  refine ⟨ε, hε, ?_⟩
  intro η hη hηε a w z ha hw hz fresh cut d S ζ t
  obtain ⟨hI, _, hMass, hRaw⟩ := (H η hη hηε a w z ha hw hz).2 fresh cut d
  let U := S.input ζ d
  let g := S.pair (d + 1)
  let s := infraredScale D (d + 1)
  have hs : 0 < s := div_pos D.dStar.property (by positivity)
  have ht : 0 < t := div_pos D.dStar.property (by positivity)
  have hFast : (∑' i, (printedFixedRatioTerminalFast g U.term i).normAt cap b t) < ⊤ := by
    have hOne : ‖(1 : ℂ) - 1‖ ≤ 1 / 96 := by norm_num
    have he : printedFixedRatioTerminalFast g U.term = printedFixedRatioLineRaw U g 1 := by
      funext i
      cases i <;> rfl
    rw [he]
    exact hRaw 1 hOne
  have hSlow : (∑' i, (U.term i).normAt cap b t) < ⊤ := by
    rw [show t = s / 2 from infraredScale_succ D (d + 1)]
    refine (ENNReal.tsum_le_tsum (fun i => ((U.term i).normAt_half_le_pretrimNorm cap b s hc.le hs.le).trans
      (((U.term i).pretrimNorm_le_twice_normAt cap b s (zero_lt_one.trans_le hb) hs).trans
        (mul_le_mul_right (wickNormAt_le_joinedNormAt _ _ _ _ hc.le hs.le) 2)))).trans_lt ?_
    rw [ENNReal.tsum_mul_left]
    exact ENNReal.mul_lt_top ENNReal.ofNat_lt_top (hMass.trans_lt ENNReal.ofReal_lt_top)
  change jetFlowLocalEncode ((JetKernel.tsum (U.contract g).term).localReadout t) = _
  have hSlowRead : jetFlowLocalEncode ((JetKernel.tsum U.term).localReadout t) =
      jetFlowLocalEncode ((S.fresh (d + 1)).localReadout t) :=
    carryCut_slow_local (S.inherit ζ d) (S.fresh (d + 1)) hc hb ht hI hSlow
  rw [carryCut_split_local U g hc hb ht hSlow hFast, hSlowRead]
  rfl

/-- At any observation after the line birth, the aligned fast families
give the two cut readouts with their original address enumerations. -/
theorem printedFixedRatioFoldedLineCut_sides_fastReadout
    (D : InfraredShellData) (a : ℝ) (w z : ℕ → ℝ) (fresh j d : ℕ) (hj : j < d) :
    let l := d + 1
    let t := infraredScale D l / 2
    let R := printedFixedRatioFoldedLineCut_sides D a w z fresh j l
    let ζ (k : ℕ) : ℂ := 1 + (z k : ℂ)
    let g := printedFixedRatioReceivingPair D w z l
    let S (cut : ℕ) := printedFixedRatioFoldedLineCut D a w z fresh cut
    (JetKernel.tsum (printedFixedRatioTerminalFast g R.2.1)).localReadout t =
      (S (j + 1)).fastReadout D ζ d ∧
    (JetKernel.tsum (printedFixedRatioTerminalFast g R.2.2)).localReadout t =
      (S (j + 2)).fastReadout D ζ d := by
  intro l t R ζ g S
  let X := (S (j + 1)).input ζ d
  let Y := (S (j + 2)).input ζ d
  let e : X.Ix = Y.Ix := congrArg (fun I : Type => Unit ⊕ I)
    ((S (j + 1)).inherit_index_eq (S (j + 2)) rfl ζ d)
  have hLeft : R.2.1 = X.term := by
    simp only [R, l, X, S, ζ, printedFixedRatioFoldedLineCut_sides, PrintedFixedRatioSchedule.sides,
      Nat.succ_sub_one]
  have hRight : R.2.2 = Y.term ∘ Equiv.cast e := by
    simp only [R, l, Y, S, ζ, printedFixedRatioFoldedLineCut_sides, PrintedFixedRatioSchedule.sides,
      Nat.succ_sub_one]
  have hS : (S (j + 1)).pair l = g :=
    printedFixedRatioFoldedLineCut_pair_eq_of_le D a w z fresh _ _ (by dsimp only [l]; omega)
  have hT : (S (j + 2)).pair l = g :=
    printedFixedRatioFoldedLineCut_pair_eq_of_le D a w z fresh _ _ (by dsimp only [l]; omega)
  have ht : t = infraredScale D (d + 2) := (infraredScale_succ D l).symm
  constructor
  · rw [hLeft, ht]
    change _ = (JetKernel.tsum (printedFixedRatioTerminalFast ((S (j + 1)).pair l) X.term)).localReadout _
    rw [hS]
    rfl
  · rw [hRight]
    change (JetKernel.tsum (printedFixedRatioTerminalFast g (Y.term ∘ Equiv.cast e))).localReadout t = _
    rw [terminalFast_tsum_equiv X Y e g, ht]
    change _ = (JetKernel.tsum (printedFixedRatioTerminalFast ((S (j + 2)).pair l) Y.term)).localReadout _
    rw [hT]

end TiltedIsing.Impl.Reference.GMT17Printed
