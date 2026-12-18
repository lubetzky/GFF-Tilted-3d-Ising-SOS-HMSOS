-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PrintedFixedRatioFreshCutReadout
public import TiltedIsing.Impl.Reference.GMT17PrintedFixedRatioFreshCutSlow
public import TiltedIsing.Impl.Reference.GMT17PrintedFixedRatioBudget
import all TiltedIsing.Impl.Reference.GMT17PrintedFixedRatioCarryCutFastTransport
import Mathlib.Tactic

/-! # Uniform fresh-carry comparison of the raw fixed-ratio outputs -/

public section

namespace TiltedIsing.Impl.Reference.GMT17Printed

open GMT17Native GMT17NativeShell TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Packet3
open scoped ENNReal

private theorem freshCut_sides_fastReadout (D : InfraredShellData)
    (a : ℝ) (w z : ℕ → ℝ) (j d : ℕ) :
    let l := d + 1
    let t := infraredScale D l / 2
    let g := printedFixedRatioReceivingPair D w z l
    let R := printedFixedRatioFreshCutSides D a w z j l
    let ζ (l : ℕ) : ℂ := 1 + (z l : ℂ)
    let S (cut : ℕ) := printedFixedRatioFreshCut D a w z cut
    (JetKernel.tsum (printedFixedRatioTerminalFast g R.2.1)).localReadout t =
      (S (j + 2)).fastReadout D ζ d ∧
    (JetKernel.tsum (printedFixedRatioTerminalFast g R.2.2)).localReadout t =
      (S (j + 1)).fastReadout D ζ d := by
  intro l t g R ζ S
  have ht : t = infraredScale D (d + 2) := (infraredScale_succ D l).symm
  let X := (S (j + 2)).input ζ d
  let Y := (S (j + 1)).input ζ d
  let e : X.Ix = Y.Ix := congrArg (fun I : Type => Unit ⊕ I)
    ((S (j + 2)).inherit_index_eq (S (j + 1)) rfl ζ d)
  have hR : R.2.2 = Y.term ∘ Equiv.cast e := by
    simp only [R, l, Y, e, S, ζ, printedFixedRatioFreshCutSides, PrintedFixedRatioSchedule.sides, Nat.succ_sub_one]
  constructor
  · change (JetKernel.tsum (printedFixedRatioTerminalFast g X.term)).localReadout t =
      (JetKernel.tsum (printedFixedRatioTerminalFast g X.term)).localReadout (infraredScale D (d + 2))
    rw [ht]
  · rw [hR]
    change (JetKernel.tsum (printedFixedRatioTerminalFast g (Y.term ∘ Equiv.cast e))).localReadout t = _
    rw [terminalFast_tsum_equiv X Y e g, ht]
    rfl

/-- At each adjacent fresh cut the actual untrimmed raw outputs
differ by the fast signed marks. The inherited and fresh all-slow
readouts cancel. -/
theorem printedFixedRatioFreshCut_rawReadout_sub_le (D : InfraredShellData) :
    ∃ ε A Q : ℝ, 0 < ε ∧ 0 < A ∧ 0 < Q ∧
      ∀ (η : ℝ), 0 ≤ η → η ≤ ε → ∀ (a : ℝ) (w z : ℕ → ℝ), |a| ≤ η →
        (∀ k, |w k| ≤ η) → (∀ k, |z k| ≤ 1 / 96) → ∀ j n : ℕ,
        let d := j + n
        let k := j + 1
        let l := d + 1
        let ζ (l : ℕ) : ℂ := 1 + (z l : ℂ)
        let P := (printedFixedRatioFreshCut D a w z (j + 1)).rawReadout D ζ d
        let C := (printedFixedRatioFreshCut D a w z (j + 2)).rawReadout D ζ d
        (∀ ω i, ‖P.slope ω i - C.slope ω i‖ ≤ A * η * (radius k * memory (3 / 4) l k)) ∧
          ‖P.quartic - C.quartic‖ ≤ Q * η ^ 2 * (radius k * memory (3 / 4) l k) := by
  obtain ⟨cap, hcap, HF⟩ := printedFixedRatioFreshCut_fastReadout_sub_le_of_joined D
  obtain ⟨ε₁, A, Q, hε₁, hA, hQ, HM⟩ := printedFixedRatioFreshCut_suffixReadouts D cap hcap
  obtain ⟨ε₂, hε₂, HS⟩ := printedFixedRatioFreshCut_fullReadout_eq_add_fast D
  refine ⟨min ε₁ ε₂, A, Q, lt_min hε₁ hε₂, hA, hQ, ?_⟩
  intro η hη hε a w z ha hw hz j n d k l ζ P C
  obtain ⟨hS, hQ', κ, b, c₁, cΓ, x, m, hκ, hk, hb, hx, hm, hSmall, hRes, hData⟩ :=
    HM η hη (hε.trans (min_le_left _ _)) a w z ha hw hz j n
  have hζ (l : ℕ) : ‖ζ l - 1‖ ≤ 1 / 96 := by
    simpa only [ζ, add_sub_cancel_left, Complex.norm_real, Real.norm_eq_abs] using hz l
  have hL : j + 1 + n = d + 1 := by dsimp only [d]; omega
  let budget (u : ℝ) (p : ℕ) : ℝ := u * η ^ p * (radius k * memory (3 / 4) l k)
  have hMem : 0 ≤ memory (3 / 4) l k := by unfold memory; positivity
  have hRad : 0 ≤ radius k := (innerDefect_radius_pos k).le
  have H := HF a w z j n hκ hk hb hx hm
    (show 0 ≤ budget A 1 by dsimp only [budget]; positivity)
    (show 0 ≤ budget Q 2 by dsimp only [budget]; positivity) hSmall hζ hRes hData
  let Raw (l : ℕ) :=
    let t := infraredScale D l / 2
    let R := printedFixedRatioFreshCutSides D a w z j l
    let g := printedFixedRatioReceivingPair D w z l
    let A' := (JetKernel.tsum (printedFixedRatioTerminalFast g R.2.2)).localReadout t
    let B' := (JetKernel.tsum (printedFixedRatioTerminalFast g R.2.1)).localReadout t
    (∀ ω i, ‖A'.slope ω i - B'.slope ω i‖ ≤ budget A 1) ∧
      ‖A'.quartic - B'.quartic‖ ≤ budget Q 2
  have hBound : Raw (j + 1 + n) := H (by simpa only [budget, pow_one, hL] using hS)
    (by simpa only [budget, hL] using hQ')
  have hBound' : Raw (d + 1) := hL ▸ hBound
  obtain ⟨hC, hP⟩ := freshCut_sides_fastReadout D a w z j d
  dsimp only [Raw] at hBound'
  dsimp only at hC hP
  rw [hC, hP] at hBound'
  let S (cut : ℕ) := printedFixedRatioFreshCut D a w z cut
  let B := (jetLocalQuartic chartCellFermi ((w (d + 1) : ℂ) / 2)).localReadout (infraredScale D (d + 2))
  have hSplit (cut : ℕ) :
      jetFlowLocalEncode ((S cut).rawReadout D ζ d) = jetFlowLocalEncode B +
        jetFlowLocalEncode ((S cut).fastReadout D ζ d) :=
    HS η hη (hε.trans (min_le_right _ _)) a w z ha hw hz cut d
  constructor
  · intro ω i
    have hSlope (cut : ℕ) : ((S cut).rawReadout D ζ d).slope ω i =
        B.slope ω i + ((S cut).fastReadout D ζ d).slope ω i :=
      congrArg (fun v : JetFlowLocalVector => v.2.1 ω i) (hSplit cut)
    change ‖((S (j + 1)).rawReadout D ζ d).slope ω i -
      ((S (j + 2)).rawReadout D ζ d).slope ω i‖ ≤ _
    rw [hSlope, hSlope, add_sub_add_left_eq_sub]
    simpa only [budget, pow_one] using hBound'.1 ω i
  · have hQuartic (cut : ℕ) : ((S cut).rawReadout D ζ d).quartic =
        B.quartic + ((S cut).fastReadout D ζ d).quartic :=
      congrArg (fun v : JetFlowLocalVector => v.2.2) (hSplit cut)
    change ‖((S (j + 1)).rawReadout D ζ d).quartic -
      ((S (j + 2)).rawReadout D ζ d).quartic‖ ≤ _
    rw [hQuartic, hQuartic, add_sub_add_left_eq_sub]
    exact hBound'.2

private theorem freshCut_telescope_le (d : ℕ) (f : ℕ → ℂ) (X : ℝ) (hX : 0 ≤ X)
    (h : ∀ b < d + 1, ‖f (b + 1) - f (b + 2)‖ ≤ X * (radius (b + 1) * memory (3 / 4) (d + 1) (b + 1))) :
    ‖f 1 - f (d + 2)‖ ≤ X *
      (1 - (1 / 2 : ℝ) / ((2 : ℝ) ^ (-(3 / 4 : ℝ))))⁻¹ * memory (3 / 4) (d + 1) 0 := by
  have he : (∑ b ∈ Finset.range (d + 1), (f (b + 1) - f (b + 2))) = f 1 - f (d + 2) := by
    simpa only [Nat.add_assoc, Nat.zero_add] using (Finset.sum_range_sub' (fun b => f (b + 1)) (d + 1))
  rw [← he]
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum (fun b hb => h b (Finset.mem_range.mp hb))).trans ?_)
  rw [← Finset.mul_sum, mul_assoc]
  apply mul_le_mul_of_nonneg_left _ hX
  let W (k : ℕ) := if k = 0 then 0 else memory (3 / 4) (d + 1) k * radius k
  have hW (k : ℕ) : 0 ≤ W k := by
    unfold W
    split_ifs
    · exact le_rfl
    · unfold memory radius
      positivity
  have he (k : ℕ) : radius (k + 1) * memory (3 / 4) (d + 1) (k + 1) = W (k + 1) := by
    simp [W, mul_comm]
  simp_rw [he]
  rw [← Finset.sum_image (fun _ _ _ _ h => Nat.add_right_cancel h : Set.InjOn (fun k : ℕ => k + 1) ↑(Finset.range (d + 1)))]
  refine (Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun k _ _ => hW k)).trans (preparedParentCarryMemory_le (d + 1))
  intro k hk
  obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hk
  exact Finset.mem_range.mpr (by have := Finset.mem_range.mp hb; omega)

/-- Uniform comparison between the all-printed schedule and the one
with centered fresh insertions through the observation shell. The
raw quartic keeps its two activity powers, and both errors retain
three-quarter memory. The same constants work after any auxiliary
resize. -/
theorem printedFixedRatioFreshCarry_rawReadout_comparison_uniform (E : InfraredShellData) :
    ∃ ε A Q : ℝ, 0 < ε ∧ 0 < A ∧ 0 < Q ∧
      ∀ (D : InfraredShellData) (η : ℝ), 0 ≤ η → η ≤ ε →
      ∀ (a : ℝ) (w z : ℕ → ℝ), |a| ≤ η →
        (∀ k, |w k| ≤ η) → (∀ k, |z k| ≤ 1 / 96) → ∀ d : ℕ,
        let ζ (k : ℕ) : ℂ := 1 + (z k : ℂ)
        let P := (printedFixedRatioFreshCut D a w z 1).rawReadout D ζ d
        let C := (printedFixedRatioFreshCut D a w z (d + 2)).rawReadout D ζ d
        (∀ ω i, ‖P.slope ω i - C.slope ω i‖ ≤ A * η * memory (3 / 4) (d + 1) 0) ∧
          ‖P.quartic - C.quartic‖ ≤ Q * η ^ 2 * memory (3 / 4) (d + 1) 0 := by
  obtain ⟨ε, A, Q, hε, hA, hQ, H⟩ := printedFixedRatioFreshCut_rawReadout_sub_le E
  let c := (1 - (1 / 2 : ℝ) / ((2 : ℝ) ^ (-(3 / 4 : ℝ))))⁻¹
  have hc : 0 < c := by
    have h : (1 / 2 : ℝ) < (2 : ℝ) ^ (-(3 / 4 : ℝ)) := by
      have hx : (1 / 2 : ℝ) = (2 : ℝ)^(-(1 : ℝ)) := by
        rw [Real.rpow_neg (by norm_num), Real.rpow_one]
        norm_num
      rw [hx]
      exact Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (by norm_num)
    exact inv_pos.mpr (sub_pos.mpr ((div_lt_one (by positivity)).mpr h))
  refine ⟨ε, A * c, Q * c, hε, mul_pos hA hc, mul_pos hQ hc, ?_⟩
  intro D η hη hηε a w z ha hw hz d ζ P C
  let R (cut : ℕ) := (printedFixedRatioFreshCut E a w z cut).rawReadout E ζ d
  have hAt (b : ℕ) (hb : b < d + 1) :
      (∀ ω i, ‖(R (b + 1)).slope ω i - (R (b + 2)).slope ω i‖ ≤
        (A * η) * (radius (b + 1) * memory (3 / 4) (d + 1) (b + 1))) ∧
      ‖(R (b + 1)).quartic - (R (b + 2)).quartic‖ ≤
        (Q * η ^ 2) * (radius (b + 1) * memory (3 / 4) (d + 1) (b + 1)) := by
    have hd : b + (d - b) = d := Nat.add_sub_of_le (by omega)
    have h := H η hη hηε a w z ha hw hz b (d - b)
    dsimp only at h
    rw [hd] at h
    exact h
  have hP : (P.slope, P.quartic) = ((R 1).slope, (R 1).quartic) :=
    printedFixedRatioFreshCut_rawReadout_eq D E a w z 1 d
  have hC : (C.slope, C.quartic) = ((R (d + 2)).slope, (R (d + 2)).quartic) :=
    printedFixedRatioFreshCut_rawReadout_eq D E a w z (d + 2) d
  constructor
  · intro ω i
    rw [show P.slope = (R 1).slope from congrArg Prod.fst hP,
      show C.slope = (R (d + 2)).slope from congrArg Prod.fst hC]
    exact (freshCut_telescope_le d (fun cut => (R cut).slope ω i) (A * η) (by positivity)
      (fun b hb => (hAt b hb).1 ω i)).trans_eq (by dsimp only [c]; ring)
  · rw [show P.quartic = (R 1).quartic from congrArg Prod.snd hP,
      show C.quartic = (R (d + 2)).quartic from congrArg Prod.snd hC]
    exact (freshCut_telescope_le d (fun cut => (R cut).quartic) (Q * η ^ 2) (by positivity)
      (fun b hb => (hAt b hb).2)).trans_eq (by dsimp only [c]; ring)

end TiltedIsing.Impl.Reference.GMT17Printed
