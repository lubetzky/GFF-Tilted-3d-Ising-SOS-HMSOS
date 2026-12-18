-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBRecurrenceFreshUnaryRatio
public import TiltedIsing.Impl.RG.RouteBRecurrenceFreshDivisor

import Mathlib.Tactic

/-! # Fresh unary contribution at the last chronological switch -/

public section

open Classical TiltedIsing.Impl.RG.Packet3
open scoped ENNReal

namespace TiltedIsing.Impl.RG.Weak51

/-- At the last chronological switch, pay for the fresh unary child by the
unmarked predecessor. The covariance rows and branching mass retain their
original cutoffs and ordered tests. -/
theorem packet9_freshChronologicalWickMass_le_unaryChild_add_remaining
    {D : KernelChart} {m : ℕ} (Y P : Item5PrescribedExpansion D) (j : ℕ)
    (hY : SourceLaw Y.toPrimitive.initial)
    (A : Fin (m + 1) → CoefficientRgEdge → ℂ) (F : Item5Cutoff) {κ b τ c₁ cΓ : ℝ}
    (hκ : 0 ≤ κ) (hb : 0 < b) :
    let L := P.toPrimitive.replaceBefore Y.toPrimitive j
    let R := P.toPrimitive.replaceBefore Y.toPrimitive (j + 1)
    let ζ := 1 + (L.history j).2
    let ξ := 1 + (R.history j).2
    let s := infraredScale D.shell j
    let t := infraredScale D.shell (j + 1)
    let K := packet9RemainderCutoffKernel D F τ (fun _ => True)
    let U := L.sourceWickAddresses R j true
    let W := Item5AddressFamily.allSegmentsWeight D τ (fun _ => True)
    let pull := D.item5PositiveAddressTransport.wick L R j true m
    let degree := ENNReal.ofReal (t ^ (2 - ((m + 1 : ℕ) : ℝ)))
    (95 / 96 : ℝ) ≤ ‖ζ‖ → (95 / 96 : ℝ) ≤ ‖ξ‖ → ‖ζ‖ ≤ 97 / 96 →
    (17 / 16 : ℝ) * (1 / Real.sqrt (2 * ‖ζ‖) + Real.sqrt cΓ / b) ≤ 4 / 5 →
    JetKernelTreeShellControl (L.paired j) κ s c₁ (‖ζ‖ * cΓ) →
    packet9RouteBChronologicalWickMass Y P A F κ b τ j (some (Fin.last j)) ≤
      ENNReal.ofReal (18 * ‖(R.history j).2 - (L.history j).2‖ *
        (jetKernelOneStepSelfConstant * cΓ / (b / (17 / 16)) ^ 2)) *
        packet9TestedPositiveCoverMass (K (L.addressRemainder j)) A κ b s +
      degree * (∑' (u : Pt) (a : Σ r : Item5RelativeSourceSlot m, (U (r.atAnchor 0)).Ix),
        if L.sourceWickMarkKind R j true (a.1.atAnchor 0) a.2 = .child then 0
        else item5RelativeOccurrenceRow U pull F W κ b s t u a * packet9RelativeSourceTest A u a.1) +
      packet9TestedPositiveCoverMass (K (L.sourceWickAddresses R j false)) A κ b t := by
  classical
  intro L R ζ ξ s t K U W pull degree hζ hξ hζ' hreserve hShell
  let I := Σ r : Item5RelativeSourceSlot m, (U (r.atAnchor 0)).Ix
  let row (v : ℝ) (u : Pt) (a : I) :=
    item5RelativeOccurrenceRow U pull F W κ b v t u a * packet9RelativeSourceTest A u a.1
  let child (a : I) := L.sourceWickMarkKind R j true (a.1.atAnchor 0) a.2 = .child
  have hs : 0 < s := hShell.scale_pos
  have ht : t = s / 2 := infraredScale_succ D.shell j
  have htr : 0 < t := ht.symm ▸ half_pos hs
  have hshift : (∑' (u : Pt) (a : I), row t u a) ≤ ∑' (u : Pt) (a : I), row s u a :=
    ENNReal.tsum_le_tsum fun u => ENNReal.tsum_le_tsum fun a =>
      mul_le_mul' (ht.symm ▸ packet9_relativeOccurrenceRow_halve_le U pull F W hκ hb.le hs u a) le_rfl
  have hsplit :
      (∑' (u : Pt) (a : I), row s u a) =
        (∑' (u : Pt) (a : I), if child a then row s u a else 0) +
          ∑' (u : Pt) (a : I), if child a then 0 else row s u a := by
    rw [← ENNReal.tsum_add]
    refine tsum_congr fun u => ?_
    rw [← ENNReal.tsum_add]
    exact tsum_congr fun a => by by_cases h : child a <;> simp [h]
  have hstart := packet9_testedMarkedWick_eq_unary_add_branch L R j F A κ b τ
  have hunary := packet9_testedPositiveCoverMass_le_relativeOccurrences (D := D) U pull A F κ b τ
    htr hb.le
  have hchild := packet9_testedFreshUnaryChildRows_le_incoming P.toPrimitive Y.toPrimitive j hY A F
    (τ := τ) hκ hb hζ hξ hζ' hreserve hShell
  have hrows : packet9TestedPositiveCoverMass (K U) A κ b t ≤
      degree * (∑' (u : Pt) (a : I), if child a then row s u a else 0) +
      degree * ∑' (u : Pt) (a : I), if child a then 0 else row s u a := by
    calc
      _ ≤ degree * ∑' (u : Pt) (a : I), row t u a := hunary
      _ ≤ degree * ∑' (u : Pt) (a : I), row s u a := mul_le_mul' le_rfl hshift
      _ = _ := by rw [hsplit, mul_add]
  have hWick : packet9RouteBChronologicalWickMass Y P A F κ b τ j (some (Fin.last j)) =
      packet9TestedPositiveCoverMass (K U) A κ b t +
        packet9TestedPositiveCoverMass (K (L.sourceWickAddresses R j false)) A κ b t := by
    simpa only [packet9RouteBChronologicalWickMass, Option.elim_some, Fin.val_last, L, R, K, U, t]
      using hstart
  rw [hWick]
  exact add_le_add (hrows.trans (add_le_add
    (by simpa only [ht, L, R, K, U, W, pull, degree, row, child] using hchild) le_rfl)) le_rfl

end TiltedIsing.Impl.RG.Weak51
end
