-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem4
import TiltedIsing.Impl.RG.JetKernelOneStepMultiplierSlices
import Mathlib.Tactic

/-! # Transfer the ordinary pencil estimates to a varied history -/

@[expose] public section

namespace TiltedIsing.Impl.RG.Packet3

open MeasureTheory

/-- Change the field units of the covariance at the base prefix. All geometric
and localization data of the chart are retained. -/
noncomputable def KernelChart.item4Rebase (D : KernelChart)
    (h : ℕ → JetFlowLocalVector × ℂ) : KernelChart :=
  { D with mult := fun j H w q =>
      (if j = 0 then 1 else (1 + KernelChart.z H) * (1 + (h j).2)⁻¹) *
        D.mult j (fun i => h i.val) w q }

private theorem item4Pair_ext {p : Fin 2 → ℝ × ℝ} {g q : JetKernelOneStepPairingData p}
    (hv : g.value = q.value) : g = q := by
  cases g
  cases q
  cases hv
  rfl

private theorem item4_shellPair_mul (p : Fin 2 → ℝ × ℝ) (a : ℂ)
    (m : Fin 2 → ℝ × ℝ → ℂ) :
    jetKernelOneStepShellPairingData p
      (jetShellMultiplierJets (fun w => jetShellInverseDensity 1 (fun q => a * m w q))) =
      rescalePairing
        (jetKernelOneStepShellPairingData p
          (jetShellMultiplierJets (fun w => jetShellInverseDensity 1 (m w)))) a := by
  have hj : ∀ l n w x,
      jetShellMultiplierJets (fun w => jetShellInverseDensity 1 (fun q => a * m w q)) l n w x =
        a * jetShellMultiplierJets (fun w => jetShellInverseDensity 1 (m w)) l n w x := by
    intro l n w x
    unfold jetShellMultiplierJets
    rw [← MeasureTheory.integral_const_mul]
    apply integral_congr_ae
    exact Filter.Eventually.of_forall fun q => by
      simp only [jetShellInverseDensity]
      ring
  apply item4Pair_ext
  funext l n
  change jetKernelOneStepShellPairing _ l n = a * jetKernelOneStepShellPairing _ l n
  unfold jetKernelOneStepShellPairing
  split_ifs
  · exact hj _ _ _ _
  · simp

private theorem item4Rebase_pair (D : KernelChart)
    (h : ℕ → JetFlowLocalVector × ℂ) (k : ℕ) (H : Hist k) :
    (D.item4Rebase h).pair H =
      rescalePairing (D.pair (j := k) (fun i => h i.val))
        (if k = 0 then 1 else (1 + KernelChart.z H) * (1 + (h k).2)⁻¹) :=
  item4_shellPair_mul D.p _ (D.mult k (fun i => h i.val))

/-- At each history on the independent pencil, the old-unit pairing is
exactly the original old-unit pairing, before adding the new marked direction. -/
theorem KernelChart.item4Rebase_oldUnitPair (D : KernelChart)
    (h u : ℕ → JetFlowLocalVector × ℂ) (k : ℕ) (hu : 1 + (u (k + 1)).2 ≠ 0) :
    (D.item4Rebase h).oldUnitPair (j := k + 1) (fun i => u i.val) =
      D.oldUnitPair (j := k + 1) (fun i => h i.val) := by
  unfold KernelChart.oldUnitPair
  rw [item4Rebase_pair]
  apply item4Pair_ext
  funext l m
  let H : Hist (k + 1) := fun i => h i.val
  let a : ℂ := 1 + (u (k + 1)).2
  let b : ℂ := 1 + (h (k + 1)).2
  change a⁻¹ * ((if k + 1 = 0 then 1 else a * b⁻¹) * (D.pair H).value l m) =
    b⁻¹ * (D.pair H).value l m
  rw [ite_eq_right (Nat.succ_ne_zero k), ← mul_assoc, ← mul_assoc, inv_mul_cancel₀ hu, one_mul]

/-- Evaluating the fixed-history pencil on the chart in the current units
gives the covariance of the joint item 4 pencil. -/
theorem KernelChart.item4Rebase_pencilPair (D : KernelChart)
    (h u : ℕ → JetFlowLocalVector × ℂ)
    (dg : ℕ → JetKernelOneStepPairingData D.p) (a : ℕ → ℂ) (k : ℕ)
    (hu : 1 + (u k).2 ≠ 0) :
    (D.item4Rebase h).primitivePencilPair u dg a k =
      D.item4Pair h u dg a k := by
  cases k with
  | zero =>
    change ((D.item4Rebase h).pair (j := 0) (fun i => u i.val)).perturb (dg 0) (a 0) =
      (D.pair (j := 0) (fun i => h i.val)).perturb (dg 0) (a 0)
    rw [item4Rebase_pair, ite_eq_left rfl]
    congr 1
    apply item4Pair_ext
    funext l m
    exact one_mul _
  | succ k =>
    rw [(D.item4Rebase h).primitivePencilPair_succ u dg a k hu]
    rw [D.item4Rebase_oldUnitPair h u k hu]
    rfl

end TiltedIsing.Impl.RG.Packet3
