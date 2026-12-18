-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeBoundsKernelSineIncoming

import Mathlib.Tactic

/-! # Degree reserve for the local part of the sine incoming budget -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open scoped ENNReal BigOperators

/-- The two-leg and four-leg weights on the old-unit prescribed insertions.
The old-local slope and the kinetic subtraction are charged separately. -/
@[expose] noncomputable def KernelChart.oldUnitWeightedLocalCost
    (D : KernelChart) (b : ℝ) (c : JetFlowLocalVector) (z : ℂ) : ℝ :=
  b ^ 2 * (∑ w, ‖c.1 w‖) +
    b ^ 2 * (∑ wa : Fin 2 × Fin 2, (‖c.2.1 wa.1 wa.2 + z * D.unitJet wa.1 wa.2‖ +
      ‖z * D.unitJet wa.1 wa.2‖)) +
    b ^ 4 * ‖(1 + z) ^ 2 * c.2.2‖

private theorem oldUnitWeightedLocalCost_le (D : KernelChart) (b : ℝ) (hb : 1 ≤ b)
    (c : JetFlowLocalVector) (z : ℂ) :
    D.oldUnitWeightedLocalCost b c z ≤ b ^ 4 * D.oldUnitLocalCost c z := by
  have hdeg : b ^ 2 ≤ b ^ 4 := pow_le_pow_right₀ hb (by norm_num)
  unfold KernelChart.oldUnitWeightedLocalCost KernelChart.oldUnitLocalCost
  rw [mul_add, mul_add]
  have hmass : 0 ≤ ∑ w, ‖c.1 w‖ := Finset.sum_nonneg (fun _ _ => norm_nonneg _)
  have hslope : 0 ≤ ∑ wa : Fin 2 × Fin 2, (‖c.2.1 wa.1 wa.2 + z * D.unitJet wa.1 wa.2‖ +
      ‖z * D.unitJet wa.1 wa.2‖) :=
    Finset.sum_nonneg (fun _ _ => add_nonneg (norm_nonneg _) (norm_nonneg _))
  exact add_le_add (add_le_add
    (mul_le_mul_of_nonneg_right hdeg hmass) (mul_le_mul_of_nonneg_right hdeg hslope)) le_rfl

/-- The preceding shell's split bound and the prescribed local inputs
give the degree-weighted incoming budget at the actual next shell.
The initial-tagged bound stays on the propagated spatial remainder. -/
theorem KernelChart.oldUnitWeightedSplitBudget_of_item3At
    (D : KernelChart) (W : RenormalizedQuasiparticleInteraction) (hp : W.fermiPoint = D.p)
    (h : ℕ → JetFlowLocalVector × ℂ) (κ b ε δ C : ℝ) (j : ℕ)
    (hb : 1 ≤ b) (hC : 0 ≤ C) (hε : ε ≤ 1)
    (hν : ∀ w, ‖(h (j + 1)).1.1 w‖ ≤ ε)
    (hs : ∀ w a, ‖(h (j + 1)).1.2.1 w a‖ ≤ ε)
    (hq : ‖(h (j + 1)).1.2.2‖ ≤ ε) (hz : ‖(h (j + 1)).2‖ ≤ ε)
    (H : D.item3At W hp h κ b ε δ C j) :
    let V : JetKernel D.p := hp ▸ W.toJetKernel
    let h' : Hist (j + 1) := fun i => h i.val
    let s := infraredScale D.shell (j + 1)
    let R := (D.rootOut V h j).map (D.rem (j + 1))
    (∑' i, (R.term i).normAt κ b s) +
      ENNReal.ofReal (D.oldUnitWeightedLocalCost b (h (j + 1)).1 (KernelChart.z h')) ≤
      ENNReal.ofReal ((b ^ 4 * (C + 10 + 2 * ∑ wa : Fin 2 × Fin 2, ‖D.unitJet wa.1 wa.2‖)) * ε) ∧
    R.initialMass κ b s ≤ ENNReal.ofReal (C * δ * memory (3 / 4) (j + 1) 0) := by
  intro V h' s R
  obtain ⟨_, hu, hi⟩ := D.oldUnitSplitBudget_of_item3At W hp h κ b ε δ C j hC hε hν hs hq hz H
  let a := ∑' i, (R.term i).normAt κ b s
  let c := D.oldUnitLocalCost (h (j + 1)).1 (KernelChart.z h')
  let L := C + 10 + 2 * ∑ wa : Fin 2 × Fin 2, ‖D.unitJet wa.1 wa.2‖
  have hu' : a + ENNReal.ofReal c ≤ ENNReal.ofReal (L * ε) := hu
  have hpow : 1 ≤ b ^ 4 := one_le_pow₀ hb
  have hb₀ : 0 ≤ b ^ 4 := zero_le_one.trans hpow
  refine ⟨?_, hi⟩
  change a + _ ≤ ENNReal.ofReal ((b ^ 4 * L) * ε)
  calc
    _ ≤ ENNReal.ofReal (b ^ 4) * a + ENNReal.ofReal (b ^ 4) * ENNReal.ofReal c := by
      refine add_le_add ?_ ?_
      · simpa only [ENNReal.ofReal_one, one_mul] using
          mul_le_mul_left (ENNReal.ofReal_le_ofReal hpow) a
      · rw [← ENNReal.ofReal_mul hb₀]
        exact ENNReal.ofReal_le_ofReal (oldUnitWeightedLocalCost_le D b hb _ _)
    _ = ENNReal.ofReal (b ^ 4) * (a + ENNReal.ofReal c) := by rw [mul_add]
    _ ≤ _ := by
      rw [mul_assoc, ENNReal.ofReal_mul hb₀]
      exact mul_le_mul_right hu' _

end TiltedIsing.Impl.RG.Packet3
