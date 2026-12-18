-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeBoundsKernelPreparation

import Mathlib.Tactic

/-! # Dimensionless local and spatial remainder budgets for the sine input -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open scoped ENNReal BigOperators

/-- The dimensionless cost of the three prescribed old-unit insertions.
The kinetic insertion and its subtraction are counted at their
separate addresses. The quartic is converted back to the old units. -/
@[expose] noncomputable def KernelChart.oldUnitLocalCost
    (D : KernelChart) (c : JetFlowLocalVector) (z : ℂ) : ℝ :=
  (∑ w, ‖c.1 w‖) +
    (∑ wa : Fin 2 × Fin 2, (‖c.2.1 wa.1 wa.2 + z * D.unitJet wa.1 wa.2‖ +
      ‖z * D.unitJet wa.1 wa.2‖)) +
    ‖(1 + z) ^ 2 * c.2.2‖

private theorem oldUnitLocalCost_le (D : KernelChart) (c : JetFlowLocalVector) (z : ℂ)
    (ε : ℝ) (hε : ε ≤ 1) (hν : ∀ w, ‖c.1 w‖ ≤ ε)
    (hs : ∀ w a, ‖c.2.1 w a‖ ≤ ε) (hq : ‖c.2.2‖ ≤ ε) (hz : ‖z‖ ≤ ε) :
    D.oldUnitLocalCost c z ≤
      (10 + 2 * ∑ wa : Fin 2 × Fin 2, ‖D.unitJet wa.1 wa.2‖) * ε := by
  have hε₀ := (norm_nonneg z).trans hz
  have hmass : (∑ w, ‖c.1 w‖) ≤ 2 * ε := by
    simpa using Finset.sum_le_sum (fun w (_ : w ∈ Finset.univ) => hν w)
  have hr (wa : Fin 2 × Fin 2) :
      ‖c.2.1 wa.1 wa.2 + z * D.unitJet wa.1 wa.2‖ + ‖z * D.unitJet wa.1 wa.2‖ ≤
        ε + 2 * ε * ‖D.unitJet wa.1 wa.2‖ := by
    have hp : ‖z * D.unitJet wa.1 wa.2‖ ≤ ε * ‖D.unitJet wa.1 wa.2‖ := by
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_right hz (norm_nonneg _)
    linarith [norm_add_le (c.2.1 wa.1 wa.2) (z * D.unitJet wa.1 wa.2), hs wa.1 wa.2]
  have hslopes :
      (∑ wa : Fin 2 × Fin 2, (‖c.2.1 wa.1 wa.2 + z * D.unitJet wa.1 wa.2‖ +
        ‖z * D.unitJet wa.1 wa.2‖)) ≤
          4 * ε + 2 * ε * ∑ wa : Fin 2 × Fin 2, ‖D.unitJet wa.1 wa.2‖ := by
    simpa [Finset.sum_add_distrib, ← Finset.mul_sum] using
      Finset.sum_le_sum (fun wa (_ : wa ∈ Finset.univ) => hr wa)
  have hζ : ‖(1 : ℂ) + z‖ ≤ 2 := by
    have h := norm_add_le (1 : ℂ) z
    rw [norm_one] at h
    linarith
  have hfour : ‖(1 + z) ^ 2 * c.2.2‖ ≤ 4 * ε := by
    rw [norm_mul, norm_pow]
    exact (mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hζ 2) hq (norm_nonneg _) (by norm_num)).trans_eq (by norm_num)
  unfold KernelChart.oldUnitLocalCost
  linarith

/-- At a positive scale, the actual old-unit input consists of the
preceding fixed spatial remainder and the three prescribed local
insertions. The latter are charged at their dimensionless cost.
The estimate applies to the sine chart without a raw norm on the
reinjected slope. -/
theorem KernelChart.oldUnitSplitBudget_of_item3At
    (D : KernelChart) (W : RenormalizedQuasiparticleInteraction) (hp : W.fermiPoint = D.p)
    (h : ℕ → JetFlowLocalVector × ℂ) (κ b ε δ C : ℝ) (j : ℕ)
    (hC : 0 ≤ C) (hε : ε ≤ 1) (hν : ∀ w, ‖(h (j + 1)).1.1 w‖ ≤ ε)
    (hs : ∀ w a, ‖(h (j + 1)).1.2.1 w a‖ ≤ ε)
    (hq : ‖(h (j + 1)).1.2.2‖ ≤ ε) (hz : ‖(h (j + 1)).2‖ ≤ ε)
    (H : D.item3At W hp h κ b ε δ C j) :
    let V : JetKernel D.p := hp ▸ W.toJetKernel
    let h' : Hist (j + 1) := fun i => h i.val
    let s := infraredScale D.shell (j + 1)
    let R := (D.rootOut V h j).map (D.rem (j + 1))
    let K := (D.kin (j + 1) (KernelChart.z h')).smul (-1)
    let Q := (jetLocalQuartic D.p (h (j + 1)).1.2.2).normalize (1 + KernelChart.z h')⁻¹
    D.oldUnitRootInput h' (D.rootFull V h (j + 1)) =
      (((R.insert (D.oldLocal h')).insert K).insert Q) ∧
    (∑' i, (R.term i).normAt κ b s) +
      ENNReal.ofReal (D.oldUnitLocalCost (h (j + 1)).1 (KernelChart.z h')) ≤
      ENNReal.ofReal ((C + 10 + 2 * ∑ wa : Fin 2 × Fin 2, ‖D.unitJet wa.1 wa.2‖) * ε) ∧
    R.initialMass κ b s ≤ ENNReal.ofReal (C * δ * memory (3 / 4) (j + 1) 0) := by
  intro V h' s R K Q
  have hε₀ := (norm_nonneg ((h (j + 1)).2)).trans hz
  have hR : (∑' i, (R.term i).normAt κ b s) ≤ ENNReal.ofReal (C * ε) :=
    H.2.2.2.2.2.1
  have hcost := oldUnitLocalCost_le D (h (j + 1)).1 (h (j + 1)).2 ε hε hν hs hq hz
  have hM : 0 ≤ (10 + 2 * ∑ wa : Fin 2 × Fin 2, ‖D.unitJet wa.1 wa.2‖) * ε :=
    mul_nonneg (by positivity) hε₀
  refine ⟨?_, ?_, H.2.2.2.2.2.2⟩
  · unfold KernelChart.oldUnitRootInput
    rw [ite_eq_right (by omega : j + 1 ≠ 0)]
    rfl
  · refine (add_le_add hR (ENNReal.ofReal_le_ofReal hcost)).trans ?_
    rw [← ENNReal.ofReal_add (mul_nonneg hC hε₀) hM]
    apply ENNReal.ofReal_le_ofReal
    ring_nf
    exact le_rfl

end TiltedIsing.Impl.RG.Packet3
