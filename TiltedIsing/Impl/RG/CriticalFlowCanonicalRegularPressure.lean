-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT2BulkHistory
public import TiltedIsing.Impl.Transfer.WitnessLastModeVacuumPlanarOrder
import TiltedIsing.Impl.Transfer.LastModeMovingPhysicalShellBudget
import TiltedIsing.Impl.Transfer.WitnessLastModeVacuumBulkSeries
import Mathlib.Tactic

/-! # The planar regular-shell part of the pressure -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Transfer
open scoped ENNReal

/-- The full regular-shell pressure density of the native history is small
with its incoming kernels. The estimate uses only the planar shell bounds,
so it applies before choosing the torus, the twist or a stopping shell
(the proof of Theorem 5.39 [`thm:canonical-local-limit`], regular vacuum part of the pressure). -/
theorem physicalT3_nativeRegularDensity_le_of_planarBounds
    (A : AdaptedInfraredCutoffData) (V : JetKernel A.shell.p)
    (κ ρ c₁ cΓ cGram M : ℝ)
    (hκ : 0 ≤ κ) (hρ : 0 < ρ) (hc₁ : 0 ≤ c₁) (hGram : 0 < cGram)
    (hcost : cΓ ≤ cGram) (hM : 0 ≤ M) (hsmall : (c₁ / cGram) * M ≤ 1)
    (hreserve : 4 * ((5/4) * Real.sqrt cGram / ρ) ≤ 1) :
    let D := physicalNativeShellChart A
    let g := PhysicalT2BulkHistory.shells A V
    let input := PhysicalT2BulkHistory.input A V
    let s := infraredScale D.shell
    (∀ j, SourceRGShellBounds D j κ c₁ cΓ (g j)) →
    (∀ j, (input j).normAt κ ρ (s j) ≤ ENNReal.ofReal M) →
    ‖∑' j, ∑' k, witnessLastModePlanarVacuumOrder D (g j) ρ (s j) cGram k (input j)‖ ≤
      (8/3 : ℝ) * (s 0)^2 * M := by
  intro D g input s hg hnorm
  let G (j : ℕ) := jetKernelOneStepUnitPairing (s j) cGram (sourceRGShellPairing D (g j)).value
  have hf j : (input j).FiniteAt κ ρ (s j) := (hnorm j).trans_lt ENNReal.ofReal_lt_top
  have hm j : ((input j).normAt κ ρ (s j)).toReal ≤ M :=
    ENNReal.toReal_le_of_le_ofReal hM (hnorm j)
  let τ : Fin 2 → AddChar (ℤ × ℤ) ℂ := fun _ => 1
  have hτ w z : ‖τ w z‖ = 1 := by simp [τ]
  have hlift (j : ℕ) (l m : JetLeg) :
      Summable (fun z => ‖G j (l, z) (m, 0)‖ * jetKernelOneStepLineWeight κ (s j) z) ∧
      (∑' z, ‖G j (l, z) (m, 0)‖ * jetKernelOneStepLineWeight κ (s j) z) ≤
        (c₁ / cGram) / (s j)^2 := by
    simpa only [finiteVolumeBBFLiftedUnitPairing, sub_zero, norm_mul, hτ, one_mul, G, s] using
      lastMode_liftedShellLine_of_sourceBounds (hg j) hGram τ hτ l m
  obtain ⟨_, hbound, hsum⟩ := witnessLastMode_bulkVacuumSeries_of_inputBounds D 0 g input
    κ κ ρ c₁ cΓ cGram (c₁ / cGram) M hκ hρ (div_nonneg hc₁ hGram.le) hM hsmall
    hcost hreserve (fun j => by simpa only [Nat.zero_add] using hg j)
    (fun j => by simpa only [Nat.zero_add, s, D, physicalNativeShellChart] using hf j)
    (fun j => by simpa only [Nat.zero_add, s, D, physicalNativeShellChart] using hm j)
    (fun j l m => by simpa only [Nat.zero_add, s, G] using (hlift j l m).1)
    (fun j l m => by simpa only [Nat.zero_add, s, G] using (hlift j l m).2)
  simp only [Nat.zero_add] at hbound hsum
  have hmajor (j : ℕ) : 2 * ((s j)^2 * M) = (2 * (s 0)^2 * M) * (1/4 : ℝ)^j := by
    rw [show s j = s 0 / (2 : ℝ)^j by simp [s, infraredScale]]
    rw [div_pow, ← pow_mul, mul_comm j 2, pow_mul, div_eq_mul_inv, ← inv_pow]
    norm_num
    ring
  have hs : Summable (fun j : ℕ => (2 * (s 0)^2 * M) * (1/4 : ℝ)^j) :=
    (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
  refine (norm_tsum_le_tsum_norm hsum).trans ((hsum.tsum_le_tsum (fun j => ?_) hs).trans_eq ?_)
  · rw [← hmajor]
    exact hbound j
  · rw [tsum_mul_left, tsum_geometric_of_lt_one (by norm_num : 0 ≤ (1/4 : ℝ)) (by norm_num)]
    ring

end TiltedIsing.Impl.RG.Packet3
