-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.JetKernelPretrimNorm
public import TiltedIsing.Impl.RG.JetKernelReadoutVanishing
import Mathlib.Tactic

/-! # Comparing the pre-trimming and next-scale norms

Only the spatial weight changes between the two norms.
The dimensional scale and every derivative power already use s/2.
-/

public section
open Classical
open scoped BigOperators
namespace TiltedIsing.Impl.RG

/-- Write the pre-trimming degree norm at the zero anchor. -/
theorem JetKernel.pretrimDegreeNorm_eq_at_zero {p : Fin 2 → ℝ × ℝ}
    (K : JetKernel p) (κ s : ℝ) (n : ℕ) :
    K.pretrimDegreeNorm κ s n = (Nat.factorial (n + 2) : ENNReal)⁻¹ *
      ∑' a : Fin (n + 2) → JetLeg, ∑' x : RGAnchoredPositionTuple (n + 1),
        ENNReal.ofReal (‖K.value (n + 2) a x.val‖ *
          ((s / 2) ^ jetWordOrder a * jetPositionWeight κ s x.val)) := by
  unfold pretrimDegreeNorm
  congr 1
  apply tsum_congr
  intro a
  rw [(K.sector (n + 2) a).pinnedNorm_eq_anchorMass _ 0]
  simp only [RenormalizedCovariantKernel.anchorMass, sector, add_zero]

/-- The pre-trimming degree norm dominates the next-scale degree norm
with constant one. There is no sampling cost in this comparison. -/
theorem JetKernel.degreeNorm_half_le_pretrimDegreeNorm {p : Fin 2 → ℝ × ℝ}
    (K : JetKernel p) (κ s : ℝ) (hκ : 0 ≤ κ) (hs : 0 ≤ s) (n : ℕ) :
    K.degreeNorm κ (s / 2) n ≤ K.pretrimDegreeNorm κ s n := by
  rw [degreeNorm, K.pretrimDegreeNorm_eq_at_zero]
  apply mul_le_mul_right
  apply ENNReal.tsum_le_tsum
  intro a
  rw [K.sectorNorm_eq_at κ (s / 2) (n + 1) a 0]
  apply ENNReal.tsum_le_tsum
  intro x
  simp only [add_zero]
  apply ENNReal.ofReal_le_ofReal
  gcongr
  exact jetPositionWeight_scale_mono x.val hκ (by linarith)

/-- The full pre-trimming norm dominates the next-scale norm, retaining
all degree weights and factorials. -/
theorem JetKernel.normAt_half_le_pretrimNorm {p : Fin 2 → ℝ × ℝ}
    (K : JetKernel p) (κ ρ s : ℝ) (hκ : 0 ≤ κ) (hs : 0 ≤ s) :
    K.normAt κ ρ (s / 2) ≤ K.pretrimNorm κ ρ s := by
  unfold normAt pretrimNorm
  apply ENNReal.tsum_le_tsum
  intro n
  exact mul_le_mul_right (K.degreeNorm_half_le_pretrimDegreeNorm κ s hκ hs n) _

/-- Finiteness of N-dagger supplies C4 at the next scale. -/
theorem JetKernel.finiteAt_half_of_pretrimNorm_lt_top {p : Fin 2 → ℝ × ℝ}
    {K : JetKernel p} {κ ρ s : ℝ} (hκ : 0 ≤ κ) (hs : 0 ≤ s)
    (hK : K.pretrimNorm κ ρ s < ⊤) : K.FiniteAt κ ρ (s / 2) :=
  lt_of_le_of_lt (K.normAt_half_le_pretrimNorm κ ρ s hκ hs) hK

/-- L vanishes on irrelevant kernels in the pre-trimming analytic domain. -/
theorem JetKernel.IsIrrelevant.localReadout_eq_zero_of_pretrimNorm_lt_top
    {p : Fin 2 → ℝ × ℝ} {K : JetKernel p} {κ ρ s : ℝ}
    (hI : K.IsIrrelevant) (hκ : 0 < κ) (hρ : 0 < ρ) (hs : 0 < s)
    (hK : K.pretrimNorm κ ρ s < ⊤) : K.localReadout (s / 2) = ⟨0, 0, 0⟩ :=
  hI.localReadout_eq_zero (K.finiteAt_half_of_pretrimNorm_lt_top hκ.le hs.le hK)
    hκ hρ (by positivity) (s / 2)

end TiltedIsing.Impl.RG
