-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.JetKernelNorm
import Mathlib.Tactic

/-!
# The pre-trimming norm and exact normalization transport

The pre-trimming norm uses next-scale dimensional powers
and current-scale spatial weights. This distinction is necessary for
trimming, whereas the unchanged irrelevant carry pays no trimming constant.
-/

public section
open Classical
open scoped BigOperators
namespace TiltedIsing.Impl.RG

/-- Pre-trimming degree norm: jets are measured at s/2 but spatial decay
is measured at s. -/
@[expose] noncomputable def JetKernel.pretrimDegreeNorm {p : Fin 2 → ℝ × ℝ}
    (K : JetKernel p) (κ s : ℝ) (n : ℕ) : ENNReal :=
  (Nat.factorial (n + 2) : ENNReal)⁻¹ * ∑' a : Fin (n + 2) → JetLeg,
    (K.sector (n + 2) a).pinnedNorm (fun z =>
      (s / 2) ^ jetWordOrder a * jetPositionWeight κ s z.val)

/-- The norm `𝓝_h†`. No external-leg projection is present. -/
@[expose] noncomputable def JetKernel.pretrimNorm {p : Fin 2 → ℝ × ℝ}
    (K : JetKernel p) (κ ρ s : ℝ) : ENNReal :=
  ∑' n : ℕ, ENNReal.ofReal (ρ ^ (n + 2) * (s / 2) ^ ((n + 2 : ℝ) / 2 - 2)) *
    K.pretrimDegreeNorm κ s n

/-- Field normalization does not change the derivative support. -/
theorem JetKernel.IsIrrelevant.normalize {p : Fin 2 → ℝ × ℝ} {K : JetKernel p}
    (hK : K.IsIrrelevant) (ζ : ℂ) : (K.normalize ζ).IsIrrelevant := by
  refine ⟨?_, ?_, ?_⟩
  · intro a ha x
    simp only [JetKernel.normalize, hK.1 a ha x, mul_zero]
  · intro a ha x
    simp only [JetKernel.normalize, hK.2.1 a ha x, mul_zero]
  · intro a ha x
    simp only [JetKernel.normalize, hK.2.2 a ha x, mul_zero]

/-- The norm of a sector after normalization is multiplied by exactly its
normalization modulus. There is no additional constant per leg or scale. -/
theorem JetKernel.normalize_sectorNorm {p : Fin 2 → ℝ × ℝ} (K : JetKernel p)
    (ζ : ℂ) (κ s : ℝ) (n : ℕ) (a : Fin (n + 1) → JetLeg) :
    (K.normalize ζ).sectorNorm κ s n a =
      ENNReal.ofReal (‖ζ⁻¹ ^ ((n + 1) / 2)‖) * K.sectorNorm κ s n a := by
  rw [(K.normalize ζ).sectorNorm_eq_at κ s n a 0, K.sectorNorm_eq_at κ s n a 0]
  simp only [normalize, norm_mul, mul_assoc,
    ENNReal.ofReal_mul (norm_nonneg _), ENNReal.tsum_mul_left]

end TiltedIsing.Impl.RG
