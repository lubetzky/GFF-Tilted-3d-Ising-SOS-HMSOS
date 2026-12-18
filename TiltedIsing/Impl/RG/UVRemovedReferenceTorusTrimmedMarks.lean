-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.UVRemovedReferenceTorusBulkLift
public import TiltedIsing.Impl.RG.JetKernelInitialTrimBound
import Mathlib.Tactic

/-! # Initial marks: the scale-`0` trim of the lifted quotient kernel

(`I₀ = 𝓡₀ 𝖭 V₀`).

The initial marks are the images of the initial endpoint under the
actual trimming map `JetKernel.trim D 0`. For a root-pinned quotient
kernel `K`, the endpoint is its fundamental-domain lift
`finiteVolumeBulkLift p Γ K`. The marks are irrelevant
(`JetKernel.trim_isIrrelevant`), and the bound at the initial scale
(`JetKernel.trim_initialMomentNorm_le`) together with the lift comparison
(`finiteVolumeBulkLift_initialMomentNorm_le`) bounds their scale-`0`
norm by the quotient row norm of `K`.
-/

public section
open scoped BigOperators ENNReal
namespace TiltedIsing.Impl.RG

variable [JetSamplingKernel]

/-- The initial mark of a root-pinned quotient kernel: the trim at
scale `0` of its fundamental-domain lift. -/
@[expose] noncomputable def finiteVolumeInitialMark (D : InfraredShellData)
    (p : Fin 2 → ℝ × ℝ) (Γ : AddSubgroup (ℤ × ℤ))
    (K : (n : ℕ) → (Fin (n + 2) → JetLeg) → (Fin (n + 1) → (ℤ × ℤ) ⧸ Γ) → ℂ) :
    JetKernel p :=
  (finiteVolumeBulkLift p Γ K).trim D 0

/-- Initial marks are irrelevant: their quadratic sectors carry two
derivatives, their quartic sectors one, and cross-flavour quadratic
sectors vanish. -/
theorem finiteVolumeInitialMark_isIrrelevant (D : InfraredShellData)
    (p : Fin 2 → ℝ × ℝ) (Γ : AddSubgroup (ℤ × ℤ))
    (K : (n : ℕ) → (Fin (n + 2) → JetLeg) → (Fin (n + 1) → (ℤ × ℤ) ⧸ Γ) → ℂ) :
    (finiteVolumeInitialMark D p Γ K).IsIrrelevant :=
  JetKernel.trim_isIrrelevant _ D 0

/-- The initial-scale bound on the torus. There are absolute
constants `cS ≥ 1`, `c > 0` (those of `JetKernel.trim_initialMomentNorm_le`)
such that for every decay constant `0 < κ ≤ c`, every shell datum valid
at scale `0`, every degree weight `ρ ≥ 0` and every root-pinned quotient
kernel `K`, the initial mark has norm at scale `s_0` at most
`3 cS (2 + 48/κ⁴)` times the quotient row norm of `K` with decay
constant `4 κ` and degree weight `2 ρ`. -/
theorem finiteVolumeInitialMark_normAt_le :
    ∃ cS c : ℝ, 1 ≤ cS ∧ 0 < c ∧ ∀ κ : ℝ, 0 < κ → κ ≤ c →
      ∀ (D : InfraredShellData), JetSamplingKernel.Valid D 0 →
      ∀ (ρ : ℝ), 0 ≤ ρ → ∀ (p : Fin 2 → ℝ × ℝ) (Γ : AddSubgroup (ℤ × ℤ))
        [Fintype ((ℤ × ℤ) ⧸ Γ)]
        (K : (n : ℕ) → (Fin (n + 2) → JetLeg) → (Fin (n + 1) → (ℤ × ℤ) ⧸ Γ) → ℂ),
        (finiteVolumeInitialMark D p Γ K).normAt κ ρ (infraredScale D 0) ≤
          ENNReal.ofReal (3 * cS) * (ENNReal.ofReal (2 + 48 / κ ^ 4) *
            finiteVolumeJetRowNorm Γ K (4 * κ) (2 * ρ) (infraredScale D 0)) := by
  obtain ⟨cS, c, hcS, hc, htrim⟩ := JetKernel.trim_initialMomentNorm_le
  refine ⟨cS, c, hcS, hc, ?_⟩
  intro κ hκ hκc D hD ρ hρ p Γ _ K
  have hs : 0 < infraredScale D 0 := div_pos D.dStar.property (by positivity)
  exact (htrim κ hκ.le hκc D 0 hD ρ p (finiteVolumeBulkLift p Γ K)).trans
    (mul_le_mul' le_rfl
      (finiteVolumeBulkLift_initialMomentNorm_le p Γ K κ ρ (infraredScale D 0) hκ hρ hs))

end TiltedIsing.Impl.RG
