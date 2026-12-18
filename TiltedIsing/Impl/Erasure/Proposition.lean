-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Ising.FiberMarginal

@[expose] public section

namespace TiltedIsing.Impl.Erasure

open TiltedIsing.Impl.Ising

/-- The finite-volume erasure has bubble-free image, is the identity on bubble-free
configurations, has the stated translation, end-reversal, and extension symmetries, and its
Boltzmann weight is exactly grouped by erasure fibers (§6.6.1 [`sec:ising-bubbles`]). -/
theorem ising_erasure_proposition (β : ℝ) (n Θ₁ Θ₂ : ℕ+) (M : ℕ) :
    (∀ σ : ErasureCylinderConfig n Θ₁ Θ₂ M,
      TiltedIsing.isingErasure n Θ₁ Θ₂ M σ ∈
        TiltedIsing.tiltedConfigs n Θ₁ Θ₂ M) ∧
    (∀ σ : ErasureCylinderConfig n Θ₁ Θ₂ M,
      TiltedIsing.IsBubbleFree n Θ₁ Θ₂ M
        (TiltedIsing.isingErasure n Θ₁ Θ₂ M σ)) ∧
    (∀ M (σ : TiltedIsing.tiltedConfigs n Θ₁ Θ₂ M)
      (hBubble : TiltedIsing.IsBubbleFree n Θ₁ Θ₂ M σ.1),
      TiltedIsing.isingErasure n Θ₁ Θ₂ M σ = σ.1) ∧
    (∀ M (σ : TiltedIsing.tiltedConfigs n Θ₁ Θ₂ M) (γ : ℤ × ℤ × ℤ)
      (hγ : ∀ τ, τ ∈ TiltedIsing.tiltedConfigs n Θ₁ Θ₂ M ↔
        TiltedIsing.Impl.Erasure.translateConfiguration (-γ) τ ∈
          TiltedIsing.tiltedConfigs n Θ₁ Θ₂ M),
      TiltedIsing.isingErasure n Θ₁ Θ₂ M
          ⟨TiltedIsing.Impl.Erasure.translateConfiguration (-γ) σ.1,
            (hγ σ.1).mp σ.2⟩ =
        TiltedIsing.Impl.Erasure.translateConfiguration (-γ)
          (TiltedIsing.isingErasure n Θ₁ Θ₂ M σ)) ∧
    (∀ M (σ : TiltedIsing.tiltedConfigs n Θ₁ Θ₂ M),
      TiltedIsing.isingErasure n Θ₁ Θ₂ M
          ⟨TiltedIsing.Impl.Erasure.endSpinReversal σ.1,
            TiltedIsing.Impl.Erasure.endSpinReversal_periodic n Θ₁ Θ₂ M σ.1 σ.2⟩ =
        TiltedIsing.Impl.Erasure.endSpinReversal
          (TiltedIsing.isingErasure n Θ₁ Θ₂ M σ)) ∧
    (∀ M₀ M₀' (hM₀M₀' : M₀ ≤ M₀') (σ : ℤ × ℤ × ℤ → Bool)
        (hσM₀ : σ ∈ TiltedIsing.tiltedConfigs n Θ₁ Θ₂ M₀)
        (hσM₀' : σ ∈ TiltedIsing.tiltedConfigs n Θ₁ Θ₂ M₀'),
      TiltedIsing.isingErasure n Θ₁ Θ₂ M₀' ⟨σ, hσM₀'⟩ =
        TiltedIsing.isingErasure n Θ₁ Θ₂ M₀ ⟨σ, hσM₀⟩) ∧
    (erasurePartitionFunction β n Θ₁ Θ₂ M = erasureFiberWeightSum β n Θ₁ Θ₂ M) ∧
    (∀ I : ErasureInterface n Θ₁ Θ₂ M,
      erasureFiberWeight β n Θ₁ Θ₂ M I =
        Real.exp (-β * (TiltedIsing.isingEnergy n I.1.1 : ℝ)) *
          erasureFiberCorrection β n Θ₁ Θ₂ M I) := by
  have hsym := identity_symmetries n Θ₁ Θ₂
  have hmarg := erasure_fiber_marginal β n Θ₁ Θ₂ M
  refine ⟨?_, ?_, hsym.1, hsym.2.1, hsym.2.2.1, hsym.2.2.2, hmarg.1, hmarg.2⟩
  · intro σ
    let hcut := tree_cut_cochain n Θ₁ Θ₂ M σ
    exact ⟨hcut.2.2.2.2.2.2.1, hcut.2.2.2.2.1, hcut.2.2.2.2.2.1⟩
  · intro σ
    exact (bubble_free_cut n Θ₁ Θ₂ M σ).1

end TiltedIsing.Impl.Erasure

end
