-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Interface.InterfaceBallAgreement
public import TiltedIsing.Impl.Interface.InterfaceWitnessEnlargement
public import TiltedIsing.Impl.Interface.InterfacePlanarSwapContact

/-! # Summability for the physical planar swap

The normalizer input for the reference swap follows from the physical
restricted-kernel summability theorem for every triangle window. -/

@[expose] public section
namespace TiltedIsing.Impl.Interface
open TiltedIsing.Impl.Tetris TiltedIsing.Impl.Sos TiltedIsing.Impl.Lozenge
open TiltedIsing.Impl.Transfer
open scoped Classical ENNReal
noncomputable section

/-- The finite-sum field of `PhysicalPlanarSwapInputs` holds uniformly for
physical window faces at sufficiently large inverse temperature. -/
theorem interfacePlanarPhysicalSwap_finite_window {C₀ : ℕ}
    (U : InterfacePerturbation C₀) :
    ∃ β₀ : ℝ, ∀ β ≥ β₀,
      ∀ {n Θ₁ Θ₂ : ℕ+} (hn : 3 ≤ (n : ℕ))
        (M : RootingVolumeTorusTiling n Θ₁ Θ₂)
        (keep : U.family.Label (interfacePhysicalContactWorld U hn M.1) → Prop)
        (triangles : Finset (QuotientHexVertex (diagonalLattice n Θ₁ Θ₂))),
        interfaceWeightedHistorySum (φ := interfaceReferenceSurface M)
          (hφ := sosPhysicalImageReference_monotone M) U β hn M.1 M.2 keep
          (interfacePerturbedWindowFaces (interfaceReferenceSurface M) triangles) ≠ ⊤ := by
  obtain ⟨β₀, hβ₀⟩ := interfacePerturbedKernelSummability U
  refine ⟨β₀, fun β hβ n Θ₁ Θ₂ hn M keep triangles => ?_⟩
  apply hβ₀ β hβ hn M.1 M.2 keep _
  intro q hq
  have hq' := (Finset.mem_filter.mp hq).1
  simpa [interfacePositiveBudgetReferencePatch] using hq'

end
end TiltedIsing.Impl.Interface
