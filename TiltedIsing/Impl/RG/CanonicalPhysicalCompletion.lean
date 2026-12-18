-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CanonicalPhysicalPatternGas

/-! # Canonical completion equals the actual physical-sector partition

§4.1.1 [`sec:canonical-extension`]. The proof follows actual configurations
to their constrained support gas, then their unique overlap components,
and finally substitutes the canonical coefficients in the finite sum.
-/

@[expose] public section
namespace TiltedIsing.Impl.RG
open TiltedIsing.Impl.Tetris TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Sos
noncomputable section

/-- Physical-sector partition identity of canonical completion,
§4.1.1 [`sec:canonical-extension`]. No factorization, activity, transport or regrouping
premise is imposed on the physical reference or partition function. -/
theorem canonicalCompletion_eq_physicalPartition
    (K : Set (ℝ × ℝ)) (hK : CompactPositiveSlopes K)
    {n Θ₁ Θ₂ : ℕ+} (hn : 1000 ≤ (n : ℕ))
    (hslope : (((Θ₁ : ℕ) : ℝ)/(n : ℕ), ((Θ₂ : ℕ) : ℝ)/(n : ℕ)) ∈ K)
    (β : ℝ) (hR : 2 ≤ historyRadius β) (hβ : 0 < β)
    (φ : PeriodicFootprintReference n Θ₁ Θ₂) :
    canonicalCompletion K hK β hR φ.matching.descend =
      CanonicalPeriodicGas.physicalPartition φ β := by
  rw [canonicalCompletion_eq_periodicPatternSum K hK hn hslope β hR φ,
    CanonicalPeriodicGas.physicalPartition_eq_supportGas]
  exact (CanonicalPeriodicGas.periodicSupportGas_eq_matchingPatternSum φ β hR hβ).symm

end
end TiltedIsing.Impl.RG
