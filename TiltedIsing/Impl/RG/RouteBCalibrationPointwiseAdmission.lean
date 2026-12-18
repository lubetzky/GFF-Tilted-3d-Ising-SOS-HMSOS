-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBAtomicMarkedBudget
public import TiltedIsing.Impl.RG.RouteBReferencePinnedUVLimits
public import TiltedIsing.Impl.RG.RouteBReferenceAllOrderRun

/-! # The common-price admission witnesses at a stopped member -/

public section

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun

open Set Packet3 TiltedIsing.Impl.Reference TiltedIsing.Impl.Reference.Packet7R1

/-- Attach the physical admission interval and the H₅ comparison to the
reference admission witness at the same activity and receiving weights. -/
theorem packet9RouteB_pointwiseAdmissions_of_reference_physical_difference
    (A : AdaptedInfraredCutoffData) (g : ℝ) (c : Fin 3 → Fin 2 → ℂ)
    (Y : Item5PrescribedExpansion (physicalKernelChart A false))
    (κ b c₁ cΓ δ : ℝ)
    (hReference : ∃ V : RouteBReferenceOrders, V.PinnedViaUV (physicalNativeShellChart A) ∧
      ∃ hfin : ∀ f m hf χ α, (∑' r, (((g : ℂ) /
        (packet7C3Parameters (physicalNativeShellChart A)).discriminant)^r •
        V f m hf χ α r).variation univ) ≠ ⊤,
      ∃ scale : ℝ, 0 < scale ∧ scale ≤ 1 ∧ ∀ ell : ℝ, 0 < ell → ell ≤ scale →
        ∀ j, ((packet9RouteBReferenceAllOrderRun A 1 g c V hfin).routeBAllOrderScale
          ell).Admissible κ b 1 1 1 1 c₁ cΓ 1 δ 0 j)
    (hPhysical : ∃ scale : ℝ, 0 < scale ∧ scale ≤ 1 ∧
      ∀ ell : ℝ, 0 < ell → ell ≤ scale → ∀ j,
        (Y.routeBAllOrderScale ell).Admissible κ b 1 1 1 1 c₁ cΓ 1 δ 0 j)
    (hDifference : ∀ (V : RouteBReferenceOrders)
      (hfin : ∀ f m hf χ α, (∑' r, (((g : ℂ) /
        (packet7C3Parameters (physicalNativeShellChart A)).discriminant)^r •
        V f m hf χ α r).variation univ) ≠ ⊤) (ell : ℝ),
      0 < ell →
      ((routeBRestoreInitialOrdinaryQuartic A g
        (routeBOrientedTaylorRun A 1 g c V hfin)).routeBScale ell).Admissible
          κ b 1 1 1 1 c₁ cΓ 1 δ 0 0 →
      (Y.routeBScale ell).Admissible κ b 1 1 1 1 c₁ cΓ 1 δ 0 0 →
      ∃ Q, Packet8RouteBDifferenceAt
        ((routeBRestoreInitialOrdinaryQuartic A g
          (routeBOrientedTaylorRun A 1 g c V hfin)).routeBScale ell)
        (Y.routeBScale ell) c₁ cΓ 1 κ b Q) :
    ∃ V : RouteBReferenceOrders, V.PinnedViaUV (physicalNativeShellChart A) ∧
      ∃ hfin : ∀ f m hf χ α, (∑' r, (((g : ℂ) /
        (packet7C3Parameters (physicalNativeShellChart A)).discriminant)^r •
        V f m hf χ α r).variation univ) ≠ ⊤,
      ∃ yScale pScale : ℝ, 0 < yScale ∧ 0 < pScale ∧
        (∀ ell : ℝ, 0 < ell → ell ≤ yScale → ∀ j,
          (Y.routeBAllOrderScale ell).Admissible κ b 1 1 1 1 c₁ cΓ 1 δ 0 j) ∧
        (∀ ell : ℝ, 0 < ell → ell ≤ pScale → ∀ j,
          ((packet9RouteBReferenceAllOrderRun A 1 g c V hfin).routeBAllOrderScale
            ell).Admissible κ b 1 1 1 1 c₁ cΓ 1 δ 0 j) ∧
        ∀ ell : ℝ, 0 < ell →
          ((routeBRestoreInitialOrdinaryQuartic A g
            (routeBOrientedTaylorRun A 1 g c V hfin)).routeBScale ell).Admissible
              κ b 1 1 1 1 c₁ cΓ 1 δ 0 0 →
          (Y.routeBScale ell).Admissible κ b 1 1 1 1 c₁ cΓ 1 δ 0 0 →
          ∃ Q, Packet8RouteBDifferenceAt
            ((routeBRestoreInitialOrdinaryQuartic A g
              (routeBOrientedTaylorRun A 1 g c V hfin)).routeBScale ell)
            (Y.routeBScale ell) c₁ cΓ 1 κ b Q := by
  obtain ⟨V, hPinned, hfin, pScale, hpScale, _, hPAdmit⟩ := hReference
  obtain ⟨yScale, hyScale, _, hYAdmit⟩ := hPhysical
  exact ⟨V, hPinned, hfin, yScale, pScale, hyScale, hpScale, hYAdmit, hPAdmit,
    hDifference V hfin⟩

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun
