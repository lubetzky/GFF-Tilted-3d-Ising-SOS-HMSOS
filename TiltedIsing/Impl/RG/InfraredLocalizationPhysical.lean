-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RenormalizedTreePhysicalGains
import Mathlib.Tactic

/-! # Infrared localization on the physical interaction class

§5.4.1 [`sec:infrared-scales`]. The source statement is about one interaction W, obtained
by Fermi-phase decomposition from a balanced translation-invariant lattice
interaction and tested on its supported physical momentum carrier. The
cross-flavor exclusion is derived for this W; it is not an independent
character hypothesis or a flavor-conservation assumption on its kernels.
-/

public section
namespace TiltedIsing.Impl.RG
open scoped BigOperators

/-- §5.4.1 [`sec:infrared-scales`] on the physical interaction class
(§5.4.1 [`sec:infrared-scales`], proof §5.4.1 [`sec:infrared-scales`]). The absolute constant precedes W;
both remainder estimates use moments of W's original lattice kernel,
which equal its Fermi-decomposed spatial moments. -/
theorem infraredLocalization_physical :
    ∃ C : ℝ, 0 < C ∧ ∀ W : RenormalizedQuasiparticleInteraction,
      (∀ (n : ℕ) (α : Fin n → Fin 4), InfraredBalancedLabels α →
        ∃ m : ℕ, n = 2 * m) ∧
      (∀ m l : ℕ, 1 ≤ m →
        (0 ≤ infraredEngineeringDimension m l ↔
          (m = 1 ∧ l ≤ 1) ∨ (m = 2 ∧ l = 0))) ∧
      (∀ (α : Fin 2 → Fin 4), InfraredBalancedLabels α →
        infraredLabelFlavor (α 0) ≠ infraredLabelFlavor (α 1) →
        W.physicalFourier 1 α 0 = 0 ∧
          HasFDerivAt (𝕜 := ℝ) (W.physicalFourier 1 α) 0 0) ∧
      (∀ (α : Fin 2 → Fin 4), InfraredBalancedLabels α →
        infraredLabelFlavor (α 0) ≠ infraredLabelFlavor (α 1) →
        (rgOrderedKernelFermiJet W.localResonantKernel 1 α).value = 0 ∧
          ∀ i axis, (rgOrderedKernelFermiJet W.localResonantKernel 1 α).firstDerivative i axis = 0) ∧
      (∀ α : Fin 4 → Fin 4, ∃ c : ℂ, infraredLocalWord α =
        c • (Grassmann.pair (0 : Fin 2) 0 * Grassmann.pair (1 : Fin 2) 1)) ∧
      (∀ (n : ℕ) (α : Fin n → Fin 4), ¬ Function.Injective α → infraredLocalWord α = 0) ∧
      (∀ q : Fin 2 → Fin 2 → ℝ × ℝ,
        infraredPhysicalLocalPart W q =
          (∑ ω : Fin 2,
            ((rgOrderedKernelQuadraticLocalJet W.localResonantKernel ω).1 +
              ((q ω 1).1 : ℂ) * (rgOrderedKernelQuadraticLocalJet W.localResonantKernel ω).2 0 +
              ((q ω 1).2 : ℂ) * (rgOrderedKernelQuadraticLocalJet W.localResonantKernel ω).2 1) •
                Grassmann.pair ω ω) +
          rgOrderedKernelQuarticLocalValue W.localResonantKernel •
            (Grassmann.pair (0 : Fin 2) 0 * Grassmann.pair (1 : Fin 2) 1)) ∧
      (∀ (α : Fin 2 → Fin 4), InfraredBalancedLabels α →
        ∀ (q : RenormalizedPhysicalMomenta W α) (s : ℝ),
          0 ≤ s → (∀ i, momentumNorm (q.quasi i) ≤ s) →
          ‖infraredPhysicalRemainderFourier W 1 α q.quasi‖ ≤
            C * rgOrderedKernelSpatialMoment W.lattice 1 2 * s ^ 2) ∧
      (∀ (α : Fin 4 → Fin 4) (q : RenormalizedPhysicalMomenta W α) (s : ℝ),
        0 ≤ s → (∀ i, momentumNorm (q.quasi i) ≤ s) →
        ‖infraredPhysicalRemainderFourier W 3 α q.quasi‖ ≤
          C * rgOrderedKernelSpatialMoment W.lattice 3 1 * s) := by
  refine ⟨1, by norm_num, ?_⟩
  intro W
  refine ⟨(fun _ α h => infraredBalancedLabels_even α h),
    infraredEngineeringDimension_classification,
    W.physicalFourier_crossFlavor_localJet, W.localResonantKernel_crossFlavor_jet,
    infraredLocalWord_quartic_unique, (fun _ α h => infraredLocalWord_repeated α h),
    (infraredPhysicalLocalization_localForm W).2.2, ?_, ?_⟩
  · intro α hb q s hs hq
    simpa only [one_mul] using infraredPhysicalLocalization_quadraticGain W α hb q hs hq
  · intro α q s hs hq
    simpa only [one_mul] using infraredPhysicalLocalization_quarticGain W α q hs hq

end TiltedIsing.Impl.RG
