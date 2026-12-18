-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ConditionalRenormalizedTreesPhysicalInteraction
import Mathlib.Tactic

/-! # Local jets and scale gains of the actual initial interaction

See the proof of Theorem 5.17 [`thm:conditional-renormalized-trees`]. The constant is the absolute constant supplied by
`infraredLocalization_physical`. Every remainder uses the moments of
its own original lattice kernel.
-/

public section
open scoped BigOperators
namespace TiltedIsing.Impl.RG

/-- Taylor subtraction order in the initial endpoint (the proof of Theorem 5.17 [`thm:conditional-renormalized-trees`]). -/
@[expose] def initialEndpoint_subtractionOrder (n : ℕ) : ℕ :=
  if n = 2 then 2 else if n = 4 then 1 else 0

/-- Every nonconstant balanced endpoint gains at least one scale power. -/
theorem initialEndpoint_scaleExponent_ge_one (m : ℕ) (hm : 1 ≤ m) :
    1 ≤ ((2*m : ℕ) : ℝ)/2 - 2 + initialEndpoint_subtractionOrder (2*m) := by
  by_cases h₁ : m = 1
  · subst m; norm_num [initialEndpoint_subtractionOrder]
  by_cases h₂ : m = 2
  · subst m; norm_num [initialEndpoint_subtractionOrder]
  have hn₂ : 2*m ≠ 2 := by omega
  have hn₄ : 2*m ≠ 4 := by omega
  have hm₃ : (3 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (show 3 ≤ m by omega)
  simp only [initialEndpoint_subtractionOrder, if_neg hn₂, if_neg hn₄, Nat.cast_zero,
    Nat.cast_mul, Nat.cast_ofNat]
  linarith

/-- The absolute localization constant, fixed before every initial datum. -/
@[expose] noncomputable def initialEndpoint_localizationConstant : ℝ :=
  Classical.choose infraredLocalization_physical

/-- The internal localization statements needed for an initial endpoint:
separate the physical local jets and control the two Taylor remainders. -/
@[expose] def InitialEndpointLocalization (W : RenormalizedQuasiparticleInteraction) : Prop :=
  (∀ (α : Fin 2 → Fin 4), InfraredBalancedLabels α →
    infraredLabelFlavor (α 0) ≠ infraredLabelFlavor (α 1) →
    (rgOrderedKernelFermiJet W.localResonantKernel 1 α).value = 0 ∧
      ∀ i axis, (rgOrderedKernelFermiJet W.localResonantKernel 1 α).firstDerivative i axis = 0) ∧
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
    ∀ (q : RenormalizedPhysicalMomenta W α) (s : ℝ), 0 ≤ s →
      (∀ i, momentumNorm (q.quasi i) ≤ s) →
    ‖infraredPhysicalRemainderFourier W 1 α q.quasi‖ ≤
      initialEndpoint_localizationConstant * rgOrderedKernelSpatialMoment W.lattice 1 2 * s^2) ∧
  (∀ (α : Fin 4 → Fin 4) (q : RenormalizedPhysicalMomenta W α) (s : ℝ), 0 ≤ s →
      (∀ i, momentumNorm (q.quasi i) ≤ s) →
    ‖infraredPhysicalRemainderFourier W 3 α q.quasi‖ ≤
      initialEndpoint_localizationConstant * rgOrderedKernelSpatialMoment W.lattice 3 1 * s)

/-- Instantiate the physical localization theorem on the same
interaction. No independent jet or remainder is selected. -/
theorem initialEndpoint_localization (W : RenormalizedQuasiparticleInteraction) :
    0 < initialEndpoint_localizationConstant ∧ InitialEndpointLocalization W := by
  obtain ⟨hC,h⟩ := Classical.choose_spec infraredLocalization_physical
  obtain ⟨_,_,_,hcross,_,_,hlocal,hquad,hquartic⟩ := h W
  exact ⟨hC,hcross,hlocal,hquad,hquartic⟩

end TiltedIsing.Impl.RG
