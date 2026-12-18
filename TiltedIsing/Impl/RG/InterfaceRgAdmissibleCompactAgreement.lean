-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.InterfaceRgAdmissibleDiagonalAgreement
import TiltedIsing.Impl.RG.InterfaceRgAdmissibleTorusCollections

/-! # Chosen interface coefficients on compact positive slope ranges -/

@[expose] public section

namespace TiltedIsing.Impl.RG

open TiltedIsing.Impl.Interface TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Transfer
open TiltedIsing.Impl.Sos Filter
open scoped Classical

/-- For sufficiently large inverse temperature, any represented pattern on a torus
in the compact slope range has the coefficient of its actual reference gas. -/
theorem interfaceRgChosenCoefficient_eq_on_compact_slopes
    (K : Set (ℝ × ℝ)) (hK : CompactPositiveSlopes K) :
    ∃ β₀ : ℝ, ∀ {C₀ : ℕ} (U : InterfacePerturbation C₀) (β : ℝ), β₀ ≤ β →
      ∀ {n Θ₁ Θ₂ : ℕ+} (hn : 3 ≤ (n : ℕ)),
        ((Θ₁ : ℝ) / n, (Θ₂ : ℝ) / n) ∈ K →
        ∀ (t : ℝ) (T : RGTorusShape) (hL : rgPeriodLattice T.basis = diagonalLattice n Θ₁ Θ₂)
          (M : RootingVolumeTorusTiling n Θ₁ Θ₂) (P : RGTorusPattern T),
          P.1 ⊆ interfaceRgMatchingEdges T n Θ₁ Θ₂ hL
            (physicalFootprintReference (interfaceReferenceSurface M)
              (sosPhysicalImageReference_monotone M)).matching.descend →
          interfaceRgChosenCoefficient U hn β t T hL P =
            interfaceRgTorusCoefficient U hn M β t T hL P := by
  obtain ⟨β₁, h₁⟩ := interfaceRgChosenCoefficient_eq_of_scale_or_small
  obtain ⟨β₂, h₂⟩ := eventually_atTop.mp (interfaceRgWitnessScaleOrSmall_eventually K hK)
  refine ⟨max β₁ β₂, ?_⟩
  intro C₀ U β hβ n Θ₁ Θ₂ hn hslopes t T hL
  exact h₁ U β ((le_max_left _ _).trans hβ) hn t T hL
    (h₂ β ((le_max_right _ _).trans hβ) n Θ₁ Θ₂ hslopes)

/-- Positive completion on represented prescribed-sector matchings throughout the
compact slope range (Step 4 of the proof of Proposition 4.15 [`st:interface-completion-canonical`]). -/
theorem interfaceRgChosenCompletion_pos_on_compact_slopes
    (K : Set (ℝ × ℝ)) (hK : CompactPositiveSlopes K)
    {C₀ : ℕ} (U : InterfacePerturbation C₀) :
    ∃ β₀ t₀ : ℝ, ∀ β ≥ β₀, ∀ t ≥ t₀,
      ∀ {n Θ₁ Θ₂ : ℕ+} (hn : 3 ≤ (n : ℕ)),
        ((Θ₁ : ℝ) / n, (Θ₂ : ℝ) / n) ∈ K →
        ∀ (T : RGTorusShape) (hL : rgPeriodLattice T.basis = diagonalLattice n Θ₁ Θ₂)
          (M : RootingVolumeTorusTiling n Θ₁ Θ₂),
          0 < rgTorusPatternCompletion (interfaceRgChosenCoefficient U hn β t T hL)
            (interfaceRgMatchingEdges T n Θ₁ Θ₂ hL
              (physicalFootprintReference (interfaceReferenceSurface M)
                (sosPhysicalImageReference_monotone M)).matching.descend) := by
  obtain ⟨β₀, hβ₀⟩ := interfaceRgChosenCoefficient_eq_on_compact_slopes K hK
  obtain ⟨t₀, ht₀⟩ := interfaceRgTorusCompletion_pos_of_coefficients U
  refine ⟨β₀, t₀, ?_⟩
  intro β hβ t ht n Θ₁ Θ₂ hn hslopes T hL M
  exact ht₀ t ht β hn M T hL _ (hβ₀ U β hβ hn hslopes t T hL M)

end TiltedIsing.Impl.RG
end
