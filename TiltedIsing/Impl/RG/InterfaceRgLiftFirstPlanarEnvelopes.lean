-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.InterfaceRgLiftFirstPlanarCoefficient

/-! # The planar RG split envelopes of the lift-first coefficient -/

@[expose] public section
namespace TiltedIsing.Impl.RG

open Set TiltedIsing.Impl.Interface TiltedIsing.Impl.Lozenge
open scoped Classical ENNReal
noncomputable section

variable {C₀ : ℕ} (U : InterfacePerturbation C₀)

/-- The two actual absolute envelopes of a planar RG pattern. Their
reference is chosen from the proper continuations of the pattern
(Step 3 of the proof of Proposition 4.15 [`st:interface-completion-geometry`]; Step 4 of the proof of Proposition 4.15 [`st:interface-completion-canonical`]). -/
def interfaceRgPlanarEnvelopeLiftFirst (thin : Bool) (t β : ℝ) (L : ℕ) (R : ℝ)
    (P : RGPlanarPattern) : ℝ≥0∞ :=
  let T := hmsosRgPlanarEdges P
  if h : ∃ φ : PlanarFootprintReference, (T : Set _) ⊆ φ.tiling then
    auxiliaryLiftFirstPlanarSplitEnvelope U h.choose T thin t β L R
  else 0

/-- Every proper continuation computes the same two labelled envelopes. -/
theorem interfaceRgPlanarEnvelopeLiftFirst_eq_on_continuation
    (P : RGPlanarPattern) (φ : PlanarFootprintReference)
    (hφ : (hmsosRgPlanarEdges P : Set _) ⊆ φ.tiling)
    (thin : Bool) (t β : ℝ) (L : ℕ) (R : ℝ) :
    interfaceRgPlanarEnvelopeLiftFirst U thin t β L R P =
      auxiliaryLiftFirstPlanarSplitEnvelope U φ (hmsosRgPlanarEdges P) thin t β L R := by
  have h : ∃ ψ : PlanarFootprintReference, (hmsosRgPlanarEdges P : Set _) ⊆ ψ.tiling := ⟨φ, hφ⟩
  unfold interfaceRgPlanarEnvelopeLiftFirst
  rw [dite_eq_left h]
  exact auxiliaryLiftFirst_planarSplitEnvelope_eq_of_continuation U h.choose _ φ h.choose_spec hφ
    (hmsosRgPlanarEdges_connected P) thin t β L R

-- Statement (Definition 4.3 [`def:rg-admissible`]; Step 3 of the proof of Proposition 4.15 [`st:interface-completion-geometry`]).
-- For every planar RG pattern, the sum of the two exact absolute
-- envelopes dominates the absolute value of the signed coefficient.
theorem interfaceRgPlanarCoefficientLiftFirst_le_envelopes
    (P : RGPlanarPattern) (t β : ℝ) (L : ℕ) (R : ℝ) :
    ENNReal.ofReal |interfaceRgPlanarCoefficientLiftFirst U t β L R P| ≤
      interfaceRgPlanarEnvelopeLiftFirst U true t β L R P +
        interfaceRgPlanarEnvelopeLiftFirst U false t β L R P := by
  by_cases h : ∃ φ : PlanarFootprintReference, (hmsosRgPlanarEdges P : Set _) ⊆ φ.tiling
  · obtain ⟨φ, hφ⟩ := h
    rw [interfaceRgPlanarCoefficientLiftFirst_eq_on_continuation U P φ hφ,
      interfaceRgPlanarEnvelopeLiftFirst_eq_on_continuation U P φ hφ,
      interfaceRgPlanarEnvelopeLiftFirst_eq_on_continuation U P φ hφ]
    exact auxiliaryLiftFirst_planarCoefficient_le_splitEnvelopes U φ _ t β L R
  · unfold interfaceRgPlanarCoefficientLiftFirst interfaceRgPlanarWindowValuesLiftFirst
      interfaceRgPlanarEnvelopeLiftFirst
    dsimp only
    simp only [dite_eq_right h, abs_zero, ENNReal.ofReal_zero, add_zero, le_rfl]

end
end TiltedIsing.Impl.RG
